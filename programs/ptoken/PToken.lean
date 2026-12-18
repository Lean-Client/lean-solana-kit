import Kit

/-!
# SolanaOS p-token — a minimal SPL-style token, proven down to the bytes

The live program behind `poc/web/ptoken.html`. The PoC model (`Poc/PToken.lean`) proves SPL Token semantics
(supply conservation, authority checks, no overdraft); this is a small, self-contained token program with those
rules, every account owned by this program, no calls to other programs.

Accounts (always three, distinct; `Input.parseStrict3`):

* **Mint** `M` — 48 bytes: mint authority (0..32) · supply u64 (32..40) · decimals u64 (40..48).
* **Token account** `A` — 72 bytes: mint (0..32) · owner (32..64) · amount u64 (64..72).

Instructions (first byte; amounts are u64 little-endian at byte 1):

* `0` InitMint `[M (signer, writable), authority (signer), any]` + decimals (u8)
* `1` InitAccount `[A (signer, writable), M, owner]`
* `2` MintTo `[M (writable), A (writable), authority (signer)]` + amount
* `3` Transfer `[source (writable), destination (writable), owner (signer)]` + amount
* `4` Burn `[M (writable), A (writable), owner (signer)]` + amount

Key comparisons are one branch-free XOR/OR fold and a single check, so `refine_auto` stays linear.
-/

namespace PToken

open LeanSVM Kit

@[inline] def keyDiff (p q : Ptr) : SolanaM UInt64 := do
  let a0 ← rawLoadU64 p
  let b0 ← rawLoadU64 q
  let a1 ← rawLoadU64 (p + 8)
  let b1 ← rawLoadU64 (q + 8)
  let a2 ← rawLoadU64 (p + 16)
  let b2 ← rawLoadU64 (q + 16)
  let a3 ← rawLoadU64 (p + 24)
  let b3 ← rawLoadU64 (q + 24)
  return ((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))

@[inline] def keyOr (p : Ptr) : SolanaM UInt64 := do
  let a0 ← rawLoadU64 p
  let a1 ← rawLoadU64 (p + 8)
  let a2 ← rawLoadU64 (p + 16)
  let a3 ← rawLoadU64 (p + 24)
  return (a0 ||| a1) ||| (a2 ||| a3)

@[inline] def sameKey (p q : Ptr) (err : UInt64) : SolanaM Unit := do
  let d ← keyDiff p q
  SolanaM.require (d == 0) err

@[inline] def ours (acc : AccountView) (progId : Ptr) (len : UInt64) : SolanaM Unit := do
  sameKey (AccountView.ownerPtr acc) progId Err.illegalOwner
  let l ← AccountView.dataLen acc
  SolanaM.require (l == len) Err.invalidAccountData

@[inline] def initMint (mint auth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  requireSigner mint
  requireWritable mint
  requireSigner auth
  ours mint progId 48
  let z ← keyOr (AccountView.dataPtr mint)
  SolanaM.require (z == 0) Err.accountAlreadyInitialized
  let dec ← loadU8 ix.ptr 1
  copyKey (AccountView.dataPtr mint) (AccountView.keyPtr auth)
  AccountView.writeDataU64 mint 32 0
  AccountView.writeDataU64 mint 40 dec.toUInt64

@[inline] def initAccount (acct mint owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner acct
  requireWritable acct
  ours acct progId 72
  let z ← keyOr (AccountView.dataPtr acct)
  SolanaM.require (z == 0) Err.accountAlreadyInitialized
  ours mint progId 48
  let m ← keyOr (AccountView.dataPtr mint)
  SolanaM.require (m != 0) Err.uninitializedAccount
  copyKey (AccountView.dataPtr acct) (AccountView.keyPtr mint)
  copyKey (AccountView.dataPtr acct + 32) (AccountView.keyPtr owner)
  AccountView.writeDataU64 acct 64 0

@[inline] def mintTo (mint acct auth : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner auth
  requireWritable mint
  requireWritable acct
  ours mint progId 48
  ours acct progId 72
  sameKey (AccountView.dataPtr mint) (AccountView.keyPtr auth) Err.illegalOwner
  sameKey (AccountView.dataPtr acct) (AccountView.keyPtr mint) Err.invalidAccountData
  let supply ← AccountView.readDataU64 mint 32
  let ns ← checkedAdd64 supply amt
  let b ← AccountView.readDataU64 acct 64
  let nb ← checkedAdd64 b amt
  AccountView.writeDataU64 mint 32 ns
  AccountView.writeDataU64 acct 64 nb

@[inline] def transfer (src dst owner : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner owner
  requireWritable src
  requireWritable dst
  ours src progId 72
  ours dst progId 72
  sameKey (AccountView.dataPtr src + 32) (AccountView.keyPtr owner) Err.illegalOwner
  sameKey (AccountView.dataPtr src) (AccountView.dataPtr dst) Err.invalidAccountData
  let sb ← AccountView.readDataU64 src 64
  let ns ← checkedSub64 sb amt Err.insufficientFunds
  let db ← AccountView.readDataU64 dst 64
  let nd ← checkedAdd64 db amt
  AccountView.writeDataU64 src 64 ns
  AccountView.writeDataU64 dst 64 nd

@[inline] def burn (mint acct owner : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner owner
  requireWritable mint
  requireWritable acct
  ours mint progId 48
  ours acct progId 72
  sameKey (AccountView.dataPtr acct + 32) (AccountView.keyPtr owner) Err.illegalOwner
  sameKey (AccountView.dataPtr acct) (AccountView.keyPtr mint) Err.invalidAccountData
  let b ← AccountView.readDataU64 acct 64
  let nb ← checkedSub64 b amt Err.insufficientFunds
  let supply ← AccountView.readDataU64 mint 32
  let ns ← checkedSub64 supply amt Err.arithmeticOverflow
  AccountView.writeDataU64 acct 64 nb
  AccountView.writeDataU64 mint 32 ns

@[inline] def process (a0 a1 a2 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    initMint a0 a1 ix progId
  else if op == 1 then
    initAccount a0 a1 a2 progId
  else
    SolanaM.require (ix.len >= 9) Err.invalidInstructionData
    let amt ← loadU64 ix.ptr 1
    if op == 2 then
      mintTo a0 a1 a2 progId amt
    else if op == 3 then
      transfer a0 a1 a2 progId amt
    else if op == 4 then
      burn a0 a1 a2 progId amt
    else
      SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, progId) ← Input.parseStrict3 input
  process a0 a1 a2 ix progId

end PToken
