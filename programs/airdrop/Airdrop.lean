import Kit

/-!
# SolanaOS Airdrop — claim tickets, proven down to the bytes

The live program behind `poc/web/airdrop.html`. The PoC model (`Poc/Airdrop.lean`) commits the recipient list
to a SHA-256 Merkle root; this program anchors that root on chain and pays each recipient exactly once.

Accounts (always three, distinct; `Input.parseStrict3`):

* **Distributor** `D` — owned by this program, 64 bytes: admin key (0..32) · Merkle root (32..64).
  Its lamports are the airdrop pool (fund it with a plain system transfer).
* **Ticket** `T` — owned by this program, 80 bytes: distributor key (0..32) · recipient (32..64) ·
  amount u64 (64..72) · claimed u64 (72..80).

Instructions (first byte):

* `0` Init `[D (signer, writable), admin (signer), any]` + root (32 bytes): `D` must be this program's, 64
  bytes, and have an all-zero admin field; stores the admin's key and the root.
* `1` AddTicket `[D, T (signer, writable), admin (signer)]` + recipient (32) + amount (u64): the admin must be
  the one `D` stores; `T` must be this program's, 80 bytes, with an all-zero distributor field; writes
  `D`'s key, the recipient, the amount and claimed = 0.
* `2` Claim `[D (writable), T (writable), recipient (signer, writable)]`: `T` must name `D` and the signer,
  be unclaimed; moves exactly `amount` lamports from `D` to the recipient and marks `T` claimed.

Key comparisons are written as one branch-free XOR/OR fold and a single check (`keyDiff`), not Kit's
early-exit `pubkeyEq`, so `refine_auto` sees one exit per check instead of a diamond per word
(the reason it times out on lean-svm's Vault; `Spec/AUTO.md`).
-/

namespace Airdrop

open LeanSVM Kit

/-- Zero exactly when the 32 bytes at `p` equal the 32 bytes at `q`. -/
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

/-- Zero exactly when the 32 bytes at `p` are all zero. -/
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

@[inline] def init (dist admin : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 33) Err.invalidInstructionData
  requireSigner dist
  requireWritable dist
  requireSigner admin
  ours dist progId 64
  let z ← keyOr (AccountView.dataPtr dist)
  SolanaM.require (z == 0) Err.accountAlreadyInitialized
  copyKey (AccountView.dataPtr dist) (AccountView.keyPtr admin)
  copyKey (AccountView.dataPtr dist + 32) (ix.ptr + 1)

@[inline] def addTicket (dist ticket admin : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (ix.len >= 41) Err.invalidInstructionData
  requireSigner admin
  ours dist progId 64
  sameKey (AccountView.dataPtr dist) (AccountView.keyPtr admin) Err.illegalOwner
  requireSigner ticket
  requireWritable ticket
  ours ticket progId 80
  let z ← keyOr (AccountView.dataPtr ticket)
  SolanaM.require (z == 0) Err.accountAlreadyInitialized
  let amount ← loadU64 ix.ptr 33
  copyKey (AccountView.dataPtr ticket) (AccountView.keyPtr dist)
  copyKey (AccountView.dataPtr ticket + 32) (ix.ptr + 1)
  AccountView.writeDataU64 ticket 64 amount
  AccountView.writeDataU64 ticket 72 0

@[inline] def claim (dist ticket user : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner user
  requireWritable user
  requireWritable dist
  requireWritable ticket
  ours dist progId 64
  ours ticket progId 80
  sameKey (AccountView.dataPtr ticket) (AccountView.keyPtr dist) Err.invalidAccountData
  sameKey (AccountView.dataPtr ticket + 32) (AccountView.keyPtr user) Err.illegalOwner
  let claimed ← AccountView.readDataU64 ticket 72
  SolanaM.require (claimed == 0) Err.accountAlreadyInitialized
  let amount ← AccountView.readDataU64 ticket 64
  moveLamports dist user amount
  AccountView.writeDataU64 ticket 72 1

@[inline] def process (a0 a1 a2 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    init a0 a1 ix progId
  else if op == 1 then
    addTicket a0 a1 a2 ix progId
  else if op == 2 then
    claim a0 a1 a2 progId
  else
    SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, progId) ← Input.parseStrict3 input
  process a0 a1 a2 ix progId

end Airdrop
