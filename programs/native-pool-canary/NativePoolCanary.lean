import Kit

/-! Isolated, read-only account boundary canary. Synthetic token-owner identity
only; no initialization, CPI, account writes, lamport movements or deployment.
Success is an observation, never custody authorization. -/
namespace NativePoolCanary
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

@[inline] def sameKey (p q : Ptr) : SolanaM Unit := do
  let d ← keyDiff p q
  SolanaM.require (d == 0) Err.invalidAccountData

@[inline] def nonzero (p : Ptr) : SolanaM Unit := do
  let a ← rawLoadU64 p
  let b ← rawLoadU64 (p + 8)
  let c ← rawLoadU64 (p + 16)
  let d ← rawLoadU64 (p + 24)
  SolanaM.require ((a ||| b ||| c ||| d) != 0) Err.invalidAccountData

@[inline] def ours (a : AccountView) (progId : Ptr) (size : UInt64) : SolanaM Unit := do
  sameKey (AccountView.ownerPtr a) progId
  let len ← AccountView.dataLen a
  SolanaM.require (len == size) Err.invalidAccountData

@[inline] def next (a : AccountView) : SolanaM AccountView := do
  let b ← AccountView.nextCursor a
  AccountView.requireNonDup b
  return b

@[inline] def fixtureTokenOwner (p : Ptr) : SolanaM Unit := do
  let a ← rawLoadU64 p
  let b ← rawLoadU64 (p + 8)
  let c ← rawLoadU64 (p + 16)
  let d ← rawLoadU64 (p + 24)
  let w : UInt64 := 0x0808080808080808
  SolanaM.require (a == w && b == w && c == w && d == w) Err.illegalOwner

@[inline] def inspect (pool pos holder vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner holder
  ours pool progId 160
  ours pos progId 80
  fixtureTokenOwner (AccountView.ownerPtr vault)
  let vl ← AccountView.dataLen vault
  SolanaM.require (vl == 72) Err.invalidAccountData
  let pt ← AccountView.readDataU64 pool 0
  let ht ← AccountView.readDataU64 pos 0
  SolanaM.require (pt == 0x3130304c4f4f504c) Err.invalidAccountData
  SolanaM.require (ht == 0x31303030534f504c) Err.invalidAccountData
  let p := AccountView.dataPtr pool
  let h := AccountView.dataPtr pos
  let v := AccountView.dataPtr vault
  nonzero (p + 8)
  nonzero (p + 40)
  nonzero (p + 72)
  nonzero (AccountView.keyPtr holder)
  sameKey (h + 8) (AccountView.keyPtr pool)
  sameKey (h + 40) (AccountView.keyPtr holder)
  sameKey (p + 40) (AccountView.keyPtr vault)
  sameKey (p + 8) v
  sameKey (p + 72) (v + 32)
  let floor ← AccountView.readDataU64 pool 104
  let sol ← AccountView.readDataU64 pool 112
  let tokens ← AccountView.readDataU64 pool 120
  let claims ← AccountView.readDataU64 pool 128
  let retired ← AccountView.readDataU64 pool 136
  let fee ← AccountView.readDataU64 pool 144
  let active ← AccountView.readDataU64 pos 72
  let amount ← AccountView.readDataU64 vault 64
  let lamports ← AccountView.lamports pool
  SolanaM.require (fee < 10000) Err.invalidAccountData
  SolanaM.require (active <= claims) Err.invalidAccountData
  let backing ← checkedAdd64 (← checkedAdd64 tokens claims) retired
  let solBacking ← checkedAdd64 floor sol
  SolanaM.require (amount == backing && lamports == solBacking) Err.invalidAccountData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n == 4) Err.notEnoughAccountKeys
  let pool := Input.firstAccount input
  AccountView.requireNonDup pool
  let pos ← next pool
  let holder ← next pos
  let vault ← next holder
  let after ← Input.skipAccounts pool n
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  SolanaM.require (ixLen == 1) Err.invalidInstructionData
  let op ← loadU8 ixPtr 0
  SolanaM.require (op == 0) Err.invalidInstructionData
  inspect pool pos holder vault (ixPtr + ixLen)

end NativePoolCanary
