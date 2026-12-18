import Kit

namespace Program
open LeanSVM Kit

def entrypoint (p : Ptr) : SolanaM Unit := do
  let (vault, msg, pid) ← Input.parseStrict1 p
  requireWritable vault
  requireOwner vault pid Err.illegalOwner
  let n ← AccountView.dataLen vault
  SolanaM.require (n == 16) Err.invalidAccountData
  SolanaM.require (msg.len == 32) Err.invalidInstructionData
  let total ← loadU64 msg.ptr 0
  let weight ← loadU64 msg.ptr 8
  let units ← loadU64 msg.ptr 16
  let amount ← LeanSVM.Math.mulDiv64 total weight units
  let epoch ← loadU64 msg.ptr 24
  AccountView.writeDataU64 vault 0 amount
  AccountView.writeDataU64 vault 8 epoch

-- Check the final store separately. The bytecode proof also needs to show
-- that the post-division read of the epoch sees the original input bytes.
theorem epoch_saved {vault : AccountView} {epoch : UInt64} {s t : SvmState} {u : Unit}
    (h : AccountView.writeDataU64 vault 8 epoch s = .ok u t) :
    t.readU64 (vault + (ABI.accDataOffset + 8)) = epoch := by
  unfold AccountView.writeDataU64 rawStoreU64 at h
  cases h
  exact readU64_writeU64_same _ _ _

end Program
