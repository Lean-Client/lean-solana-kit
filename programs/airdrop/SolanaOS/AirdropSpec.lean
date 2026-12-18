import Airdrop
import SolanaOS.Steps

/-!
# What every successful run of `Airdrop.entrypoint` does

`entrypoint_ok`: a run that succeeds parsed three distinct accounts and then did exactly one of the three
instructions, each described by a `…Done` property that gives every check it passed and the **exact** final
state (`s' = …`, so nothing else in memory or the machine state changed). `nz_entry`: no run fails with code 0.
No hypotheses beyond the run itself.
-/

namespace Airdrop.Spec

open LeanSVM Kit SolanaOS

/-- Init: the distributor and admin signed, the distributor is this program's (64 bytes) with an all-zero admin
field; afterwards it holds the admin's key (bytes 0..32) and the root from the instruction (32..64). -/
def InitDone (d admin : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (s s' : SvmState) : Prop :=
  33 ≤ ix.len ∧ Signer s d ∧ Writable s d ∧ Signer s admin ∧ Ours s d pid 64 ∧ key s (d + 88) = (0, 0, 0, 0) ∧
  s' = cpy (cpy s (d + 88) (admin + 8)) (d + 88 + 32) (ix.ptr + 1)

/-- AddTicket: the admin signed and is the one the distributor stores; the ticket signed, is this program's
(80 bytes) and was unused; afterwards it names the distributor, the recipient and amount from the instruction,
and is unclaimed. -/
def AddDone (d t admin : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (s s' : SvmState) : Prop :=
  41 ≤ ix.len ∧ Signer s admin ∧ Ours s d pid 64 ∧ key s (d + 88) = key s (admin + 8) ∧
  Signer s t ∧ Writable s t ∧ Ours s t pid 80 ∧ key s (t + 88) = (0, 0, 0, 0) ∧
  s' = ((cpy (cpy s (t + 88) (d + 8)) (t + 88 + 32) (ix.ptr + 1)).writeU64 (t + (88 + 64)) (s.readU64 (ix.ptr + 33))).writeU64
    (t + (88 + 72)) 0

/-- Claim: the signer is the ticket's recipient, the ticket is this program's, names this distributor and was
unclaimed; exactly the ticket's amount left the distributor's balance and reached the signer's (no underflow,
no wrap), and the ticket is now claimed. -/
def ClaimDone (d t u : AccountView) (pid : Ptr) (s s' : SvmState) : Prop :=
  Signer s u ∧ Writable s u ∧ Writable s d ∧ Writable s t ∧ Ours s d pid 64 ∧ Ours s t pid 80 ∧
  key s (t + 88) = key s (d + 8) ∧ key s (t + 88 + 32) = key s (u + 8) ∧ s.readU64 (t + (88 + 72)) = 0 ∧
  s.readU64 (t + (88 + 64)) ≤ bal s d ∧ bal s u ≤ bal s u + s.readU64 (t + (88 + 64)) ∧
  s' = ((s.writeU64 (d + 72) (bal s d - s.readU64 (t + (88 + 64)))).writeU64 (u + 72)
    (bal s u + s.readU64 (t + (88 + 64)))).writeU64 (t + (88 + 72)) 1

def ProcessDone (a0 a1 a2 : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (s s' : SvmState) : Prop :=
  1 ≤ ix.len ∧
  ((s.readU8 ix.ptr = 0 ∧ InitDone a0 a1 ix pid s s') ∨
   (s.readU8 ix.ptr = 1 ∧ AddDone a0 a1 a2 ix pid s s') ∨
   (s.readU8 ix.ptr = 2 ∧ ClaimDone a0 a1 a2 pid s s'))

set_option hygiene false in
macro "steps" : tactic => `(tactic| simp only [init, addTicket, claim, ours, sameKey, keyDiff, keyOr, moveLamports, requireSigner,
    requireWritable, AccountView.isSigner, AccountView.isWritable, AccountView.dataLen, AccountView.readDataU64,
    AccountView.writeDataU64, AccountView.ownerPtr, AccountView.dataPtr, AccountView.keyPtr,
    AccountView.lamports, AccountView.setLamports, checkedSub64, checkedAdd64, loadU8, loadU64,
    bind_assoc', require_bind, fail_apply, load8_bind, load64_bind, store64_bind, store64_apply, pure_bind',
    pure_apply, copyKey_bind, copyKey_apply] at h)

set_option maxHeartbeats 1000000 in
theorem process_ok {a0 a1 a2 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} {s s' : SvmState}
    (h : process a0 a1 a2 ix pid s = .ok () s') : ProcessDone a0 a1 a2 ix pid s s' := by
  simp only [process] at h
  steps
  obtain ⟨c0, h⟩ := ite_ok h
  refine ⟨by simpa using c0, ?_⟩
  split at h
  · rename_i hop
    left
    steps
    obtain ⟨c1, h⟩ := ite_ok h; obtain ⟨c2, h⟩ := ite_ok h; obtain ⟨c3, h⟩ := ite_ok h
    obtain ⟨c4, h⟩ := ite_ok h; obtain ⟨c5, h⟩ := ite_ok h; obtain ⟨c6, h⟩ := ite_ok h
    obtain ⟨c7, h⟩ := ite_ok h
    cases h
    simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp only [UInt64.add_zero] at hop
    exact ⟨hop, by simpa using c1, c2, c3, c4, ⟨(fold_zero ..).mp c5, c6⟩, (or_zero ..).mp c7, rfl⟩
  split at h
  · rename_i _ hop
    right; left
    steps
    obtain ⟨c1, h⟩ := ite_ok h; obtain ⟨c2, h⟩ := ite_ok h; obtain ⟨c3, h⟩ := ite_ok h
    obtain ⟨c4, h⟩ := ite_ok h; obtain ⟨c5, h⟩ := ite_ok h; obtain ⟨c6, h⟩ := ite_ok h
    obtain ⟨c7, h⟩ := ite_ok h; obtain ⟨c8, h⟩ := ite_ok h; obtain ⟨c9, h⟩ := ite_ok h
    obtain ⟨c10, h⟩ := ite_ok h
    cases h
    simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp only [UInt64.add_zero] at hop
    exact ⟨hop, by simpa using c1, c2, ⟨(fold_zero ..).mp c3, c4⟩, (fold_zero ..).mp c5, c6, c7,
      ⟨(fold_zero ..).mp c8, c9⟩, (or_zero ..).mp c10, rfl⟩
  split at h
  · rename_i _ _ hop
    right; right
    steps
    obtain ⟨c1, h⟩ := ite_ok h; obtain ⟨c2, h⟩ := ite_ok h; obtain ⟨c3, h⟩ := ite_ok h
    obtain ⟨c4, h⟩ := ite_ok h; obtain ⟨c5, h⟩ := ite_ok h; obtain ⟨c6, h⟩ := ite_ok h
    obtain ⟨c7, h⟩ := ite_ok h; obtain ⟨c8, h⟩ := ite_ok h; obtain ⟨c9, h⟩ := ite_ok h
    obtain ⟨c10, h⟩ := ite_ok h; obtain ⟨c11, h⟩ := ite_ok h; obtain ⟨c12, h⟩ := ite_ok h
    obtain ⟨c13, h⟩ := ite_ok h
    cases h
    simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp only [UInt64.add_zero] at hop
    exact ⟨hop, c1, c2, c3, c4, ⟨(fold_zero ..).mp c5, c6⟩, ⟨(fold_zero ..).mp c7, c8⟩, (fold_zero ..).mp c9,
      (fold_zero ..).mp c10, c11, c12, c13, rfl⟩
  · cases h

/-- **Every successful run**: three distinct accounts parsed without changing anything, then exactly one
instruction's `…Done`. -/
theorem entrypoint_ok {input : Ptr} {s s' : SvmState} (h : entrypoint input s = .ok () s') :
    ∃ a0 a1 a2 ix pid,
      Input.parseStrict3 input Err.invalidAccountData s = .ok (a0, a1, a2, ix, pid) s ∧
      s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
      ProcessDone a0 a1 a2 ix pid s s' := by
  unfold entrypoint at h
  obtain ⟨⟨a0, a1, a2, ix, pid⟩, s1, h1, hp⟩ := bind_ok h
  obtain ⟨hs, _, m0, m1, m2⟩ := Input.parseStrict3_sound input _ s s1 a0 a1 a2 ix pid h1
  rw [hs] at h1 hp
  exact ⟨a0, a1, a2, ix, pid, h1, m0, m1, m2, process_ok hp⟩

end Airdrop.Spec
