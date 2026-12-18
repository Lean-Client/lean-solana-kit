import PToken
import SolanaOS.Steps

/-!
# What every successful run of `PToken.entrypoint` does

`entrypoint_ok`: a run that succeeds parsed three distinct accounts and then did exactly one of the five
instructions, each described by a `…Done` property giving every check it passed and the **exact** final state.
Corollaries (`transfer_conserves`, `mint_supply`, `burn_supply`): supply and balances move by exactly the amount.
-/

namespace PToken.Spec

open LeanSVM Kit SolanaOS

/-- The u64 amount in the instruction (bytes 1..9). -/
abbrev amt (s : SvmState) (ix : LeanSVM.ByteSlice) : UInt64 := s.readU64 (ix.ptr + 1)
/-- A mint's supply / a token account's amount. -/
abbrev supply (s : SvmState) (m : AccountView) : UInt64 := s.readU64 (m + (88 + 32))
abbrev amount (s : SvmState) (a : AccountView) : UInt64 := s.readU64 (a + (88 + 64))

def InitMintDone (m auth : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (s s' : SvmState) : Prop :=
  2 ≤ ix.len ∧ Signer s m ∧ Writable s m ∧ Signer s auth ∧ Ours s m pid 48 ∧ key s (m + 88) = (0, 0, 0, 0) ∧
  s' = ((cpy s (m + 88) (auth + 8)).writeU64 (m + (88 + 32)) 0).writeU64 (m + (88 + 40))
    (s.readU8 (ix.ptr + 1)).toUInt64

def InitAccountDone (a m owner : AccountView) (pid : Ptr) (s s' : SvmState) : Prop :=
  Signer s a ∧ Writable s a ∧ Ours s a pid 72 ∧ key s (a + 88) = (0, 0, 0, 0) ∧
  Ours s m pid 48 ∧ key s (m + 88) ≠ (0, 0, 0, 0) ∧
  s' = (cpy (cpy s (a + 88) (m + 8)) (a + 88 + 32) (owner + 8)).writeU64 (a + (88 + 64)) 0

def MintToDone (m a auth : AccountView) (pid : Ptr) (x : UInt64) (s s' : SvmState) : Prop :=
  Signer s auth ∧ Writable s m ∧ Writable s a ∧ Ours s m pid 48 ∧ Ours s a pid 72 ∧
  key s (m + 88) = key s (auth + 8) ∧ key s (a + 88) = key s (m + 8) ∧
  supply s m ≤ supply s m + x ∧ amount s a ≤ amount s a + x ∧
  s' = (s.writeU64 (m + (88 + 32)) (supply s m + x)).writeU64 (a + (88 + 64)) (amount s a + x)

def TransferDone (src dst owner : AccountView) (pid : Ptr) (x : UInt64) (s s' : SvmState) : Prop :=
  Signer s owner ∧ Writable s src ∧ Writable s dst ∧ Ours s src pid 72 ∧ Ours s dst pid 72 ∧
  key s (src + 88 + 32) = key s (owner + 8) ∧ key s (src + 88) = key s (dst + 88) ∧
  x ≤ amount s src ∧ amount s dst ≤ amount s dst + x ∧
  s' = (s.writeU64 (src + (88 + 64)) (amount s src - x)).writeU64 (dst + (88 + 64)) (amount s dst + x)

def BurnDone (m a owner : AccountView) (pid : Ptr) (x : UInt64) (s s' : SvmState) : Prop :=
  Signer s owner ∧ Writable s m ∧ Writable s a ∧ Ours s m pid 48 ∧ Ours s a pid 72 ∧
  key s (a + 88 + 32) = key s (owner + 8) ∧ key s (a + 88) = key s (m + 8) ∧
  x ≤ amount s a ∧ x ≤ supply s m ∧
  s' = (s.writeU64 (a + (88 + 64)) (amount s a - x)).writeU64 (m + (88 + 32)) (supply s m - x)

def ProcessDone (a0 a1 a2 : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (s s' : SvmState) : Prop :=
  1 ≤ ix.len ∧
  ((s.readU8 ix.ptr = 0 ∧ InitMintDone a0 a1 ix pid s s') ∨
   (s.readU8 ix.ptr = 1 ∧ InitAccountDone a0 a1 a2 pid s s') ∨
   (9 ≤ ix.len ∧
    ((s.readU8 ix.ptr = 2 ∧ MintToDone a0 a1 a2 pid (amt s ix) s s') ∨
     (s.readU8 ix.ptr = 3 ∧ TransferDone a0 a1 a2 pid (amt s ix) s s') ∨
     (s.readU8 ix.ptr = 4 ∧ BurnDone a0 a1 a2 pid (amt s ix) s s'))))

set_option hygiene false in
macro "steps" : tactic => `(tactic| simp only [initMint, initAccount, mintTo, transfer, burn, ours, sameKey,
    keyDiff, keyOr, requireSigner, requireWritable, AccountView.isSigner, AccountView.isWritable,
    AccountView.dataLen, AccountView.readDataU64, AccountView.writeDataU64, AccountView.ownerPtr,
    AccountView.dataPtr, AccountView.keyPtr, checkedSub64, checkedAdd64, loadU8, loadU64,
    bind_assoc', require_bind, fail_apply, load8_bind, load64_bind, store64_bind, store64_apply, pure_bind',
    pure_apply, copyKey_bind, copyKey_apply] at h)

syntax "close1" : tactic
macro_rules
  | `(tactic| close1) => `(tactic| first
      | assumption
      | exact (fold_zero _ _ _ _ _ _ _ _).mp (by assumption)
      | exact (or_zero _ _ _ _).mp (by assumption)
      | (intro e; exact (by assumption : ¬ _) ((or_zero _ _ _ _).mpr e))
      | with_reducible rfl
      | (simp only [UInt64.add_zero] at *; assumption))

set_option hygiene false in
macro "peel" : tactic => `(tactic| (
    simp only [ite_ok_iff, ok_inj] at h
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, h⟩ := h
    repeat (first | (obtain ⟨_, h⟩ := h) | subst h)
    simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    dsimp only [InitMintDone, InitAccountDone, MintToDone, TransferDone, BurnDone, Ours, Signer, Writable]
    and_intros <;> close1))

set_option maxHeartbeats 1000000 in
theorem process_ok {a0 a1 a2 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} {s s' : SvmState}
    (h : process a0 a1 a2 ix pid s = .ok () s') : ProcessDone a0 a1 a2 ix pid s s' := by
  simp only [process] at h
  steps
  obtain ⟨c0, h⟩ := ite_ok h
  refine ⟨by simpa using c0, ?_⟩
  split at h
  · rename_i hop; left; steps; refine ⟨by simpa using hop, ?_⟩; peel
  split at h
  · rename_i _ hop; right; left; steps; refine ⟨by simpa using hop, ?_⟩; peel
  right; right
  steps
  obtain ⟨c1, h⟩ := ite_ok h
  refine ⟨by simpa using c1, ?_⟩
  split at h
  · rename_i _ _ hop; left; steps; refine ⟨by simpa using hop, ?_⟩; peel
  split at h
  · rename_i _ _ _ hop; right; left; steps; refine ⟨by simpa using hop, ?_⟩; peel
  split at h
  · rename_i _ _ _ _ hop; right; right; steps; refine ⟨by simpa using hop, ?_⟩; peel
  · cases h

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

end PToken.Spec
