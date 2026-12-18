import Kit
import Spec.Lemmas

/-!
# Never failing with code 0

Solana reads an exit code of 0 as success, so joining "the build refines the source" with "every successful
source run does X" needs: the source never *fails* with code 0. `nz_basic` walks a computation down to its loads,
stores and checks; every `require`/`fail` in these programs has a nonzero constant code.

Adapted from lean-amm's `AmmProofs/Deployed.lean` (Apache-2.0, MidTermDev), trimmed to the steps the SolanaOS
programs use.
-/

namespace SolanaOS

open LeanSVM

def NZ {α : Type} (m : SolanaM α) : Prop := ∀ s c s', m s = .err c s' → c ≠ 0

theorem nz_def {α : Type} {m : SolanaM α} : NZ m ↔ ∀ s c s', m s = .err c s' → c ≠ 0 := Iff.rfl

theorem nz_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : NZ m) (hf : ∀ a, NZ (f a)) :
    NZ (m >>= f) := by
  intro s c s' h
  show c ≠ 0
  change (match m s with | .ok a s' => f a s' | .err c s' => .err c s') = _ at h
  split at h
  · exact hf _ _ _ _ h
  · rename_i e; cases h; exact hm _ _ _ e

theorem nz_pure {α : Type} (a : α) : NZ (pure a : SolanaM α) := fun _ _ _ h => by cases h
theorem nz_spure {α : Type} (a : α) : NZ (SolanaM.pure a) := fun _ _ _ h => by cases h
theorem nz_fail {α : Type} {c : UInt64} (hc : c ≠ 0) : NZ (SolanaM.fail c : SolanaM α) :=
  fun _ _ _ h => by cases h; exact hc
theorem nz_require {b : Bool} {c : UInt64} (hc : c ≠ 0) : NZ (SolanaM.require b c) := by
  intro s c' s' h; unfold SolanaM.require at h; split at h
  · cases h
  · cases h; exact hc
theorem nz_ite {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α} (ha : NZ a) (hb : NZ b) :
    NZ (if p then a else b) := by split <;> assumption
theorem nz_of_ok {α : Type} {m : SolanaM α} (h : ∀ s, ∃ a s', m s = .ok a s') : NZ m := by
  intro s c s' e; obtain ⟨a, t, e'⟩ := h s; rw [e'] at e; cases e

theorem nz_rawLoadU8 (p : Ptr) : NZ (rawLoadU8 p) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawLoadU64 (p : Ptr) : NZ (rawLoadU64 p) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawStoreU64 (p : Ptr) (v : UInt64) : NZ (rawStoreU64 p v) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_loadU8 (p o : UInt64) : NZ (loadU8 p o) := nz_rawLoadU8 _
theorem nz_loadU64 (p o : UInt64) : NZ (loadU64 p o) := nz_rawLoadU64 _
theorem nz_numAccounts (p : Ptr) : NZ (Input.numAccounts p) := nz_rawLoadU64 _
theorem nz_skipAccounts (c r : UInt64) : NZ (Input.skipAccounts c r) :=
  nz_of_ok fun s => ⟨_, _, Spec.skipAccounts_eq' s c r⟩

attribute [irreducible] NZ

syntax "nz_basic" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| nz_basic) => `(tactic| repeat' (first
      | intro _
      | with_reducible exact nz_rawLoadU8 _ | with_reducible exact nz_rawLoadU64 _
      | with_reducible exact nz_rawStoreU64 _ _
      | with_reducible apply nz_loadU8 | with_reducible apply nz_loadU64
      | with_reducible apply nz_numAccounts | with_reducible apply nz_skipAccounts
      | with_reducible exact nz_pure _ | with_reducible exact nz_spure _
      | (with_reducible apply nz_require; decide)
      | (with_reducible apply nz_fail; decide)
      | with_reducible apply nz_nextCursor
      | (simp only [AccountView.dataLen, AccountView.isSigner, AccountView.isWritable,
          AccountView.lamports, AccountView.setLamports, AccountView.readDataU8, AccountView.readDataU64,
          AccountView.writeDataU64])
      | apply nz_bind
      | apply nz_ite
      | split))

theorem nz_nextCursor (a : AccountView) : NZ (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor; nz_basic

end SolanaOS
