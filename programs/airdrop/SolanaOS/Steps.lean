import Kit

/-!
# Stepping lemmas shared by the SolanaOS programs' source proofs

Each lemma is the definition of one `SolanaM` step applied to a state (all `rfl` or a two-case split), so a
program's run unfolds by `simp only` into nested `if`s over the input state, ending in the exact final state.
-/

namespace SolanaOS

open LeanSVM Kit

theorem require_bind {β} (c : Bool) (e : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (SolanaM.require c e >>= f) s = if c then f () s else .err e s := by cases c <;> rfl
theorem fail_apply {α} (e : UInt64) (s : SvmState) : (SolanaM.fail e : SolanaM α) s = .err e s := rfl
theorem load8_bind {β} (p : Ptr) (f : UInt8 → SolanaM β) (s : SvmState) :
    (rawLoadU8 p >>= f) s = f (s.readU8 p) s := rfl
theorem load64_bind {β} (p : Ptr) (f : UInt64 → SolanaM β) (s : SvmState) :
    (rawLoadU64 p >>= f) s = f (s.readU64 p) s := rfl
theorem store64_bind {β} (p : Ptr) (v : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (rawStoreU64 p v >>= f) s = f () (s.writeU64 p v) := rfl
theorem store64_apply (p : Ptr) (v : UInt64) (s : SvmState) :
    rawStoreU64 p v s = .ok () (s.writeU64 p v) := rfl
theorem pure_bind' {α β} (a : α) (f : α → SolanaM β) (s : SvmState) : (pure a >>= f) s = f a s := rfl

/-- A successful `if` whose `else` fails: its condition held and its `then` succeeded. -/
theorem ite_ok {c : Prop} [Decidable c] {x : SvmStep Unit} {e : UInt64} {s s' : SvmState}
    (h : (if c then x else .err e s) = .ok () s') : c ∧ x = .ok () s' := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem ite_ok_iff {c : Prop} [Decidable c] {x : SvmStep Unit} {e : UInt64} {s s' : SvmState} :
    (if c then x else .err e s) = .ok () s' ↔ c ∧ x = .ok () s' := by
  split <;> simp_all

theorem ok_inj {s s' : SvmState} : (SvmStep.ok () s : SvmStep Unit) = .ok () s' ↔ s = s' := by
  constructor
  · intro h; cases h; rfl
  · intro h; rw [h]

/-- The branch-free key comparison is zero exactly when the two keys are equal. -/
theorem fold_zero (a0 b0 a1 b1 a2 b2 a3 b3 : UInt64) :
    (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) = 0 ↔
      (a0, a1, a2, a3) = (b0, b1, b2, b3) := by
  simp [UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff, and_assoc]

/-- The branch-free zero test is zero exactly when the key is all zero. -/
theorem or_zero (a0 a1 a2 a3 : UInt64) :
    ((a0 ||| a1) ||| (a2 ||| a3)) = 0 ↔ (a0, a1, a2, a3) = (0, 0, 0, 0) := by
  simp [UInt64.or_eq_zero_iff, and_assoc]

/-- The 32-byte copy `copyKey dst src` as a state. -/
def cpy (s : SvmState) (dst src : Ptr) : SvmState :=
  (((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
    (dst + 16) (s.readU64 (src + 16))).writeU64 (dst + 24) (s.readU64 (src + 24))

theorem copyKey_bind {β} (dst src : Ptr) (f : Unit → SolanaM β) (s : SvmState) :
    (copyKey dst src >>= f) s = f () (cpy s dst src) := rfl
theorem copyKey_apply (dst src : Ptr) (s : SvmState) : copyKey dst src s = .ok () (cpy s dst src) := rfl

/-- An account signed / was passed writable. -/
def Signer (s : SvmState) (a : AccountView) : Prop := s.readU8 (a + 1) ≠ 0
def Writable (s : SvmState) (a : AccountView) : Prop := s.readU8 (a + 2) ≠ 0
/-- The account is owned by the program whose id is at `pid`, with exactly `len` bytes of data. -/
def Ours (s : SvmState) (a : AccountView) (pid : Ptr) (len : UInt64) : Prop :=
  key s (a + 40) = key s pid ∧ s.readU64 (a + 80) = len

end SolanaOS
