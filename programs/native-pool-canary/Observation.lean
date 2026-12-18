import Lean
/-! Pure arithmetic model of the final observation guards.
This is not a refinement proof for the entrypoint or its ELF. -/
namespace NativePoolCanary.Observation

structure Balances where
  tokens : Nat
  claims : Nat
  retired : Nat
  floor : Nat
  sol : Nat
  active : Nat
  fee : Nat
  vaultAmount : Nat
  poolLamports : Nat

def u64Limit : Nat := 2 ^ 64

def Accepts (b : Balances) : Prop :=
  b.fee < 10000 ∧ b.active ≤ b.claims ∧
  b.tokens + b.claims + b.retired < u64Limit ∧
  b.floor + b.sol < u64Limit ∧
  b.vaultAmount = b.tokens + b.claims + b.retired ∧
  b.poolLamports = b.floor + b.sol

theorem activeCovered (b : Balances) (h : Accepts b) :
    b.active ≤ b.vaultAmount := by
  obtain ⟨_, ha, _, _, hv, _⟩ := h
  omega

theorem nativeReserveCovered (b : Balances) (h : Accepts b) :
    b.sol ≤ b.poolLamports := by
  obtain ⟨_, _, _, _, _, hp⟩ := h
  omega

theorem rejectsShortVault (b : Balances)
    (h : b.vaultAmount < b.tokens + b.claims + b.retired) : ¬ Accepts b := by
  intro ok
  obtain ⟨_, _, _, _, hv, _⟩ := ok
  omega

theorem rejectsShortLamports (b : Balances)
    (h : b.poolLamports < b.floor + b.sol) : ¬ Accepts b := by
  intro ok
  obtain ⟨_, _, _, _, _, hp⟩ := ok
  omega

theorem rejectsOverflow (b : Balances)
    (h : u64Limit ≤ b.tokens + b.claims + b.retired) : ¬ Accepts b := by
  intro ok
  obtain ⟨_, _, hs, _, _, _⟩ := ok
  omega

/-- The sum of floor and reserve must also fit in a 64-bit word. -/
theorem rejectsNativeOverflow (b : Balances)
    (h : u64Limit ≤ b.floor + b.sol) : ¬ Accepts b := by
  intro ok
  exact Nat.not_lt_of_ge h ok.2.2.2.1

#print axioms activeCovered
#print axioms nativeReserveCovered
#print axioms rejectsShortVault
#print axioms rejectsShortLamports
#print axioms rejectsOverflow
#print axioms rejectsNativeOverflow

end NativePoolCanary.Observation
