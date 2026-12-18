import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-! Exact specification, verification of the five triples and reduction to
prime exponents. No analytic estimate or external computation is imported. -/
set_option autoImplicit false
namespace DoubleFactorial

/-- Absolute difference one, expressed without truncated subtraction. -/
abbrev Adjacent (x z : ℕ) : Prop :=
  Nat.doubleFactorial x + 1 = z ∨ Nat.doubleFactorial x = z + 1

abbrev Listed (x y k : ℕ) : Prop :=
  (x = 3 ∧ y = 2 ∧ k = 2) ∨ (x = 4 ∧ y = 3 ∧ k = 2) ∨
  (x = 5 ∧ y = 4 ∧ k = 2) ∨ (x = 5 ∧ y = 2 ∧ k = 4) ∨
  (x = 6 ∧ y = 7 ∧ k = 2)

def Classification : Prop :=
  ∀ x y k : ℕ, 1 ≤ x → 2 ≤ y → 2 ≤ k → (Adjacent x (y ^ k) ↔ Listed x y k)

theorem of_listed {x y k : ℕ} (h : Listed x y k) : Adjacent x (y ^ k) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact Or.inl rfl

set_option synthInstance.maxSize 8192 in
private theorem smallTable :
    ∀ x : Fin 7, ∀ y : Fin 8, ∀ k : Fin 6,
      2 ≤ y.val → 2 ≤ k.val → Adjacent x.val (y.val ^ k.val) →
        Listed x.val y.val k.val := by
  unfold Adjacent Listed
  set_option maxRecDepth 8000 in decide +kernel

theorem small {x y k : ℕ} (hx : x ≤ 6) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    Adjacent x (y ^ k) ↔ Listed x y k := by
  refine ⟨fun h => ?_, of_listed⟩
  have hF : Nat.doubleFactorial x ≤ 48 := by interval_cases x <;> decide
  have hz : y ^ k ≤ 49 := by unfold Adjacent at h; omega
  have by8 : y < 8 := by
    by_contra! h8
    have e : 64 ≤ y ^ k :=
      (Nat.pow_le_pow_left h8 2).trans (Nat.pow_le_pow_right (by omega) hk)
    omega
  have bk6 : k < 6 := by
    by_contra! h6
    have e : 64 ≤ y ^ k :=
      (Nat.pow_le_pow_left hy 6).trans (Nat.pow_le_pow_right (by omega) h6)
    omega
  exact smallTable ⟨x, by omega⟩ ⟨y, by8⟩ ⟨k, bk6⟩ hy hk h

/-- A counterexample beyond the listed indices gives a prime exponent
at the very same index, with the same sign. -/
theorem reduce_exponent {y k : ℕ} (hy : 2 ≤ y) (hk : 2 ≤ k) :
    ∃ b p : ℕ, 2 ≤ b ∧ Nat.Prime p ∧ y ^ k = b ^ p := by
  obtain ⟨p, hp, d, hd⟩ := Nat.exists_prime_and_dvd (n := k) (by omega)
  have hd0 : d ≠ 0 := by intro e; rw [e, Nat.mul_zero] at hd; omega
  exact ⟨y ^ d, p, hy.trans (Nat.le_self_pow hd0 y), hp,
    by rw [hd, Nat.mul_comm p d, Nat.pow_mul]⟩

/-- States the exact target remaining outside x = 1,...,6. -/
def PrimeExclusion : Prop :=
  ∀ x b p : ℕ, 7 ≤ x → 2 ≤ b → Nat.Prime p → ¬ Adjacent x (b ^ p)

theorem classification_iff_prime_exclusion : Classification ↔ PrimeExclusion := by
  constructor
  · intro hc x b p hx hb hp h
    have hl := (hc x b p (by omega) hb hp.two_le).mp h
    unfold Listed at hl
    omega
  · intro hp x y k _ hy hk
    by_cases hx : x ≤ 6
    · exact small hx hy hk
    refine ⟨fun h => ?_, of_listed⟩
    obtain ⟨b, p, hb, hprime, heq⟩ := reduce_exponent hy hk
    rw [heq] at h
    exact (hp x b p (by omega) hb hprime h).elim

end DoubleFactorial
