import DoubleFactorial.Core
import DoubleFactorial.Valuation

/-!
# Excluding large exponents by three small primes

For 129 ≤ n < 10000 this strengthens the cutoff of §4.3 from 41 to 11.
Cubing allows us to compare the contributions from 3, 5, 7 and the upper
bound for the double factorial entirely in integer arithmetic.
-/

namespace DoubleFactorial

set_option autoImplicit false

private def weight357 (n : ℕ) : ℕ := 3 * (n / 3) + 4 * (n / 5) + 5 * (n / 7)

private theorem three_primes_bound {x y n k : ℕ} (hx : x = 2*n ∨ x = 2*n-1)
    (hy : 2 ≤ y) (hk : k.Prime) (h11 : 11 ≤ k) (heq : Adjacent x (y ^ k)) :
    3 ^ (weight357 n - 2) ≤ y ^ 3 := by
  let s : Finset ℕ := {3, 5, 7}
  have hm (p : ℕ) (h : p ∈ s) : p = 3 ∨ p = 5 ∨ p = 7 := by
    simpa only [s, Finset.mem_insert, Finset.mem_singleton] using h
  have hp : ∀ p ∈ s, p.Prime := by
    intro p h
    rcases hm p h with rfl | rfl | rfl <;> decide
  have ho : ∀ p ∈ s, Odd p := by
    intro p h
    rw [Nat.odd_iff]
    rcases hm p h with rfl | rfl | rfl <;> decide
  have hg : ∀ p ∈ s, ¬ k ∣ p * (p - 1) := by
    intro p h hd
    have := hm p h
    rcases hk.dvd_mul.mp hd with d | d
    · have := Nat.le_of_dvd (by omega) d
      omega
    · have := Nat.le_of_dvd (by omega) d
      omega
  have hd := selected_prod_le_base_succ hx hy hk (hk.odd_of_ne_two (by omega)) hp ho hg
    (heq.imp Eq.symm Eq.symm)
  have hp3 : 3 ^ (n/3) * (5 ^ (n/5) * 7 ^ (n/7)) ≤ y + 1 := by
    simpa [s] using hd
  have aux : 3 ^ weight357 n ≤ 3 ^ 2 * y ^ 3 := by
    calc
      _ = (3 ^ (n/3)) ^ 3 * ((3 ^ 4) ^ (n/5) * (3 ^ 5) ^ (n/7)) := by
        rw [weight357, add_assoc, pow_add, pow_add, pow_mul, pow_mul, pow_mul,
          pow_right_comm 3 3]
      _ ≤ (3 ^ (n/3)) ^ 3 * ((5 ^ 3) ^ (n/5) * (7 ^ 3) ^ (n/7)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
          (Nat.pow_le_pow_left (by decide) _))
      _ = (3 ^ (n/3) * (5 ^ (n/5) * 7 ^ (n/7))) ^ 3 := by
        rw [mul_pow, mul_pow, pow_right_comm 5 3, pow_right_comm 7 3]
      _ ≤ (2 * y) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 3 ^ 2 * y ^ 3 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (by decide)
  by_cases hw : 2 ≤ weight357 n
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3 ^ 2)
    rwa [← pow_add, Nat.add_sub_of_le hw]
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    exact Nat.one_le_pow _ _ (by omega)

private theorem height_cube_lt {n F : ℕ} (hn : n < 10000) (hf : F ≤ (n+1)^n) :
    (F + 1) ^ 3 < 3 ^ (26 * n + 2) := by
  have h : F ≤ 10000 ^ n := hf.trans (Nat.pow_le_pow_left hn n)
  have hp : 0 < 10000 ^ n := Nat.pow_pos (by decide)
  calc
    _ ≤ (10000 ^ n * 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ = (10000 ^ 3) ^ n * 2 ^ 3 := by
      rw [mul_pow, pow_right_comm 10000 n]
    _ ≤ (3 ^ 26) ^ n * 2 ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) n)
    _ < (3 ^ 26) ^ n * 3 ^ 2 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    _ = _ := by rw [pow_add, pow_mul]

theorem exclude_exponent_ge_11 {x y k : ℕ} (hx : 256 < x) (hn : (x+1)/2 < 10000)
    (hy : 2 ≤ y) (hk : k.Prime) (h11 : 11 ≤ k)
    (hF : Nat.doubleFactorial x ≤ ((x+1)/2+1)^((x+1)/2)) : ¬ Adjacent x (y^k) := by
  intro heq
  let n := (x+1)/2
  have hx' : x = 2*n ∨ x = 2*n-1 := by unfold n; omega
  have hs := three_primes_bound hx' hy hk h11 heq
  have bound : 26*n + 2 ≤ (weight357 n - 2) * 11 := by
    unfold weight357 n
    omega
  apply (height_cube_lt hn hF).not_ge
  calc
    3 ^ (26*n + 2) ≤ 3 ^ ((weight357 n - 2) * 11) :=
      Nat.pow_le_pow_right (by decide) bound
    _ = (3 ^ (weight357 n - 2)) ^ 11 := pow_mul _ _ _
    _ ≤ (y ^ 3) ^ 11 := Nat.pow_le_pow_left hs 11
    _ ≤ (y ^ 3) ^ k := Nat.pow_le_pow_right (by positivity) h11
    _ = (y ^ k) ^ 3 := pow_right_comm y 3 k
    _ ≤ (Nat.doubleFactorial x + 1) ^ 3 := Nat.pow_le_pow_left (by unfold Adjacent at heq; omega) _

theorem exclude_large_exponent {x y k : ℕ} (hx : 256 < x) (hn : (x+1)/2 < 10000)
    (hy : 2 ≤ y) (hk : k.Prime) (h41 : 41 ≤ k)
    (hF : Nat.doubleFactorial x ≤ ((x+1)/2+1)^((x+1)/2)) : ¬ Adjacent x (y^k) :=
  exclude_exponent_ge_11 hx hn hy hk (by omega) hF

end DoubleFactorial
