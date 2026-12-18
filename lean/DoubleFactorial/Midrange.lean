module

public import DoubleFactorial.Height

/-!
# Elementary estimates for the intermediate range of prime exponents
-/
public section
namespace DoubleFactorial

open Real
set_option autoImplicit false

/-- Cap the denominator at 17 so that one set of small primes can handle
every larger exponent at once. -/
theorem high_rhs_lt {n k : ℕ} (hn : 10000 ≤ n) (hu : n < 100000000) (hk : 5 ≤ k) :
    log ((n : ℝ) + 1) / k + log 3 / n < 18.5 / ((min k 17 : ℕ) : ℝ) + 0.001 := by
  have nlo : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have nhi : (n : ℝ) + 1 ≤ (10 : ℝ)^8 := by
    norm_num
    exact_mod_cast (show n + 1 ≤ 100000000 by omega)
  have hlog := log_le_log (by positivity) nhi
  rw [log_pow, log_ten_eq] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hl : log ((n : ℝ) + 1) < 18.5 := by
    linarith only [hlog,log_two_lt_d9,log_five_lt_d9]
  have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have mpos : 0 < ((min k 17 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < min k 17 by omega)
  have mle : ((min k 17 : ℕ) : ℝ) ≤ k := by exact_mod_cast (min_le_left k 17)
  have top : log ((n : ℝ) + 1) / k < 18.5 / ((min k 17 : ℕ) : ℝ) :=
    (div_lt_div_of_pos_right hl kpos).trans_le
      (div_le_div_of_nonneg_left (by norm_num) mpos mle)
  apply add_lt_add top
  rw [div_lt_iff₀ (show (0 : ℝ) < n by linarith)]
  linarith only [log_three_lt_d9,nlo]

/-- For n ≥ 10⁴ the logarithmic sum is bounded from below by its initial value.
No primality assumption is needed, even a zero index contributes zero. -/
theorem prime_sum_mono {s : Finset ℕ} {n : ℕ} (hn : 10000 ≤ n) :
    ∑ p ∈ s, (1 / (p : ℝ) - 1 / (10000 : ℝ)) * log p ≤
      ∑ p ∈ s, (1 / (p : ℝ) - 1 / (n : ℝ)) * log p := by
  have nlo : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (1 : ℝ) / n ≤ 1 / (10000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) nlo
  apply Finset.sum_le_sum
  intro p _
  have hl : 0 ≤ log p := by
    by_cases hp : p = 0
    · simp [hp]
    · exact log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hr _) hl

end DoubleFactorial
