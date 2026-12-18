module

public import DoubleFactorial.Divisibility
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Lower bounds for prime valuations in both double factorials

The central binomial coefficient gives a uniform proof. Multiplying the odd
double factorial by a power of two makes it a multiple of n!, and this
does not change its divisibility by powers of odd primes.
-/

public section

namespace DoubleFactorial

set_option autoImplicit false

open scoped Nat

/-- The exact central binomial identity, including n = 0. -/
theorem odd_double_choose (n : ℕ) :
    2 ^ n * (2 * n - 1)‼ = (2 * n).choose n * n ! := by
  have h (x : ℕ) : x ! = x‼ * (x - 1)‼ := by
    cases x with
    | zero => rfl
    | succ i => exact Nat.factorial_eq_mul_doubleFactorial i
  apply Nat.mul_right_cancel (Nat.factorial_pos n)
  calc
    2 ^ n * (2 * n - 1)‼ * n ! = (2 * n)‼ * (2 * n - 1)‼ := by
      rw [Nat.doubleFactorial_two_mul, Nat.mul_right_comm]
    _ = (2 * n)! := (h _).symm
    _ = (2 * n).choose n * n ! * n ! := by
      rw [two_mul, Nat.add_choose_mul_factorial_mul_factorial]

/-- Even the first term of Legendre's formula suffices here. -/
theorem prime_pow_div_dvd_factorial (n : ℕ) {p : ℕ} (hp : p.Prime) :
    p ^ (n / p) ∣ n ! := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial_mul hp]
  exact Nat.le_add_left _ _

/-- The valuation lower bound for n terms of either parity. -/
theorem prime_pow_div_dvd_df {n x p : ℕ} (hx : x = 2 * n ∨ x = 2 * n - 1)
    (hp : p.Prime) (ho : Odd p) : p ^ (n / p) ∣ x‼ := by
  have hd := prime_pow_div_dvd_factorial n hp
  rcases hx with rfl | rfl
  · rw [Nat.doubleFactorial_two_mul]
    exact dvd_mul_of_dvd_right hd _
  · apply (ho.coprime_two_right.pow (n / p) n).dvd_of_dvd_mul_left
    rw [odd_double_choose]
    exact dvd_mul_of_dvd_right hd _

theorem div_le_df_factorization {n x p : ℕ} (hx : x = 2 * n ∨ x = 2 * n - 1)
    (hp : p.Prime) (ho : Odd p) : n / p ≤ (x‼).factorization p := by
  exact (hp.pow_dvd_iff_le_factorization (Nat.doubleFactorial_pos x).ne').mp
    (prime_pow_div_dvd_df hx hp ho)

/-- A common integer lower bound for both signs of the shift in (6). -/
theorem selected_prod_le_base_succ {s : Finset ℕ} {n x k y : ℕ}
    (hx : x = 2 * n ∨ x = 2 * n - 1) (hy : 2 ≤ y) (hk : k.Prime) (hodd : Odd k)
    (hp : ∀ p ∈ s, p.Prime) (ho : ∀ p ∈ s, Odd p)
    (hgood : ∀ p ∈ s, ¬ k ∣ p * (p - 1))
    (heq : y ^ k = x‼ + 1 ∨ y ^ k + 1 = x‼) :
    (∏ p ∈ s, p ^ (n / p)) ≤ y + 1 := by
  have hd : (∏ p ∈ s, p ^ (n / p)) ∣ ∏ p ∈ s, p ^ (x‼).factorization p :=
    Finset.prod_dvd_prod_of_dvd _ _ fun p hs =>
      Nat.pow_dvd_pow p (div_le_df_factorization hx (hp p hs) (ho p hs))
  rcases heq with plus | minus
  · have h := hd.trans (selected_prod_dvd_y_sub_one hk hp hgood plus)
    exact (Nat.le_of_dvd (by omega) h).trans (by omega)
  · have h := hd.trans (selected_prod_dvd_y_add_one hk hodd hp hgood minus)
    exact Nat.le_of_dvd (by omega) h

/-- An integer estimate for the logarithmic loss in (6). -/
theorem base_succ_pow_le {y k F : ℕ} (hy : 2 ≤ y) (hk : 0 < k)
    (hF : 0 < F) (heq : y ^ k = F + 1 ∨ y ^ k + 1 = F) :
    (y + 1) ^ k ≤ 3 ^ k * F := by
  have h2 : 2 ≤ 2 ^ k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k from hk))
  have hup : y ^ k ≤ 2 ^ k * F :=
    le_trans (show y ^ k ≤ 2 * F by omega) (Nat.mul_le_mul_right F h2)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ k)
  calc
    2 ^ k * (y + 1) ^ k = (2 * (y + 1)) ^ k := (mul_pow _ _ _).symm
    _ ≤ (3 * y) ^ k := Nat.pow_le_pow_left (by omega) k
    _ = 3 ^ k * y ^ k := mul_pow _ _ _
    _ ≤ 3 ^ k * (2 ^ k * F) := Nat.mul_le_mul_left _ hup
    _ = 2 ^ k * (3 ^ k * F) := mul_left_comm _ _ _

open Real in
theorem log_base_succ_bound {n k F y : ℕ} (hn : 0 < n) (hy : 2 ≤ y)
    (hk : 0 < k) (hF : 0 < F) (heq : y ^ k = F + 1 ∨ y ^ k + 1 = F)
    (hlog : log F ≤ n * log ((n : ℝ) + 1)) :
    log ((y : ℝ) + 1) / n ≤ log ((n : ℝ) + 1) / k + log 3 / n := by
  have r : ((y : ℝ) + 1) ^ k ≤ 3 ^ k * (F : ℝ) := by
    exact_mod_cast base_succ_pow_le hy hk hF heq
  have h := log_le_log (by positivity) r
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow] at h
  field_simp
  linarith only [h, hlog]

private theorem floor_term {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    (n : ℝ) * (1 / (p : ℝ) - 1 / n) ≤ ((n / p : ℕ) : ℝ) := by
  have h : n < p * (n / p + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div n p
    have := Nat.mod_lt n hp
    omega
  have hr : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h
  rw [mul_sub, mul_one_div, mul_one_div, div_self (by positivity)]
  exact (sub_le_iff_le_add).mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))

open Real in
/-- Taking logs of the product estimate. Primes larger than n may be
included, in which case their contributions to the left are negative. -/
theorem log_product_lower {s : Finset ℕ} {n z : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ s, p.Prime) (h : (∏ p ∈ s, p ^ (n / p)) ≤ z) :
    ∑ p ∈ s, (1 / (p : ℝ) - 1 / n) * log p ≤ log z / n := by
  have hprod : (∏ p ∈ s, (p : ℝ) ^ (n / p)) ≤ (z : ℝ) := by exact_mod_cast h
  have hpos : ∀ p ∈ s, 0 < (p : ℝ) ^ (n / p) :=
    fun p hs => pow_pos (by exact_mod_cast (hp p hs).pos) _
  have hlog := log_le_log (Finset.prod_pos hpos) hprod
  rw [log_prod (fun p hs => (hpos p hs).ne')] at hlog
  simp only [log_pow] at hlog
  rw [le_div_iff₀ (by positivity), mul_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) hlog
  intro p hs
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (floor_term hn (hp p hs).pos)
    (log_nonneg (by exact_mod_cast (hp p hs).one_le))

open Real in
/-- The prime sum estimate (6), given the elementary height estimate (3). -/
theorem selected_log_bound {s : Finset ℕ} {n x k y : ℕ} (hn : 0 < n)
    (hx : x = 2 * n ∨ x = 2 * n - 1) (hy : 2 ≤ y) (hk : k.Prime) (hodd : Odd k)
    (hp : ∀ p ∈ s, p.Prime) (ho : ∀ p ∈ s, Odd p)
    (hgood : ∀ p ∈ s, ¬ k ∣ p * (p - 1))
    (heq : y ^ k = x‼ + 1 ∨ y ^ k + 1 = x‼)
    (hF : log (x‼ : ℝ) ≤ n * log ((n : ℝ) + 1)) :
    ∑ p ∈ s, (1 / (p : ℝ) - 1 / n) * log p ≤ log ((n : ℝ) + 1) / k + log 3 / n := by
  have hl := log_product_lower hn hp (selected_prod_le_base_succ hx hy hk hodd hp ho hgood heq)
  rw [Nat.cast_add, Nat.cast_one] at hl
  exact hl.trans (log_base_succ_bound hn hy hk.pos (Nat.doubleFactorial_pos x) heq hF)

end DoubleFactorial
