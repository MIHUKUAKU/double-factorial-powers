module

public import DoubleFactorial.Height
public import Mathlib.Tactic.FieldSimp

/-!
# Discrete propagation of the cubic prime-weight inequality

The term at a newly admitted prime has weight zero. Hence the first
difference depends only on the sum of the logarithms up to the old endpoint.
The initial finite bound and the uniform theta estimate are separate inputs.
-/

public section
namespace DoubleFactorial
open Real
set_option autoImplicit false

/-- Odd primes for which cubing permutes the units modulo every prime power. -/
def cubeSet (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p ∧ ¬ 3 ∣ p * (p - 1))

def CubeTheta : Prop :=
  ∀ n : ℕ, 10000 ≤ n → 0.47 * (n : ℝ) ≤ ∑ p ∈ cubeSet n, log p

noncomputable def cubeWeight (n : ℕ) : ℝ :=
  ∑ p ∈ cubeSet n, (1 / (p : ℝ) - 1 / n) * log p

theorem cube_weight_step (n : ℕ) :
    cubeWeight (n + 1) = cubeWeight n +
      (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) * ∑ p ∈ cubeSet n, log p := by
  have hsub : cubeSet n ⊆ cubeSet (n + 1) := by
    intro p hp
    simp only [cubeSet, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hstep : cubeWeight (n + 1) = ∑ p ∈ cubeSet n,
      (1 / (p : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * log p := by
    unfold cubeWeight
    symm
    apply Finset.sum_subset hsub
    intro p hp hp'
    have hpn : p = n + 1 := by
      simp only [cubeSet, Finset.mem_filter, Finset.mem_range] at hp hp'
      by_contra h
      exact hp' ⟨by omega, hp.2⟩
    rw [hpn, sub_self, zero_mul]
  rw [hstep, Nat.cast_add, Nat.cast_one]
  unfold cubeWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem cube_weight_growth (hθ : CubeTheta) (n : ℕ) (hn : 10000 ≤ n) :
    cubeWeight n + 0.47 / ((n : ℝ) + 1) ≤ cubeWeight (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [cube_weight_step]
  refine add_le_add le_rfl ?_
  calc
    _ = (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) * (0.47 * (n : ℝ)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hθ n hn)
      (sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hn' (by linarith)))

private theorem cube_log_increment (x : ℝ) (hx : 0 < x) :
    log (x + 1 + 1) / 3 + log 3 / (x + 1) ≤
      (log (x + 1) / 3 + log 3 / x) + 0.47 / (x + 1) := by
  have hl := log_le_sub_one_of_pos (show 0 < (x + 1 + 1) / (x + 1) by positivity)
  rw [log_div (by positivity) (by positivity),
      show (x + 1 + 1) / (x + 1) - 1 = 1 / (x + 1) by field_simp; ring] at hl
  have ht := div_le_div_of_nonneg_left (log_nonneg (show (1 : ℝ) ≤ 3 by norm_num))
    hx (show x ≤ x + 1 by linarith)
  have hb : 1 / (x + 1) ≤ 3 * (0.47 / (x + 1)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith only [hl, ht, hb]

private theorem cube_log_start :
    log ((10000 : ℝ) + 1) / 3 + log 3 / 10000 < 3.09 := by
  have h := log_le_sub_one_of_pos (show 0 < ((10000 : ℝ) + 1) / 10^4 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_ten_eq] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, log_two_lt_d9, log_five_lt_d9, log_three_lt_d9]

theorem cube_growth (hθ : CubeTheta)
    (h0 : 3.09 ≤ ∑ p ∈ cubeSet 10000, (1 / (p : ℝ) - 1 / (10000 : ℝ)) * log p)
    (n : ℕ) (hn : 10000 ≤ n) :
    log ((n : ℝ) + 1) / 3 + log 3 / n <
      ∑ p ∈ cubeSet n, (1 / (p : ℝ) - 1 / n) * log p := by
  change log ((n : ℝ) + 1) / 3 + log 3 / n < cubeWeight n
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 3.09 ≤ cubeWeight 10000 := by
      unfold cubeWeight
      rw [show ((10000 : ℕ) : ℝ) = 10000 by norm_num]
      exact h0
    rw [show ((10000 : ℕ) : ℝ) = 10000 by norm_num]
    exact cube_log_start.trans_le hh
  | succ n hn ih =>
    rw [Nat.cast_succ]
    have hi := cube_log_increment (n : ℝ) (by exact_mod_cast (show 0 < n by omega))
    exact hi.trans_lt ((add_lt_add_of_lt_of_le ih le_rfl).trans_le (cube_weight_growth hθ n hn))

end DoubleFactorial
