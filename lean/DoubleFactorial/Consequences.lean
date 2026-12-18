import DoubleFactorial.LargeExponent
import DoubleFactorial.CubeGrowth

/-! Consequences of the valuation and height estimates. -/
set_option autoImplicit false
namespace DoubleFactorial

/-- Eliminate the auxiliary upper-bound hypothesis in the three-prime test. -/
theorem no_large_prime_below_10000 {x y k : ℕ} (hx : 256 < x)
    (hn : (x+1)/2 < 10000) (hy : 2 ≤ y) (hk : k.Prime) (h11 : 11 ≤ k) :
    ¬ Adjacent x (y^k) := by
  apply exclude_exponent_ge_11 hx hn hy hk h11
  let n := (x+1)/2
  change Nat.doubleFactorial x ≤ (n+1)^n
  rcases (show x = 2*n ∨ x = 2*n-1 by unfold n; omega) with h|h
  · rw [h]
    exact even_dfactorial_upper n
  · rw [h]
    exact (odd_le_even_dfactorial n).trans (even_dfactorial_upper n)

/-- An actual solution would contradict the propagated lower bound.
Both analytic and finite inputs to the propagation are explicit. -/
theorem cube_cutoff (hθ : CubeTheta)
    (h0 : 3.09 ≤ ∑ p ∈ cubeSet 10000, (1 / (p : ℝ) - 1 / (10000 : ℝ)) * Real.log p)
    {x y : ℕ} (hy : 2 ≤ y) (hadj : Adjacent x (y^3)) : (x+1)/2 < 10000 := by
  by_contra! hn
  let n := (x+1)/2
  have shape : x = 2*n ∨ x = 2*n-1 := by unfold n; omega
  have good (p : ℕ) (hp : p ∈ cubeSet n) : p.Prime ∧ Odd p ∧ ¬ 3 ∣ p * (p-1) :=
    (Finset.mem_filter.mp hp).2
  have upper := selected_log_bound (s := cubeSet n) (by unfold n; omega)
    shape hy (by decide : Nat.Prime 3) (by decide)
    (fun p hp => (good p hp).1) (fun p hp => (good p hp).2.1)
    (fun p hp => (good p hp).2.2) (hadj.imp Eq.symm Eq.symm) (log_dfactorial_upper x)
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at upper
  exact (cube_growth hθ h0 n hn).not_ge upper

end DoubleFactorial
