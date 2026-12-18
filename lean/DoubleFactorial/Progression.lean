import DoubleFactorial.CubeGrowth
namespace DoubleFactorial
open Real
noncomputable section

def theta32 (n : ℕ) := ∑ p ∈ (Finset.range (n+1)).filter
    (fun p => p.Prime ∧ p%3=2), log p

/-- Only the lower sides of the two published error estimates are used. -/
structure RR : Prop where
  small : ∀ n : ℕ, 10000 ≤ n → n ≤ 10^10 →
    (n:ℝ)/2 - 2.072 * √(n:ℝ) ≤ theta32 n
  large : ∀ n : ℕ, 10^10 ≤ n →
    (n:ℝ)/2 - 0.004560 * n / 2 ≤ theta32 n

lemma progression_le {n : ℕ} :
    theta32 n ≤ log 2 + ∑ p ∈ cubeSet n, log p := by
  have h2 : 2 ∉ cubeSet n := by
    intro h
    exact (by decide : ¬ Odd 2) (Finset.mem_filter.mp h).2.2.1
  rw [show log 2 = log ((2:ℕ):ℝ) by norm_num, ← Finset.sum_insert (f := fun p : ℕ => log p) h2]
  unfold theta32
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨ha,hp,he⟩ := Finset.mem_filter.mp hp
    by_cases ht : p = 2
    · exact Finset.mem_insert.mpr (.inl ht)
    refine Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨ha,hp,Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left ht),?_⟩))
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with d|d <;> omega
  · intro p hp _
    have ht : 1 ≤ p := by
      rcases Finset.mem_insert.mp hp with h|h
      · omega
      exact (Finset.mem_filter.mp h).2.1.one_le
    exact log_nonneg (by exact_mod_cast ht)

theorem cubeTheta_of_RR (h : RR) : CubeTheta := by
  intro n hn
  have hr : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have top := progression_le (n := n)
  by_cases he : n ≤ 10^10
  · have sq : √(n:ℝ) ≤ (n:ℝ)/100 := by
      apply Real.sqrt_le_iff.mpr
      have t := mul_nonneg (sub_nonneg.mpr hr) (by positivity : 0 ≤ (n:ℝ))
      exact ⟨by positivity, by nlinarith⟩
    linarith only [hr,top,sq,h.small n hn he,log_two_lt_d9]
  · linarith only [hr,top,h.large n (le_of_not_ge he),log_two_lt_d9]
#print axioms cubeTheta_of_RR
end
end DoubleFactorial
