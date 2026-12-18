import DoubleFactorial.Reduction
import DoubleFactorial.OddLayers

namespace DoubleFactorial.PrimeWeights
open Real
def approxLog (p : ℕ) : ℚ := (Nat.log 2 (p^128) : ℚ) * (6931/10000) / 128

lemma approx_le {p : ℕ} (hp : 0 < p) : (approxLog p : ℝ) ≤ log p := by
  have u := Nat.pow_log_le_self 2 (pow_ne_zero 128 hp.ne')
  have h := log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 (p^128))
    (show (2:ℝ) ^ Nat.log 2 (p^128) ≤ (p:ℝ)^128 by exact_mod_cast u)
  rw [log_pow, log_pow] at h
  unfold approxLog
  push_cast at h ⊢
  rw [div_le_iff₀ (by norm_num), mul_comm (log _)]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] :
    (6931:ℝ)/10000 ≤ log 2) (by positivity)) h

def score (s : Finset ℕ) : ℚ :=
  ∑ p ∈ s, (1 / (p : ℚ) - 1 / 10000) * approxLog p

lemma score_le {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p ∧ p ≤ 10000) :
    (score s : ℝ) ≤ ∑ p ∈ s, (1 / (p : ℝ) - 1 / 10000) * log p := by
  unfold score
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨a,b⟩ := hs p hp
  rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (approx_le a)
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast b)))

def testSet (k : ℕ) : Finset ℕ :=
  (Finset.range (if k < 17 then 1001 else 12)).filter
    (fun p => p.Prime ∧ Odd p ∧ (17 ≤ k ∨ ¬ k ∣ p*(p-1)))

lemma testBound {k : ℕ} (hk : k.Prime) (h5 : 5 ≤ k) :
    18.5 / ((min k 17 : ℕ) : ℚ) + 0.001 ≤ score (testSet k) := by
  by_cases ha : 17 ≤ k
  · have eq : testSet k = testSet 17 := by simp [testSet,ha, Nat.not_lt.mpr ha]
    rw [eq,min_eq_right ha]
    native_decide
  have hc : k=5 ∨ k=7 ∨ k=11 ∨ k=13 := by
    interval_cases k <;> first | decide | norm_num at hk
  rcases hc with rfl|rfl|rfl|rfl <;> native_decide

lemma cubeInitial :
    3.09 ≤ ∑ p ∈ cubeSet 10000, (1 / (p : ℝ) - 1 / 10000) * log p := by
  have h : (309/100:ℚ) ≤ score (cubeSet 10000) := by native_decide
  have h' := Rat.cast_le (K := ℝ) |>.mpr h
  norm_num at h'
  refine le_trans ?_ (score_le (s := cubeSet 10000) ?_)
  · linarith
  · intro p hp
    obtain ⟨ha,hp',_⟩ := Finset.mem_filter.mp hp
    exact ⟨hp'.pos, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩

lemma valid {k p : ℕ} (hk : k.Prime) (h : p ∈ testSet k) :
    p.Prime ∧ Odd p ∧ ¬ k ∣ p*(p-1) ∧ p ≤ 10000 := by
  obtain ⟨ha,hp,ho,hg⟩ := Finset.mem_filter.mp h
  have hb := Finset.mem_range.mp ha
  refine ⟨hp,ho,?_,by split at hb <;> omega⟩
  rcases hg with hg|hg
  · rw [ite_eq_right (Nat.not_lt.mpr hg)] at hb
    have := hp.two_le
    intro hd
    rcases hk.dvd_mul.mp hd with d|d
    · have := Nat.le_of_dvd hp.pos d
      omega
    · have := Nat.le_of_dvd (by omega : 0 < p-1) d
      omega
  · exact hg

set_option maxHeartbeats 2000000 in
theorem high : HighWindow := by
  intro x y k hn hu hy hk h5 he
  have hlow := Rat.cast_le (K := ℝ) |>.mpr (testBound hk h5)
  push_cast at hlow
  have low := score_le (s := testSet k) (fun p hp =>
    ⟨(valid hk hp).1.pos, (valid hk hp).2.2.2⟩)
  have upper := selected_log_bound (s := testSet k) (n := (x+1)/2) (by omega)
    (by omega : x = 2*((x+1)/2) ∨ x = 2*((x+1)/2)-1) hy hk
    (hk.eq_two_or_odd.resolve_left (by omega) |> Nat.odd_iff.mpr)
    (fun p hp => (valid hk hp).1) (fun p hp => (valid hk hp).2.1)
    (fun p hp => (valid hk hp).2.2.1) (he.imp Eq.symm Eq.symm) (log_dfactorial_upper x)
  have top := (high_rhs_lt hn hu h5)
  push_cast at top
  have bot := low.trans ((prime_sum_mono hn).trans upper)
  exact top.not_ge (hlow.trans bot)

/-- The remaining external inputs are separated from the single odd-square
computation. No hypothesis concerning double-factorial weights is needed. -/
theorem fromLiterature (rs : Layers.RS) (ht : CubeTheta)
    (hs : SquareSpectral (Hotta.W Hotta.E)) (hp : PowerSpectral (Hotta.W Hotta.V))
    (ho : OddWindow) : Classification :=
  reduction hs hp (Layers.weights rs) ht cubeInitial ho high

#print axioms high
#print axioms cubeInitial
#print axioms fromLiterature
end DoubleFactorial.PrimeWeights
