import DoubleFactorial.Valuation
import DoubleFactorial.Height
namespace DoubleFactorial.Hotta
open Real
noncomputable section
def W (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, f (n.factorization p) * log p

lemma facpos {p n : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp : p ∈ n.factorization.support))

lemma expansion {n : ℕ} (hn : 0 < n) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  have e := congrArg (fun z : ℕ => log z) (Nat.prod_primeFactors_pow_factorization hn.ne')
  simp only [Nat.cast_prod, Nat.cast_pow] at e
  rw [log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Nat.pos_of_mem_primeFactors hp).ne'))] at e
  simpa only [log_pow] using e

lemma addW (f : ℕ → ℝ) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (h : b.Coprime c) :
    W f (b*c) = W f b + W f c := by
  unfold W
  rw [h.primeFactors_mul, Finset.sum_union h.disjoint_primeFactors,
    Nat.factorization_mul hb.ne' hc.ne']
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hz : c.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by simpa using (Finset.disjoint_left.mp h.disjoint_primeFactors hp))
    simp [hz]
  · apply Finset.sum_congr rfl
    intro p hp
    have hz : b.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by simpa using (Finset.disjoint_left.mp h.disjoint_primeFactors.symm hp))
    simp [hz]

lemma lower {f w : ℕ → ℝ} {a : ℝ} {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, a * (n.factorization p : ℝ) - w (n.factorization p) ≤
      f (n.factorization p)) : a * log n - W w n ≤ W f n := by
  unfold W
  rw [expansion hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← mul_assoc, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (h p hp)
    (log_nonneg (by exact_mod_cast Nat.pos_of_mem_primeFactors hp : (1:ℝ) ≤ p))

lemma powerGain {g : ℕ → ℝ} (h : ∀ m : ℕ, 5 ≤ m → 0.09949 * m ≤ g m)
    {y k : ℕ} (hy : 2 ≤ y) (hk : 5 ≤ k) :
    0.09949 * log ((y^k : ℕ) : ℝ) ≤ W g (y^k) := by
  have b := lower (f := g) (w := fun _ => 0) (a := 0.09949)
    (n := y^k) (by positivity) (by
      intro p hp
      rw [sub_zero]
      apply h
      have hm := facpos hp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hm ⊢
      exact hk.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hm)))
  simpa [W] using b

/-- Ordered estimate after the local corrections at 2 and 3 and the
off-product costs have been accounted for. This is an input. -/
def Ordered (f g : ℕ → ℝ) : Prop :=
  ∀ b c d : ℕ, 0 < b → 0 < c → 0 < d → b.Coprime c →
    (b+d=c ∨ c+d=b) → W f b + W g c ≤
      log (max b c : ℕ) / 3 + 2/3 * log d + 19

theorem toPower {f g v : ℕ → ℝ} (ho : Ordered f g)
    (hf : ∀ m : ℕ, 0 < m → 0.328488 * m - v m ≤ f m)
    (hg : ∀ m : ℕ, 5 ≤ m → 0.09949 * m ≤ g m) : PowerSpectral (W v) := by
  intro b y k hb hy hk he
  let c := y^k
  have hc : 0 < c := by unfold c; positivity
  have adj : b+1=c ∨ c+1=b := he.imp id Eq.symm
  have co : b.Coprime c := by
    rcases adj with h|h
    · rw [← h]; simp
    · rw [← h]; simp
  have a := ho b c 1 hb hc (by decide) co adj
  rw [Nat.cast_one, log_one, mul_zero, add_zero] at a
  have u := lower (f := f) (w := v) (a := 0.328488) hb (fun _ hp => hf _ (facpos hp))
  have t : 0.09949 * log c ≤ W g c := powerGain hg hy hk
  have r := log_le_log (by positivity : (0:ℝ) < (max b c : ℕ))
    (show ((max b c : ℕ) : ℝ) ≤ 2 * b by exact_mod_cast (show max b c ≤ 2*b by omega))
  have s := log_le_log (by positivity : (0:ℝ) < b)
    (show (b : ℝ) ≤ 2 * c by exact_mod_cast (show b ≤ 2*c by omega))
  rw [log_mul (by norm_num) (by positivity)] at r s
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)]

theorem toSquare {f g e : ℕ → ℝ} (ho : Ordered f g)
    (h : ∀ m : ℕ, 0 < m → 0.23567 * m - e m ≤ (f m + g m)/2) :
    SquareSpectral (W e) := by
  intro b d hb hd co bal
  let c := b+d
  have hd' : 0 < d := by omega
  have hc : 0 < c := by unfold c; omega
  have bc : b ≤ c := by unfold c; omega
  have a := ho b c d hb hc hd' co (.inl rfl)
  have a' := ho c b d hc hb hd' co.symm (.inr rfl)
  rw [max_eq_right bc] at a
  rw [max_eq_left bc] at a'
  have prod : 0 < b*c := Nat.mul_pos hb hc
  have u := lower (f := fun m => (f m + g m)/2) (w := e) (a := 0.23567)
    prod (fun _ hp => h _ (facpos hp))
  have avg (n : ℕ) : W (fun m => (f m + g m)/2) n = (W f n + W g n)/2 := by
    unfold W
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [avg, addW f hb hc co, addW g hb hc co] at u
  have r := log_le_log (by positivity : (0:ℝ) < (c:ℝ)^2)
    (show (c:ℝ)^2 ≤ 9 * ((b*c : ℕ) : ℝ) by exact_mod_cast bal)
  rw [log_pow, log_mul (by norm_num) (by positivity)] at r
  norm_num only [Nat.cast_ofNat] at r
  have nine : log 9 ≤ 4 := by
    rw [show (9:ℝ) = 3^2 by norm_num, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  change 0.069 * log ((b*c : ℕ) : ℝ) < W e (b*c) + 2/3 * log d + 20
  linarith [log_nonneg (show (1:ℝ) ≤ (b*c : ℕ) by exact_mod_cast prod)]
#print axioms toSquare
#print axioms toPower
end
end DoubleFactorial.Hotta
