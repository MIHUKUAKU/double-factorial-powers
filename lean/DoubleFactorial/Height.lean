module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Double factorial heights and cutoffs

The lower height bound is unconditional. We deduce it from the global
Stirling inequality and a squared Wallis-type comparison proved by induction.
The cutoff theorems explicitly require the spectral inequalities and the
bounds for the prime weights. These inputs are propositions, not axioms.
-/

public section
namespace DoubleFactorial
open Real
open scoped Nat
set_option autoImplicit false

/-- A squared comparison avoids using square roots in the induction. -/
theorem even_odd_square_comparison (n : ℕ) (hn : 1 ≤ n) :
    ((2*n)‼)^2 ≤ 4*n*((2*n-1)‼)^2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,
        show 2*n+2-1 = (2*n-1)+2 by omega,
        Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two,
        show (2*n-1)+2 = 2*n+1 by omega, mul_pow, mul_pow]
    calc
      _ ≤ (2*n+2)^2 * (4*n*((2*n-1)‼)^2) := Nat.mul_le_mul_left _ ih
      _ = (4*(2*n+2)*n*(2*n+2)) * ((2*n-1)‼)^2 := by ring
      _ ≤ 4*(n+1)*((2*n+1)^2*((2*n-1)‼)^2) := by
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        nlinarith

private theorem log_even_stronger (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * (log (2*(n:ℝ)) - 1) + log n / 2 + log 4 / 2 ≤ log ((2*n)‼ : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpi : log 4 ≤ log (2*π) := log_le_log (by norm_num) (by linarith [two_le_pi])
  have hst := Stirling.le_log_factorial_stirling (n:=n) (by omega)
  rw [Nat.doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    log_mul (x := (2:ℝ)^n) (by positivity) (by positivity), log_pow, log_mul (by norm_num) (by linarith)]
  linarith

theorem log_even_dfactorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*(log (2*(n:ℝ))-1) ≤ log ((2*n)‼ : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [log_even_stronger n hn, log_nonneg hn', log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

theorem log_odd_dfactorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*(log (2*(n:ℝ))-1) ≤ log ((2*n-1)‼ : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : ((2*n)‼ : ℝ)^2 ≤ 4*(n:ℝ)*((2*n-1)‼ : ℝ)^2 := by
    exact_mod_cast even_odd_square_comparison n hn
  have hc' := log_le_log (by positivity) hc
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_pow,log_mul (by norm_num) (by linarith)] at hc'
  norm_num only [Nat.cast_ofNat] at hc'
  linarith [log_even_stronger n hn]

private theorem log_at_cutoff {n : ℕ} (hn : 100000000 ≤ n) :
    19.1 < log (2*(n:ℝ)) := by
  have hn' : (10:ℝ)^8 ≤ n := by norm_num; exact_mod_cast hn
  have hl := log_le_log (by norm_num) hn'
  rw [log_pow, log_ten_eq] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [log_mul (by norm_num) (by positivity)]
  linarith [log_two_gt_d9,log_five_gt_d9]

private theorem log_at_even_cutoff {n : ℕ} (hn : 100000 ≤ n) :
    12 < log (2*(n:ℝ)) := by
  have hn' : (10:ℝ)^5 ≤ n := by norm_num; exact_mod_cast hn
  have hl := log_le_log (by norm_num) hn'
  rw [log_pow, log_ten_eq] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [log_mul (by norm_num) (by positivity)]
  linarith [log_two_gt_d9,log_five_gt_d9]

/-- The upper bound in (3), in multiplicative form. Reflect the factors
around the midpoint of their index interval and multiply in pairs. -/
theorem even_dfactorial_upper (n : ℕ) : (2*n)‼ ≤ (n+1)^n := by
  let f : ℕ → ℕ := fun i => 2*(i+1)
  have h : ((2*n)‼)^2 ≤ ((n+1)^n)^2 := by
    calc
      _ = (∏ i ∈ Finset.range n, f i) * ∏ i ∈ Finset.range n, f (n-1-i) := by
        rw [Finset.prod_range_reflect, sq, Nat.doubleFactorial_eq_prod_even]
      _ = ∏ i ∈ Finset.range n, f i * f (n-1-i) := by rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ _i ∈ Finset.range n, (n+1)^2 := by
        apply Finset.prod_le_prod
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have eq : f i + f (n-1-i) = 2*(n+1) := by unfold f; omega
        nlinarith [congrArg (fun k : ℕ => k^2) eq,
          sq_nonneg ((f i : ℤ) - (f (n-1-i) : ℤ))]
      _ = ((n+1)^n)^2 := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm 2 n, pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp h

theorem odd_le_even_dfactorial (n : ℕ) : (2*n-1)‼ ≤ (2*n)‼ := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _|n
    · decide
    · rw [show 2*(n+1+1)-1 = (2*(n+1)-1)+2 by omega,
          show 2*(n+1+1) = 2*(n+1)+2 by omega,
          Nat.doubleFactorial_add_two,Nat.doubleFactorial_add_two]
      exact Nat.mul_le_mul (by omega) ih

theorem log_dfactorial_upper (x : ℕ) :
    log (x‼ : ℝ) ≤ ((x+1)/2 : ℕ) * log ((((x+1)/2 : ℕ):ℝ)+1) := by
  let n := (x+1)/2
  have h : x‼ ≤ (n+1)^n := by
    rcases (show x = 2*n ∨ x = 2*n-1 by unfold n; omega) with h|h
    · exact (congrArg Nat.doubleFactorial h).le.trans (even_dfactorial_upper n)
    · exact (congrArg Nat.doubleFactorial h).le.trans
        ((odd_le_even_dfactorial n).trans (even_dfactorial_upper n))
  have hh := log_le_log (x := (x‼ : ℝ)) (y := (((n:ℝ)+1)^n)) (by positivity)
    (by exact_mod_cast h)
  rw [log_pow] at hh
  exact hh

/-- Hotta's bound (1) for two balanced coprime consecutive or nearly
consecutive factors. Squaring the balance inequality eliminates radicals. -/
def SquareSpectral (E : ℕ → ℝ) : Prop :=
  ∀ B d : ℕ, 1 ≤ B → (d = 1 ∨ d = 2) → Nat.Coprime B (B+d) →
    (B+d)^2 ≤ 9*(B*(B+d)) →
    0.069 * log ((B*(B+d) : ℕ) : ℝ) <
      E (B*(B+d)) + (2/3:ℝ)*log d + 20

/-- Hotta's bound (2) on the side of the product F. -/
def PowerSpectral (V : ℕ → ℝ) : Prop :=
  ∀ F y k : ℕ, 1 ≤ F → 2 ≤ y → 5 ≤ k →
    (F + 1 = y^k ∨ F = y^k + 1) → 0.0946 * log F < V F + 20

/-- Required prime-weight estimates for double factorials. -/
structure WeightBounds (E V : ℕ → ℝ) : Prop where
  even : ∀ n : ℕ, 100000 ≤ n → E ((2*n)‼ / 4) ≤ 0.736 * 1.01624 * (n:ℝ)
  odd : ∀ n : ℕ, 100000000 ≤ n → E ((2*n-1)‼) ≤ 0.622 * (2*(n:ℝ)-1)
  high : ∀ x : ℕ, 100000000 ≤ (x+1)/2 →
    V x‼ ≤ 0.829 * 1.01624 * (2*(((x+1)/2 : ℕ):ℝ))

private theorem odd_factorial_parity (n : ℕ) : ((2*n+1)‼) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, Nat.doubleFactorial_add_two, Nat.mul_mod, ih]
    omega

private theorem even_factorial_parity (n : ℕ) (hn : 1 ≤ n) : ((2*n)‼) % 2 = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [show 2*(m+1) = 2*m+2 by omega, Nat.doubleFactorial_add_two, Nat.mul_mod,
      show (2*m+2)%2=0 by omega,zero_mul]
  rfl

theorem even_square_cutoff {E V : ℕ → ℝ} (hs : SquareSpectral E) (hw : WeightBounds E V)
    (n y : ℕ) (hy : 2 ≤ y) (eq : (2*n)‼ + 1 = y^2) : n < 100000 := by
  by_contra! hn
  have hn1 : 1 ≤ n := by omega
  have hnr : (100000:ℝ) ≤ n := by exact_mod_cast hn
  have hy2 : y%2 = 1 := by
    have e := congrArg (fun z : ℕ => z%2) eq
    change ((2*n)‼+1)%2 = (y^2)%2 at e
    rw [Nat.add_mod,even_factorial_parity n hn1,Nat.pow_mod] at e
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · rw [h] at e; norm_num at e
    · exact h
  let B := y/2
  have hb : 1 ≤ B := by unfold B; omega
  have he : y = 2*B+1 := by unfold B; omega
  have hf : (2*n)‼ = 4*(B*(B+1)) := by rw [he] at eq; nlinarith
  have hq := hs B 1 hb (.inl rfl) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B))
    (by nlinarith)
  have huh := hw.even n hn
  rw [hf, Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at huh
  have low := log_even_dfactorial_lower n hn1
  rw [hf,Nat.cast_mul,Nat.cast_ofNat,log_mul (x := (4:ℝ)) (by norm_num) (by positivity)] at low
  rw [Nat.cast_one,log_one] at hq
  have hlo : (n:ℝ)*11 ≤ (n:ℝ)*(log (2*(n:ℝ))-1) :=
    mul_le_mul_of_nonneg_left (by linarith [log_at_even_cutoff hn]) (by positivity)
  rw [log_four_eq] at low
  linarith only [hnr,hlo,low,hq,huh,log_two_lt_d9]

theorem odd_square_cutoff {E V : ℕ → ℝ} (hs : SquareSpectral E) (hw : WeightBounds E V)
    (n y : ℕ) (hy : 2 ≤ y) (eq : (2*n-1)‼ + 1 = y^2) : n < 100000000 := by
  by_contra! hn
  have hnr : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hy2 : y%2 = 0 := by
    have e := congrArg (fun z : ℕ => z%2) eq
    change ((2*n-1)‼+1)%2 = (y^2)%2 at e
    rw [Nat.add_mod,show 2*n-1 = 2*(n-1)+1 by omega,odd_factorial_parity,Nat.pow_mod] at e
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · exact h
    · rw [h] at e; norm_num at e
  let B := y-1
  have hb : 1 ≤ B := by unfold B; omega
  have he : y = B+1 := by unfold B; omega
  have hf : (2*n-1)‼ = B*(B+2) := by rw [he] at eq; nlinarith
  have hc : B.Coprime (B+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  have hq := hs B 2 hb (.inr rfl) hc (by nlinarith)
  rw [← hf,Nat.cast_ofNat] at hq
  have low := log_odd_dfactorial_lower n (by omega)
  have hlo : (n:ℝ)*18.1 ≤ (n:ℝ)*(log (2*(n:ℝ))-1) :=
    mul_le_mul_of_nonneg_left (by linarith [log_at_cutoff hn]) (by positivity)
  linarith only [hnr,hlo,low,hq,hw.odd n hn,log_two_lt_d9]

theorem large_square_cutoff {E V : ℕ → ℝ} (hs : SquareSpectral E) (hw : WeightBounds E V)
    (x y : ℕ) (hy : 2 ≤ y) (eq : x‼ + 1 = y^2) :
    (∃ n : ℕ, x = 2*n ∧ n < 100000) ∨ (∃ n : ℕ, x = 2*n+1 ∧ n+1 < 100000000) := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have he : x = 2*(x/2) := by omega
    exact .inl ⟨x/2,he,even_square_cutoff hs hw (x/2) y hy
      (by rw [← he]; exact eq)⟩
  · have ho : x = 2*(x/2)+1 := by omega
    exact .inr ⟨x/2,ho,odd_square_cutoff hs hw (x/2+1) y hy
      (by rw [show 2*(x/2+1)-1 = x by omega]; exact eq)⟩

theorem high_power_cutoff {E V : ℕ → ℝ} (hp : PowerSpectral V) (hw : WeightBounds E V)
    (x y k : ℕ) (hy : 2 ≤ y) (hk : 5 ≤ k) (eq : x‼ + 1 = y^k ∨ x‼ = y^k + 1) :
    (x+1)/2 < 100000000 := by
  by_contra! hn
  let n := (x+1)/2
  have hnn : 100000000 ≤ n := hn
  have hnr : (100000000:ℝ) ≤ n := by exact_mod_cast hnn
  have low : (n:ℝ)*(log (2*(n:ℝ))-1) ≤ log (x‼ : ℝ) := by
    rcases (show x = 2*n ∨ x = 2*n-1 by unfold n; omega) with h|h
    · rw [h]; exact log_even_dfactorial_lower n (by omega)
    · rw [h]; exact log_odd_dfactorial_lower n (by omega)
  have hlo : (n:ℝ)*18.1 ≤ (n:ℝ)*(log (2*(n:ℝ))-1) :=
    mul_le_mul_of_nonneg_left (by linarith [log_at_cutoff hnn]) (by positivity)
  have hq := hp x‼ y k (Nat.doubleFactorial_pos x) hy hk eq
  have hV : V x‼ ≤ 0.829 * 1.01624 * (2*(n:ℝ)) := hw.high x hn
  linarith only [hnr,hlo,low,hq,hV]

end DoubleFactorial
