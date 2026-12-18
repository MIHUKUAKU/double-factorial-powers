import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Explicit bounds for nonsquare shifts of double factorials

The nonresidue obstruction is the one used by M. Ulas, Bull. Aust. Math. Soc.
86 (2012), Theorem 3.1. We retain the parity of the index, and construct a
witness below 4 |A| by quadratic reciprocity, without a prime-distribution input.
-/

namespace DoubleFactorial.Shift
open scoped Nat NumberTheorySymbols

/-- Every positive term of the right parity appears in the product. -/
theorem term_dvd {d x : ℕ} (hd : 0 < d) (hle : d ≤ x) (hpar : d % 2 = x % 2) :
    d ∣ x‼ := by
  induction x using Nat.twoStepInduction with
  | zero => omega
  | one => have : d = 1 := by omega
           rw [this]; exact one_dvd _
  | more x ih _ =>
    rw [Nat.doubleFactorial_add_two]
    by_cases h : d = x + 2
    · subst d
      exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

/-- A nonsquare residue cannot come from a divisor of the double factorial. -/
theorem nondivisor {A y : ℤ} {x p : ℕ} (h : (x‼ : ℤ) + A = y ^ 2)
    (hn : ¬ IsSquare (A : ZMod p)) : ¬ p ∣ x‼ := by
  intro hd
  have he := congrArg (Int.cast : ℤ → ZMod p) h
  rw [Int.cast_add, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 hd, zero_add,
    Int.cast_pow, sq] at he
  exact hn ⟨(y : ZMod p), he⟩

/-- Parity-sensitive bound from any odd modulus with a nonsquare residue. -/
theorem parity_bound {A y : ℤ} {x p : ℕ} (h : (x‼ : ℤ) + A = y ^ 2)
    (hp : Odd p) (hn : ¬ IsSquare (A : ZMod p)) :
    (Odd x → x < p) ∧ (Even x → x < 2 * p) ∧ x < 2 * p := by
  have hp' := Nat.odd_iff.mp hp
  have hnp := nondivisor h hn
  have ho : Odd x → x < p := by
    intro hx
    have hx' := Nat.odd_iff.mp hx
    exact lt_of_not_ge fun hle => hnp (term_dvd (by omega) hle (by omega))
  have he : Even x → x < 2 * p := by
    intro hx
    have hx' := Nat.even_iff.mp hx
    exact lt_of_not_ge fun hle =>
      hnp (dvd_trans (dvd_mul_left p 2) (term_dvd (by omega) hle (by omega)))
  refine ⟨ho, he, ?_⟩
  rcases Nat.even_or_odd x with hx | hx
  · exact he hx
  · have := ho hx
    omega

/-- CRT singles out one prime with odd exponent. For p = 2, the explicit
choice 4m + 1 is 5 modulo 8 because m is odd. -/
private theorem isolate_prime {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    ∃ n : ℕ, n % 4 = 1 ∧ n ≡ 1 [MOD 4 * m] ∧ J(p | n) = -1 := by
  by_cases he : p = 2
  · subst p
    have hmod : m % 2 = 1 := by omega
    refine ⟨4 * m + 1, by omega, ?_, ?_⟩
    · exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 * m + 1)).2
        (by simp))
    · have hn : Odd (4 * m + 1) := Nat.odd_iff.mpr (by omega)
      rw [Nat.cast_two, jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (4 * m + 1) % 2 = 1 by omega, show (4 * m + 1) % 8 = 5 by omega]
  have hpo := hp.odd_of_ne_two he
  have hco : p.Coprime (4 * m) := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [hp.dvd_mul]
    rintro (h | h)
    · have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)
      have := Nat.le_of_dvd (by decide : 0 < 2) this
      have := hp.two_le
      omega
    · exact hm h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare
    (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, hn, hn'⟩ := Nat.chineseRemainder hco r.val 1
  have hn4 : n % 4 = 1 := hn'.of_dvd (dvd_mul_right 4 m)
  refine ⟨n, hn4, hn', ?_⟩
  have hncast : (n : ℤ) % (p : ℤ) = (r.val : ℤ) % p := by
    rw [← Int.natCast_emod, ← Int.natCast_emod, show n % p = r.val % p from hn]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hpo hn4,
      jacobiSym.mod_left' hncast, ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- An odd Jacobi test of sign −1 for each nonsquare natural number. The
denominator is 1 modulo 4, so either choice of sign of the numerator works. -/
private theorem positive_test {a : ℕ} (ha : ¬ IsSquare a) :
    ∃ n : ℕ, n % 4 = 1 ∧ J(a | n) = -1 := by
  have ha0 : a ≠ 0 := fun e => ha ⟨0, by simp [e]⟩
  rw [Nat.isSquare_iff_even_factorization] at ha
  obtain ⟨p, hp'⟩ := not_forall.mp ha
  have hp : p.Prime := by
    by_contra hp
    exact hp' fun H => False.elim (hp H)
  have he : Odd (a.factorization p) := by
    have hn : ¬ Even (a.factorization p) := fun H => hp' fun _ => H
    rw [Nat.even_iff] at hn
    rw [Nat.odd_iff]
    omega
  let m := ordCompl[p] a
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp ha0
  obtain ⟨n, hn, hnm, hnp⟩ := isolate_prime hp hm
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hj : J(m | n) = 1 := by
    have hmn : 1 < 4 * m := by
      have : 0 < m := Nat.ordCompl_pos p ha0
      omega
    rw [jacobiSym.mod_right' m ho, show n % (4 * m) = 1 % (4 * m) from hnm,
        Nat.mod_eq_of_lt hmn, jacobiSym.one_right]
  refine ⟨n, hn, ?_⟩
  have hx : a = p ^ a.factorization p * m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  nth_rw 1 [hx]
  rw [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left,
    hnp, he.neg_one_pow, hj, mul_one]

/-- Every nonsquare integer has an odd Jacobi test of sign −1. For a negative
square −t² we take 4t−1, which is coprime to t and is 3 modulo 4. -/
theorem jacobi_test {A : ℤ} (hA : ¬ IsSquare A) :
    ∃ n : ℕ, Odd n ∧ J(A | n) = -1 := by
  by_cases hs : IsSquare A.natAbs
  · obtain ⟨t, ht⟩ := hs
    have hA' : A = -((t : ℤ)^2) := by
      rcases Int.natAbs_eq A with h | h
      · exact False.elim (hA ⟨(t : ℤ), by rw [h, ht, Nat.cast_mul]⟩)
      · rw [h, ht, Nat.cast_mul, sq]
    have ht0 : 0 < t := by
      by_contra! hc
      have : t = 0 := by omega
      exact hA ⟨0, by simp [hA', this]⟩
    have ho : Odd (4 * t - 1) := Nat.odd_iff.mpr (by omega)
    have hcop : t.Coprime (4 * t - 1) := by
      apply Nat.Coprime.of_dvd_left (dvd_mul_left t 4)
      rw [Nat.coprime_self_sub_right (by omega)]
      exact Nat.coprime_one_right _
    have hgcd : (t : ℤ).gcd (4 * t - 1 : ℕ) = 1 := by
      simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hcop.gcd_eq_one
    refine ⟨4 * t - 1, ho, ?_⟩
    rw [hA', jacobiSym.neg _ ho, ZMod.χ₄_nat_three_mod_four (by omega),
        jacobiSym.sq_one' hgcd, mul_one]
  obtain ⟨n, hn, hj⟩ := positive_test hs
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  refine ⟨n, ho, ?_⟩
  rcases Int.natAbs_eq A with h | h
  · rw [h]
    exact hj
  · rw [h, jacobiSym.neg _ ho, ZMod.χ₄_nat_one_mod_four hn, one_mul]
    exact hj

/-- Reducing the test modulo 4|A| and taking a suitable prime factor
produces an explicit witness bound. -/
theorem bounded_nonresidue {A : ℤ} (hA : ¬ IsSquare A) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < 4 * A.natAbs ∧ ¬ IsSquare (A : ZMod p) := by
  obtain ⟨n, ho, hj⟩ := jacobi_test hA
  have ha0 : A ≠ 0 := fun e => hA ⟨0, by simp [e]⟩
  have hpos : 0 < 4 * A.natAbs := by omega
  rw [jacobiSym.mod_right A ho] at hj
  have hm : Odd (n % (4 * A.natAbs)) := ho.mod_even (Even.mul_right (by decide) _)
  obtain ⟨p, hp, hd, hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hmp : 0 < n % (4 * A.natAbs) := by
    have := Nat.odd_iff.mp hm
    omega
  exact ⟨p, hp, hm.of_dvd_nat hd, lt_of_le_of_lt (Nat.le_of_dvd hmp hd) (Nat.mod_lt _ hpos),
    ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg⟩

/-- Effective finiteness for x‼ + A = y². No analytic hypotheses. -/
theorem nonsquare_bound {A y : ℤ} {x : ℕ} (hA : ¬ IsSquare A)
    (h : (x‼ : ℤ) + A = y ^ 2) :
    (Odd x → x < 4 * A.natAbs) ∧ x < 8 * A.natAbs := by
  obtain ⟨p, _, hpo, hp, hr⟩ := bounded_nonresidue hA
  obtain ⟨ho, _, hu⟩ := parity_bound h hpo hr
  exact ⟨fun hx => lt_trans (ho hx) hp, by omega⟩

#print axioms parity_bound
#print axioms bounded_nonresidue
#print axioms nonsquare_bound
end DoubleFactorial.Shift
