module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Prime powers forced into the linear factor

Equation (5) of the double factorial note applies to any positive integer F.
The proof works one prime power at a time, then recombines them by coprimality.
-/

public section

namespace DoubleFactorial

set_option autoImplicit false

/-- The power map on units is injective when the exponent is coprime to
the group order. Here the modulus is a prime power, including exponent zero. -/
theorem root_one_prime_power {p k e : ℕ} (hp : p.Prime) (hk : k.Prime)
    (hgood : ¬ k ∣ p * (p - 1)) {z : ZMod (p ^ e)} (hz : z ^ k = 1) : z = 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : (Nat.card (ZMod (p ^ e))ˣ).Coprime k := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    obtain ⟨h1, h2⟩ := Nat.coprime_mul_iff_right.mp (hk.coprime_iff_not_dvd.mpr hgood)
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp]
      exact (Nat.coprime_mul_iff_right.mpr ⟨h1.pow_right e, h2⟩).symm
  have hu : IsUnit z := (isUnit_pow_iff hk.ne_zero).mp (hz.symm ▸ isUnit_one)
  have hu1 : hu.unit ^ k = (1 : (ZMod (p ^ e))ˣ) ^ k := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu.unit_spec, one_pow] using hz
  have h := hc.pow_left_bijective.1 hu1
  simpa only [hu.unit_spec, Units.val_one] using congrArg Units.val h

/-- For the plus shift, the selected prime power divides y - 1. -/
theorem prime_power_dvd_y_sub_one {p k e F y : ℕ} (hp : p.Prime) (hk : k.Prime)
    (hgood : ¬ k ∣ p * (p - 1)) (hd : p ^ e ∣ F) (heq : y ^ k = F + 1) :
    p ^ e ∣ y - 1 := by
  have h : (y : ZMod (p ^ e)) ^ k = 1 := by
    rw [← Nat.cast_pow, heq, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd,
      zero_add, Nat.cast_one]
  have h1 := root_one_prime_power hp hk hgood h
  exact ((ZMod.natCast_eq_natCast_iff 1 y (p ^ e)).mp
    (Nat.cast_one.trans h1.symm)).dvd'

/-- For the minus shift, negating y reduces to the same unit equation. -/
theorem prime_power_dvd_y_add_one {p k e F y : ℕ} (hp : p.Prime) (hk : k.Prime)
    (hodd : Odd k) (hgood : ¬ k ∣ p * (p - 1)) (hd : p ^ e ∣ F)
    (heq : y ^ k + 1 = F) : p ^ e ∣ y + 1 := by
  have h : (y : ZMod (p ^ e)) ^ k + 1 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff F (p ^ e)).mpr hd
    rwa [← heq, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
  have hz : (-(y : ZMod (p ^ e))) ^ k = 1 := by
    rw [hodd.neg_pow, eq_neg_iff_add_eq_zero.mpr h, neg_neg]
  have h1 := root_one_prime_power hp hk hgood hz
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ← h1, add_neg_cancel]

/-- Distinct prime bases give pairwise coprime prime powers, with no
positivity requirement on the exponents. -/
theorem prime_power_prod_dvd {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ^ e p ∣ z) :
    (∏ p ∈ s, p ^ e p) ∣ z := by
  refine Finset.prod_dvd_of_isRelPrime ?_ hd
  intro p hps q hqs hpq
  exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _ (hp p hps) (hp q hqs) hpq)

/-- The complete selected p-parts of F together divide y - 1. -/
theorem selected_prod_dvd_y_sub_one {s : Finset ℕ} {k F y : ℕ} (hk : k.Prime)
    (hp : ∀ p ∈ s, p.Prime) (hgood : ∀ p ∈ s, ¬ k ∣ p * (p - 1))
    (heq : y ^ k = F + 1) : (∏ p ∈ s, p ^ F.factorization p) ∣ y - 1 := by
  apply prime_power_prod_dvd hp
  intro p hps
  exact prime_power_dvd_y_sub_one (hp p hps) hk (hgood p hps) (Nat.ordProj_dvd F p) heq

/-- The complete selected p-parts of F together divide y + 1. -/
theorem selected_prod_dvd_y_add_one {s : Finset ℕ} {k F y : ℕ} (hk : k.Prime)
    (hodd : Odd k) (hp : ∀ p ∈ s, p.Prime) (hgood : ∀ p ∈ s, ¬ k ∣ p * (p - 1))
    (heq : y ^ k + 1 = F) : (∏ p ∈ s, p ^ F.factorization p) ∣ y + 1 := by
  apply prime_power_prod_dvd hp
  intro p hps
  exact prime_power_dvd_y_add_one (hp p hps) hk hodd (hgood p hps) (Nat.ordProj_dvd F p) heq

end DoubleFactorial
