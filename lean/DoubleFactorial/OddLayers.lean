import DoubleFactorial.HottaWeights
namespace DoubleFactorial.Layers
open Hotta Real
open scoped Nat
noncomputable section

def primes (x : ℕ) := (Finset.range (x+1)).filter Nat.Prime
lemma mem {p x : ℕ} : p ∈ primes x ↔ p ≤ x ∧ p.Prime := by
  simp [primes]

def theta (x : ℕ) := ∑ p ∈ primes x, log p

structure RS : Prop where
  upper : ∀ x : ℕ, 0 < x → theta x ≤ 1.01624 * x
  lower : ∀ x : ℕ, 7481 ≤ x → 0.98 * x ≤ theta x

lemma dfmono {a b : ℕ} (ha : a%2=1) (hb : b%2=1) (h : a ≤ b) : a‼ ∣ b‼ := by
  obtain ⟨t,ht⟩ : ∃ t, b = a + 2*t := ⟨(b-a)/2, by omega⟩
  rw [ht]
  clear ht h hb
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a+2*(t+1) = a+2*t+2 by omega, Nat.doubleFactorial_add_two]
    exact dvd_mul_of_dvd_right ih _

/-- The j-th odd multiple is the exact threshold for the j-th contribution. -/
theorem oddPower {p X : ℕ} (hp : p%2=1) (hx : X%2=1) (j : ℕ)
    (h : (2*j-1)*p ≤ X) : p^j ∣ X‼ := by
  induction j generalizing X with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)-1 = 2*j+1 by omega] at h
    have ho : ((2*j+1)*p)%2=1 := by
      rw [Nat.mul_mod, hp, show (2*j+1)%2=1 by omega]
    apply dvd_trans _ (dfmono ho hx h)
    cases j with
    | zero => simp; by_cases h1 : p = 1; · simp [h1]
              exact (by
        obtain ⟨a,rfl⟩ : ∃ a, p=a+2 := ⟨p-2,by omega⟩
        rw [Nat.doubleFactorial_add_two]; exact dvd_mul_right _ _)
    | succ j =>
      let z := (2*(j+1)+1)*p
      have hz : 3 ≤ z := by unfold z; nlinarith [show 1 ≤ p by omega]
      have he : (2*(j+1)-1)*p ≤ z-2 := by
        unfold z
        rw [show 2*(j+1)-1 = 2*j+1 by omega]
        have := show 1 ≤ p by omega
        apply Nat.le_sub_of_add_le
        nlinarith
      have d := ih (X := z-2) (by change z%2=1 at ho; omega) he
      change p^(j+1+1) ∣ z‼
      have eq : z‼ = z*(z-2)‼ := by
        have e := Nat.doubleFactorial_add_two (z-2)
        rwa [Nat.sub_add_cancel (by omega : 2 ≤ z)] at e
      rw [eq, pow_succ, mul_comm (p^(j+1))]
      exact mul_dvd_mul (dvd_mul_left _ _) d

lemma pbound {p x : ℕ} (hp : p.Prime) (h : p ∣ x.factorial) : p ≤ x := by
  induction x with
  | zero => exact (hp.not_dvd_one h).elim
  | succ x ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with u|u
    · exact Nat.le_of_dvd (by omega) u
    · exact Nat.le.step (ih u)

lemma support {p x : ℕ} (hp : p ∈ (x‼).primeFactors) : p ∈ primes x := by
  have h := Nat.prime_of_mem_primeFactors hp
  refine mem.mpr ⟨pbound h (dvd_trans (Nat.dvd_of_mem_primeFactors hp) ?_), h⟩
  cases x with
  | zero => simp
  | succ x => rw [Nat.factorial_eq_mul_doubleFactorial]; exact dvd_mul_right _ _

lemma eStep {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ 9) : E (j+1) ≤ E j := by
  interval_cases j <;> norm_num [E]

lemma ePos (m : ℕ) : 0 ≤ E m ∧ E m ≤ 0.736 ∧ V m ≤ 0.829 ∧ E (min 10 m) = E m := by
  by_cases h : m ≤ 10
  · rw [min_eq_right h]
    interval_cases m <;> norm_num [E,V]
  rw [min_eq_left (by omega : 10 ≤ m)]
  simp only [E,V, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega,
    show m ≠ 3 by omega, show m ≠ 4 by omega, show m ≠ 5 by omega, show m ≠ 6 by omega,
    show m ≠ 7 by omega, show m ≠ 8 by omega, show m ≠ 9 by omega]
  norm_num

def depth (X p : ℕ) := if p = 2 then 10 else (X‼).factorization p
def layer (X j : ℕ) := ∑ p ∈ primes X, E (min j (depth X p)) * log p

lemma deep {X p j : ℕ} (hx : X%2=1) (hp : p.Prime) (hj : j ≤ 10)
    (hd : (2*j-1)*p ≤ X) : j ≤ depth X p := by
  unfold depth
  split
  · exact hj
  · rename_i hn
    exact (hp.pow_dvd_iff_le_factorization (Nat.doubleFactorial_pos X).ne').mp
      (oddPower (hp.eq_two_or_odd.resolve_left hn) hx j hd)

lemma logpos {p X : ℕ} (hp : p ∈ primes X) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast (mem.mp hp).2.pos)

lemma last {X : ℕ} (hx : X%2=1) : W E X‼ ≤ layer X 10 := by
  have parity (n : ℕ) : ((2*n+1)‼)%2=1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2*(n+1)+1=2*n+1+2 by omega, Nat.doubleFactorial_add_two, Nat.mul_mod, ih]
      omega
  have hodd : X‼%2=1 := by simpa only [show 2*(X/2)+1=X by omega] using parity (X/2)
  unfold W layer
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (show (X‼).primeFactors ⊆ primes X from fun _ hp => support hp)
    (fun p hp _ => mul_nonneg (ePos _).1 (logpos hp))) ?_
  apply Finset.sum_le_sum
  intro p hp
  rw [(ePos _).2.2.2]
  by_cases h : p = 2
  · subst p
    have hn : ¬ 2 ∣ X‼ := by intro h; have := Nat.mod_eq_zero_of_dvd h; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hn, show E 0 = 0 by rfl, zero_mul]
    exact mul_nonneg (ePos _).1 (logpos hp)
  · simp [depth,h]

lemma first {X : ℕ} (hx : X%2=1) : layer X 1 = E 1 * theta X := by
  unfold layer theta
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hh := mem.mp hp
  rw [min_eq_left (deep hx hh.2 (by decide : 1 ≤ 10) (by simpa using hh.1))]

lemma step {X j : ℕ} (hx : X%2=1) (hj : 1 ≤ j) (hu : j ≤ 9) :
    layer X (j+1) ≤ layer X j - (E j - E (j+1)) * theta (X/(2*j+1)) := by
  have cut : primes (X/(2*j+1)) = (primes X).filter (fun p => p ≤ X/(2*j+1)) := by
    ext p
    rw [Finset.mem_filter, mem, mem]
    have := Nat.div_le_self X (2*j+1)
    constructor
    · rintro ⟨a,b⟩; exact ⟨⟨by omega,b⟩,a⟩
    · rintro ⟨⟨_,b⟩,a⟩; exact ⟨a,b⟩
  unfold layer theta
  rw [cut, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  split
  · rename_i he
    have ht := deep hx (mem.mp hp).2 (show j+1 ≤ 10 by omega) (by
      rw [show 2*(j+1)-1=2*j+1 by omega, mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp he)
    rw [min_eq_left ht, min_eq_left (show j ≤ depth X p by omega)]
    exact le_of_eq (by ring)
  · rw [mul_zero,sub_zero]
    by_cases ht : depth X p ≤ j
    · rw [min_eq_right ht, min_eq_right (by omega : depth X p ≤ j+1)]
    rw [min_eq_left (by omega : j+1 ≤ depth X p), min_eq_left (by omega : j ≤ depth X p)]
    exact mul_le_mul_of_nonneg_right (eStep hj hu) (logpos hp)

lemma saving (rs : RS) {X : ℕ} (hx : X%2=1) (hb : 100000000 ≤ X)
    (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 9) :
    layer X (j+1) ≤ layer X j - (E j - E (j+1)) *
      (0.98 * ((X:ℝ) / ((2*j+1 : ℕ):ℝ) - 1)) := by
  let d := 2*j+1
  have hd : 0 < d := by unfold d; omega
  have hq : 7481 ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by unfold d; omega)
  have hr : (X:ℝ) / d - 1 ≤ ((X/d : ℕ):ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    exact_mod_cast (show X ≤ (X/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ X hd).le)
  exact (step hx hj hu).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 0.98)).trans
      (rs.lower _ hq)) (sub_nonneg.mpr (eStep hj hu))) _)

set_option maxHeartbeats 1000000 in
theorem oddWeight (rs : RS) {X : ℕ} (hx : X%2=1) (hb : 100000000 ≤ X) :
    W E X‼ ≤ 0.622 * X := by
  apply (last hx).trans
  have h1 := (first hx).le.trans (mul_le_mul_of_nonneg_left (rs.upper X (by omega)) (ePos 1).1)
  have hr : (100000000 : ℝ) ≤ X := by exact_mod_cast hb
  have s1 := saving rs hx hb 1 (by decide) (by decide)
  have s2 := saving rs hx hb 2 (by decide) (by decide)
  have s3 := saving rs hx hb 3 (by decide) (by decide)
  have s4 := saving rs hx hb 4 (by decide) (by decide)
  have s5 := saving rs hx hb 5 (by decide) (by decide)
  have s6 := saving rs hx hb 6 (by decide) (by decide)
  have s7 := saving rs hx hb 7 (by decide) (by decide)
  have s8 := saving rs hx hb 8 (by decide) (by decide)
  have s9 := saving rs hx hb 9 (by decide) (by decide)
  norm_num [E] at h1 s1 s2 s3 s4 s5 s6 s7 s8 s9
  linarith only [hr,h1,s1, s2, s3, s4, s5, s6, s7, s8, s9]

lemma crude {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ m, f m ≤ a)
    {N X : ℕ} (hs : N.primeFactors ⊆ primes X) :
    W f N ≤ a * theta X := by
  unfold W theta
  rw [Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum (fun p hp =>
    mul_le_mul_of_nonneg_right (hf _) (logpos (hs hp))))
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => mul_nonneg ha (logpos hp)))

theorem weights (rs : RS) : WeightBounds (W E) (W V) := by
  constructor
  · intro n hn
    have hd : 4 ∣ (2*n)‼ := by
      rw [Nat.doubleFactorial_two_mul]
      exact dvd_mul_of_dvd_left (show 2^2 ∣ 2^n from pow_dvd_pow 2 (by omega)) _
    have hs : ((2*n)‼ / 4).primeFactors ⊆ primes n := by
      intro p h
      have hp := Nat.prime_of_mem_primeFactors h
      have he := dvd_trans (Nat.dvd_of_mem_primeFactors h) (Nat.div_dvd_of_dvd hd)
      rw [Nat.doubleFactorial_two_mul] at he
      refine mem.mpr ⟨?_, hp⟩
      rcases hp.dvd_mul.mp he with t|t
      · exact (Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow t)).trans (by omega)
      · exact pbound hp t
    rw [mul_assoc]
    exact (crude (by norm_num : (0:ℝ) ≤ 0.736) (fun m => (ePos m).2.1) hs).trans
      (mul_le_mul_of_nonneg_left (rs.upper n (by omega)) (by norm_num))
  · intro n hn
    have h := oddWeight rs (X := 2*n-1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n), Nat.cast_mul, Nat.cast_two, Nat.cast_one] at h
    exact h
  · intro x hx
    have hs : (x‼).primeFactors ⊆ primes (2*((x+1)/2)) := by
      intro p h
      obtain ⟨a,b⟩ := mem.mp (support h)
      exact mem.mpr ⟨by omega,b⟩
    have ht := (crude (by norm_num : (0:ℝ) ≤ 0.829) (fun m => (ePos m).2.2.1) hs).trans
      (mul_le_mul_of_nonneg_left (rs.upper _ (by omega)) (by norm_num))
    rw [Nat.cast_mul, Nat.cast_two, ← mul_assoc] at ht
    exact ht
#print axioms weights
end
end DoubleFactorial.Layers
