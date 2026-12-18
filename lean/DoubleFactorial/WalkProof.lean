import OddWalk
import DoubleFactorial.Modulo
namespace DoubleFactorial.OddWalk
open scoped Nat

def F (i : ℕ) := (2*i-1)‼
lemma next (i : ℕ) : F (i+1) = F i * (2*i+1) := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold F
    rw [show 2*(i+1+1)-1 = 2*(i+1)-1+2 by omega, Nat.doubleFactorial_add_two,
      show 2*(i+1)-1+2=2*(i+1)+1 by omega, mul_comm]

lemma adv (q t i : ℕ) : advance q t i (F i % q) = F (i+t) % q := by
  induction t generalizing i with
  | zero => simp [advance]
  | succ t ih =>
    rw [advance, Nat.mod_mul_mod, ← next, ih, show i+1+t=i+(t+1) by omega]

lemma seed_keep {n y : ℕ} (hn : 100000 ≤ n) (_he : F n + 1 = y^2)
    (hit : squares[(F n % 65536+1)%65536]? = some true)
    (t i : ℕ) (acc : List ℕ) (h : n ∈ acc ∨ (i < n ∧ n ≤ i+t)) :
    n ∈ seed squares t i (F i % 65536) acc := by
  induction t generalizing i acc with
  | zero => simp [seed]; exact h.resolve_right (by omega)
  | succ t ih =>
    rw [seed, Nat.mod_mul_mod, ← next]
    apply ih
    by_cases hi : i+1=n
    · left
      rw [hi, ite_eq_left ⟨hn,hit⟩]
      simp
    rcases h with ha|ha
    · left; split <;> simp [ha]
    · right; omega

lemma sweep_keep {n y q : ℕ} (hp : q.Prime) (ho : q ≠ 2) (he : F n + 1 = y^2)
    (s : List ℕ) (i : ℕ) (acc : List ℕ) (h : n ∈ acc ∨ n ∈ s) :
    n ∈ sweep q s i (F i % q) acc := by
  induction s generalizing i acc with
  | nil => simpa [sweep] using h
  | cons j js ih =>
    have r : (if i ≤ j then advance q (j-i) i (F i%q) else advance q j 0 1) = F j % q := by
      split
      · rw [adv, Nat.add_sub_of_le (by omega : i ≤ j)]
      · have h0 : 1 = F 0 % q := (Nat.mod_eq_of_lt hp.one_lt).symm
        rw [h0,adv,zero_add]
    simp only [sweep,r]
    apply ih
    rcases h with ha|ha
    · left; split <;> simp [ha]
    rcases List.mem_cons.mp ha with hj|hj
    · subst j
      have hit := passesEuler_of_solution (x := 2*n-1) hp ho he
      unfold passesEuler at hit
      rw [dfMod_eq] at hit
      unfold F
      left
      rw [ite_eq_left hit]
      simp
    · exact Or.inr hj

theorem allPrime : ∀ q ∈ moduli, Nat.Prime q ∧ q ≠ 2 := by native_decide

lemma preserve {n y : ℕ} (he : F n + 1 = y^2) (l s : List ℕ)
    (hl : ∀ q ∈ l, Nat.Prime q ∧ q ≠ 2) (hs : n ∈ s) :
    n ∈ l.foldl (fun a q => sweep q a 0 1 []) s := by
  induction l generalizing s with
  | nil => exact hs
  | cons q l ih =>
    obtain ⟨hp,ho⟩ := hl q (by simp)
    apply ih _ (fun p h => hl p (List.mem_cons_of_mem _ h))
    have h := sweep_keep hp ho he s 0 [] (.inr hs)
    rwa [show F 0 % q = 1 from Nat.mod_eq_of_lt hp.one_lt] at h

end DoubleFactorial.OddWalk
