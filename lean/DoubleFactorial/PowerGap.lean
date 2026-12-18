import DoubleFactorial.Core

/-!
For each exponent, a single pair of consecutive powers can exclude both
neighbours of x!!. The search is untrusted: the proof uses only the two
strict inequalities checked at its output, and an explicit exponent cutoff.
-/
set_option autoImplicit false
namespace DoubleFactorial.PowerGap

def search (F k : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a =>
    let b := a + 2^n
    search F k n (if b^k ≤ F then b else a)

def gap (F k : ℕ) : Bool :=
  let a := search F k (F.log2 / k + 1) 0
  decide (a^k + 1 < F ∧ F + 1 < (a+1)^k)

def test (x : ℕ) : Bool :=
  let F := Nat.doubleFactorial x
  let t := F.log2 + 2
  decide (F + 1 < 2^t) && (List.range t).all (fun j => gap F (j+2))

theorem sound {x y k : ℕ} (hy : 2 ≤ y) (hk : 2 ≤ k) (h : test x = true) :
    ¬ Adjacent x (y^k) := by
  let F := Nat.doubleFactorial x
  let t := F.log2 + 2
  obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp h
  have hu : F + 1 < 2^t := of_decide_eq_true ht
  change ¬ (F + 1 = y^k ∨ F = y^k + 1)
  by_cases big : t ≤ k
  · have := hu.trans_le ((Nat.pow_le_pow_right (by decide : 2 > 0) big).trans
      (Nat.pow_le_pow_left hy k))
    omega
  have g : gap F (k-2+2) = true :=
    List.all_eq_true.mp hs (k-2) (List.mem_range.mpr (by change k-2 < t; omega))
  rw [Nat.sub_add_cancel hk] at g
  let a := search F k (F.log2 / k + 1) 0
  have ha : a^k + 1 < F ∧ F + 1 < (a+1)^k := of_decide_eq_true g
  by_cases hya : y ≤ a
  · have := Nat.pow_le_pow_left hya k
    omega
  · have := Nat.pow_le_pow_left (by omega : a+1 ≤ y) k
    omega

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
theorem certificate : (List.range 58).all (fun i => test (i+7)) = true := by
  decide +kernel

theorem classification_64 {x y k : ℕ} (hx : x ≤ 64) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    Adjacent x (y^k) ↔ Listed x y k := by
  by_cases h : x ≤ 6
  · exact small h hy hk
  have ht : test (x-7+7) = true :=
    List.all_eq_true.mp certificate (x-7) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 7 ≤ x)] at ht
  exact ⟨fun hadj => (sound hy hk ht hadj).elim, of_listed⟩

/-- The exact unbounded statement still needed after the finite certificate. -/
theorem classification_iff_tail :
    Classification ↔
      ∀ x b p : ℕ, 65 ≤ x → 2 ≤ b → p.Prime → ¬ Adjacent x (b ^ p) := by
  rw [classification_iff_prime_exclusion]
  constructor
  · exact fun h x b p hx => h x b p (by omega)
  · intro tail x b p hx hb hp h
    by_cases hsmall : x ≤ 64
    · have hlist := (classification_64 hsmall hb hp.two_le).mp h
      unfold Listed at hlist
      omega
    exact tail x b p (by omega) hb hp h

end DoubleFactorial.PowerGap
