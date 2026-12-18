import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.FieldTheory.Finite.Basic

/-!
# Double factorials and squares modulo a positive integer

The negative shift is ruled out for every input. The positive shift has a
general soundness theorem for modular filters and a small kernel-checked run.
-/

set_option autoImplicit false
namespace DoubleFactorial

/-- Remainder of the product after each factor, in steps of two. -/
def dfMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | 1 => 1 % m
  | x + 2 => ((x + 2) * dfMod m x) % m

theorem dfMod_eq (m : ℕ) : ∀ x, dfMod m x = Nat.doubleFactorial x % m
  | 0 => rfl
  | 1 => rfl
  | x + 2 => by
    rw [dfMod, Nat.doubleFactorial_add_two, dfMod_eq m x, Nat.mul_mod_mod]

/-- The recurrence covers both parities. The first two products are 5!! and 6!!. -/
theorem three_dvd_df (x : ℕ) (hx : 5 ≤ x) : 3 ∣ Nat.doubleFactorial x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x ≤ 6
    · rcases (show x = 5 ∨ x = 6 by omega) with rfl | rfl <;> decide
    · obtain ⟨z,rfl⟩ : ∃ z, x = z + 2 := ⟨x - 2, by omega⟩
      rw [Nat.doubleFactorial_add_two]
      exact dvd_mul_of_dvd_right (ih z (by omega) (by omega)) (z + 2)

/-- For all x, the integer x!! − 1 is never the square of y ≥ 2. -/
theorem minus_square (x y : ℕ) (hy : 2 ≤ y) :
    Nat.doubleFactorial x ≠ y ^ 2 + 1 := by
  intro h
  by_cases hx : 5 ≤ x
  · have eq := Nat.mod_eq_zero_of_dvd (three_dvd_df x hx)
    rw [h, Nat.add_mod, Nat.pow_mod] at eq
    rcases (show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega) with e | e | e <;>
      rw [e] at eq <;> revert eq <;> decide
  · have hi : Nat.doubleFactorial x ≤ 8 := by
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    by_cases hy' : 3 ≤ y
    · have hh : 3 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy' 2
      omega
    · have : y = 2 := by omega
      subst y
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

/-- Exhaustive residue test including zero, for any positive modulus. -/
def passesSquare (m x : ℕ) : Bool :=
  (List.range m).any fun r => (dfMod m x + 1) % m == r ^ 2 % m

theorem passesSquare_of_solution {x y m : ℕ} (hm : 0 < m)
    (h : Nat.doubleFactorial x + 1 = y ^ 2) : passesSquare m x = true := by
  refine List.any_eq_true.mpr ⟨y % m, List.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  apply beq_iff_eq.mpr
  rw [dfMod_eq, Nat.mod_add_mod, h, ← Nat.pow_mod]

/-- One failed modulus rules out a solution independently of the other moduli. -/
theorem exclude_of_nonresidue {m x : ℕ} (hm : 0 < m) (bad : passesSquare m x = false)
    (y : ℕ) : Nat.doubleFactorial x + 1 ≠ y ^ 2 := by
  intro h
  exact Bool.false_ne_true (bad.symm.trans (passesSquare_of_solution hm h))

/-- List all indices below a strict bound that pass every modulus. -/
def survivors (bound : ℕ) (ms : List ℕ) : List ℕ :=
  (List.range bound).filter fun x => ms.all fun m => passesSquare m x

theorem mem_survivors {bound x y : ℕ} {ms : List ℕ}
    (hm : ∀ m ∈ ms, 0 < m) (hx : x < bound)
    (h : Nat.doubleFactorial x + 1 = y ^ 2) : x ∈ survivors bound ms :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hx, List.all_eq_true.mpr
    (fun m he => passesSquare_of_solution (hm m he) h)⟩


set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
/-- A bounded positive-shift certificate. Primality of the moduli is unnecessary. -/
theorem certificate_256 :
    survivors 257 [311, 317, 373, 263, 8] = [3, 4, 5, 6] := by
  decide +kernel

/-- Classify square neighbours in the kernel up to and including 256. -/
theorem plus_square_le_256 (x y : ℕ) (hx : x ≤ 256) :
    Nat.doubleFactorial x + 1 = y ^ 2 ↔
      (x = 3 ∧ y = 2) ∨ (x = 4 ∧ y = 3) ∨ (x = 5 ∧ y = 4) ∨ (x = 6 ∧ y = 7) := by
  constructor
  · intro h
    have hm : ∀ m ∈ [311, 317, 373, 263, 8], 0 < m := by simp
    have hs := mem_survivors hm (show x < 257 by omega) h
    rw [certificate_256] at hs
    have cases : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by simpa using hs
    rcases cases with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h.symm⟩
    · exact .inr (.inl ⟨rfl, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h.symm⟩)
    · exact .inr (.inr (.inl ⟨rfl, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h.symm⟩))
    · exact .inr (.inr (.inr ⟨rfl, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h.symm⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide


/-- Euler test used by the C++ program. Zero is deliberately retained. -/
def passesEuler (p x : ℕ) : Bool :=
  let z := (dfMod p x + 1) % p
  z == 0 || Nat.powMod z ((p-1)/2) p == 1

/-- Soundness for every odd prime, independent of the size of x or p. -/
theorem passesEuler_of_solution {x y p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (h : Nat.doubleFactorial x + 1 = y ^ 2) : passesEuler p x = true := by
  simp only [passesEuler, dfMod_eq, Nat.mod_add_mod, h, Bool.or_eq_true, beq_iff_eq]
  by_cases hd : p ∣ y
  · exact .inl (Nat.mod_eq_zero_of_dvd (dvd_pow hd (by decide : (2:ℕ) ≠ 0)))
  right
  have hc : y.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
  have ht : 2 * ((p-1)/2) = p-1 := by
    have hodd := hp.eq_two_or_odd.resolve_left ho
    omega
  have fermat : y^(p-1) % p = 1 % p := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  rw [Nat.powMod_def, ← Nat.pow_mod, ← pow_mul, ht, fermat, Nat.mod_eq_of_lt hp.one_lt]

/-- Every positive-shift solution survives all stated prime moduli. -/
theorem passesEuler_all {x y : ℕ} {ms : List ℕ}
    (hm : ∀ m ∈ ms, Nat.Prime m ∧ m ≠ 2)
    (h : Nat.doubleFactorial x + 1 = y ^ 2) :
    (ms.all fun m => passesEuler m x) = true := by
  apply List.all_eq_true.mpr
  intro m he
  exact passesEuler_of_solution (hm m he).1 (hm m he).2 h

end DoubleFactorial
