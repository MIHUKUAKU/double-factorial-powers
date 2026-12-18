import ShiftNonsquare
import Mathlib.Data.Int.Sqrt

/-!
# Executable exact search for x > 0 and integral y with x‼ + A = y²

Any odd modulus with Jacobi symbol −1 suffices. We search for a small
witness first. The proven unconditional fallback is 4 |A|.
-/

namespace DoubleFactorial.Shift
open scoped Nat NumberTheorySymbols

private def scan (A : ℤ) (n : ℕ) : ℕ → ℕ
  | 0 => 4 * A.natAbs
  | k+1 => if J(A | n) = -1 then n else scan A (n+2) k

/-- Search odd moduli in ascending order. -/
def cutoff (A : ℤ) : ℕ := scan A 3 (2 * A.natAbs)

private theorem scan_bound {A y : ℤ} {x : ℕ} (hA : ¬ IsSquare A)
    (h : (x‼ : ℤ) + A = y ^ 2) (k n : ℕ) (ho : Odd n) :
    (Odd x → x < scan A n k) ∧ x < 2 * scan A n k := by
  induction k generalizing n with
  | zero =>
    rw [scan]
    obtain ⟨hx, hxu⟩ := nonsquare_bound hA h
    exact ⟨hx, by omega⟩
  | succ k ih =>
    rw [scan]
    split
    · rename_i hj
      obtain ⟨hxo, _, hxu⟩ := parity_bound h ho (ZMod.nonsquare_of_jacobiSym_eq_neg_one hj)
      exact ⟨hxo, hxu⟩
    · exact ih _ (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega))

theorem cutoff_bound {A y : ℤ} {x : ℕ} (hA : ¬ IsSquare A)
    (h : (x‼ : ℤ) + A = y ^ 2) :
    (Odd x → x < cutoff A) ∧ x < 2 * cutoff A :=
  scan_bound hA h _ _ (by decide)

private def rootsAt (A : ℤ) (x : ℕ) : List (ℕ × ℤ) :=
  let s := (x‼ : ℤ) + A
  let r := Int.sqrt s
  if s = r ^ 2 then [(x, r), (x, -r)].eraseDups else []

private theorem rootsAt_iff {A y : ℤ} {x i : ℕ} :
    (x, y) ∈ rootsAt A i ↔ x = i ∧ (x‼ : ℤ) + A = y ^ 2 := by
  unfold rootsAt
  dsimp only
  split
  · rename_i hs
    simp only [List.mem_eraseDups, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, ← and_or_left]
    constructor
    · rintro ⟨rfl, hy⟩
      exact ⟨rfl, hs.trans (sq_eq_sq_iff_eq_or_eq_neg.mpr hy).symm⟩
    · rintro ⟨rfl, hy⟩
      exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (hy.symm.trans hs)⟩
  · rename_i hs
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨rfl, hy⟩
    apply hs
    rw [sq (Int.sqrt _)]
    exact ((Int.exists_mul_self _).mp ⟨y, by rw [hy, sq]⟩).symm

/-- The complete table, including both signs of each integral root. -/
def solutions (A : ℤ) : List (ℕ × ℤ) :=
  let q := cutoff A
  ((List.range (2*q)).filter (fun i => decide (0 < i ∧ (i % 2 = 0 ∨ i < q)))).flatMap
    (rootsAt A)

theorem solutions_iff {A y : ℤ} {x : ℕ} (hA : ¬ IsSquare A) :
    (x, y) ∈ solutions A ↔ 0 < x ∧ (x‼ : ℤ) + A = y ^ 2 := by
  simp only [solutions, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    rootsAt_iff]
  constructor
  · rintro ⟨i, ⟨_, hi, _⟩, rfl, hy⟩
    exact ⟨hi, hy⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨ho, hu⟩ := cutoff_bound hA hy
    refine ⟨x, ⟨hu, hx, or_iff_not_imp_left.mpr fun he => ho ?_⟩, rfl, hy⟩
    rw [Nat.odd_iff]
    omega

#print axioms solutions_iff
#eval solutions 2
#eval solutions (-1)
#eval solutions 10
end DoubleFactorial.Shift
