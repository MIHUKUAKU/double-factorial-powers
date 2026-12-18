import DoubleFactorial.FiniteRange
import DoubleFactorial.SquareWindow
import DoubleFactorial.Midrange

namespace DoubleFactorial

theorem square_199998 {x y : ℕ} (hx : x ≤ 199998) (hy : 2 ≤ y) :
    Adjacent x (y^2) ↔ Listed x y 2 := by
  by_cases h : x ≤ 19998
  · exact classification_19998 h hy (by decide)
  refine ⟨fun ha => ?_, of_listed⟩
  exact (SquareWindow.plus (by omega : 19999 ≤ x) (by omega)
    (ha.resolve_right (minus_square x y hy))).elim

def OddWindow : Prop := ∀ n y : ℕ, 100000 ≤ n → n < 100000000 → 2 ≤ y →
  Nat.doubleFactorial (2*n-1) + 1 ≠ y^2

def HighWindow : Prop := ∀ x y p : ℕ, 10000 ≤ (x+1)/2 → (x+1)/2 < 100000000 →
  2 ≤ y → p.Prime → 5 ≤ p → ¬ Adjacent x (y^p)

theorem reduction {E V : ℕ → ℝ} (hs : SquareSpectral E) (hp : PowerSpectral V)
    (hw : WeightBounds E V) (ht : CubeTheta)
    (h0 : 3.09 ≤ ∑ p ∈ cubeSet 10000, (1 / (p : ℝ) - 1 / (10000 : ℝ)) * Real.log p)
    (ho : OddWindow) (hh : HighWindow) : Classification := by
  apply classification_iff_tail.mpr
  intro x y p hn hy hprime ha
  by_cases h2 : p = 2
  · subst p
    have he := ha.resolve_right (minus_square x y hy)
    have big : 199998 < x := by
      by_contra! h
      have hu := (square_199998 h hy).mp ha
      unfold Listed at hu
      omega
    rcases large_square_cutoff hs hw x y hy he with ⟨n,h,b⟩|⟨n,h,b⟩
    · omega
    · apply ho (n+1) y (by omega) b hy
      rwa [show 2*(n+1)-1 = x by omega]
  by_cases h3 : p = 3
  · subst p
    exact (cube_cutoff ht h0 hy ha).not_ge hn
  have h5 : 5 ≤ p := by
    have := hprime.two_le
    have ne : p ≠ 4 := by intro h; subst p; exact (by decide : ¬ Nat.Prime 4) hprime
    omega
  exact hh x y p hn (high_power_cutoff hp hw x y p hy h5 ha) hy hprime h5 ha
#print axioms reduction
end DoubleFactorial
