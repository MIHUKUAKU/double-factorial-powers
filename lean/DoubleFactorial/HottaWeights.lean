import DoubleFactorial.HottaBridge
import Mathlib.Tactic.IntervalCases
namespace DoubleFactorial.Hotta
noncomputable section
/-- Rational minorants from the q = 13/4 row of Hotta, Lemma 4.1.
The final branch extends the entry at 10 with the lower slope in (8). -/
def G₀ (m : ℕ) : ℝ :=
  if m = 0 then 0 else
  if m = 1 then -500000 / 1000000 else
  if m = 2 then 0 / 1000000 else
  if m = 3 then 449881 / 1000000 else
  if m = 4 then 899740 / 1000000 else
  if m = 5 then 1319801 / 1000000 else
  if m = 6 then 1705702 / 1000000 else
  if m = 7 then 2073880 / 1000000 else
  if m = 8 then 2431557 / 1000000 else
  if m = 9 then 2782459 / 1000000 else
  (3128720 + 328488 * ((m:ℝ) - 10)) / 1000000
def G₁ (m : ℕ) : ℝ :=
  if m = 0 then 0 else
  if m = 1 then -500000 / 1000000 else
  if m = 2 then 0 / 1000000 else
  if m = 3 then 165816 / 1000000 else
  if m = 4 then 331633 / 1000000 else
  if m = 5 then 497450 / 1000000 else
  if m = 6 then 663267 / 1000000 else
  if m = 7 then 829084 / 1000000 else
  if m = 8 then 993666 / 1000000 else
  if m = 9 then 1153554 / 1000000 else
  (1309916 + 142857 * ((m:ℝ) - 10)) / 1000000
def E (m : ℕ) : ℝ :=
  if m = 0 then 0 else
  if m = 1 then 736 / 1000 else
  if m = 2 then 472 / 1000 else
  if m = 3 then 400 / 1000 else
  if m = 4 then 328 / 1000 else
  if m = 5 then 270 / 1000 else
  if m = 6 then 230 / 1000 else
  if m = 7 then 199 / 1000 else
  if m = 8 then 173 / 1000 else
  if m = 9 then 154 / 1000 else
  138 / 1000
def V (m : ℕ) : ℝ :=
  if m = 0 then 0 else
  if m = 1 then 829 / 1000 else
  if m = 2 then 657 / 1000 else
  if m = 3 then 536 / 1000 else
  if m = 4 then 415 / 1000 else
  if m = 5 then 323 / 1000 else
  if m = 6 then 266 / 1000 else
  if m = 7 then 226 / 1000 else
  if m = 8 then 197 / 1000 else
  if m = 9 then 174 / 1000 else
  157 / 1000

lemma estimates (m : ℕ) (hm : 0 < m) :
    0.23567 * m - E m ≤ (G₀ m + G₁ m)/2 ∧
    0.328488 * m - V m ≤ G₀ m ∧ (5 ≤ m → 0.09949 * m ≤ G₁ m) := by
  by_cases h : m < 10
  · interval_cases m <;> norm_num [G₀,G₁,E,V]
  have hr : (10:ℝ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
  simp only [G₀,G₁,E,V, ite_eq_right (show m ≠ 0 by omega), ite_eq_right (show m ≠ 1 by omega),
    ite_eq_right (show m ≠ 2 by omega), ite_eq_right (show m ≠ 3 by omega), ite_eq_right (show m ≠ 4 by omega),
    ite_eq_right (show m ≠ 5 by omega), ite_eq_right (show m ≠ 6 by omega), ite_eq_right (show m ≠ 7 by omega),
    ite_eq_right (show m ≠ 8 by omega), ite_eq_right (show m ≠ 9 by omega)]
  refine ⟨?_, ?_, fun _ => ?_⟩ <;> linarith

theorem both (h : Ordered G₀ G₁) : SquareSpectral (W E) ∧ PowerSpectral (W V) :=
  ⟨toSquare h (fun m hm => (estimates m hm).1),
   toPower h (fun m hm => (estimates m hm).2.1)
     (fun m hm => (estimates m (by omega)).2.2 hm)⟩
#print axioms both
end
end DoubleFactorial.Hotta
