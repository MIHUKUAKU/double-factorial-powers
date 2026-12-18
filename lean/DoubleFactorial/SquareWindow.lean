import DoubleFactorial.ResidueSieve
import DoubleFactorial.Modulo
namespace DoubleFactorial.SquareWindow
open DoubleFactorial.ResidueSieve
def sift (k n q : ℕ) (s : List ℕ) : List ℕ :=
  let t := table k q
  if 0 < q ∧ ((List.range q).all fun r => t[r^k % q]? == some true) = true then
    let a := residues q n
    s.filter fun x =>
      let f := (a[x]?).getD 0
      t[(f+1)%q]? == some true
  else s

theorem preserve {k n x y : ℕ} (hx : x < n) (h : Nat.doubleFactorial x + 1 = y^k)
    (q : ℕ) (s : List ℕ) (hs : x ∈ s) : x ∈ sift k n q s := by
  unfold sift
  dsimp only
  split
  · rename_i ht
    have hit := List.all_eq_true.mp ht.2 (y%q) (List.mem_range.mpr (Nat.mod_lt y ht.1))
    rw [← Nat.pow_mod] at hit
    refine List.mem_filter.mpr ⟨hs, ?_⟩
    simp only [(correct q n).2 x hx, Option.getD_some, Nat.mod_add_mod, Bool.or_eq_true]
    rwa [h]
  · exact hs

def check (k n : ℕ) (qs : List ℕ) :=
  (qs.foldl (fun s q => sift k n q s) ((List.range n).drop 19999)).isEmpty

theorem sound {k n x y : ℕ} (qs : List ℕ) (hc : check k n qs = true)
    (lo : 19999 ≤ x) (hi : x < n) : Nat.doubleFactorial x + 1 ≠ y^k := by
  intro h
  have aux (l s : List ℕ) (hs : x ∈ s) :
      x ∈ l.foldl (fun a q => sift k n q a) s := by
    induction l generalizing s with
    | nil => exact hs
    | cons q l ih => exact ih _ (preserve hi h q s hs)
  have mem : x ∈ (List.range n).drop 19999 := by
    rw [List.range_eq_range', List.drop_range']
    simp
    omega
  have hm := aux qs _ mem
  unfold check at hc
  simp at hc
  rw [hc] at hm
  simp at hm
theorem plus {x y : ℕ} (lo : 19999 ≤ x) (hi : x < 199999) :
    Nat.doubleFactorial x + 1 ≠ y^2 := by
  apply sound [200003,200009,200017,200023,200029,200033,200041,200063,200087,200117,
    200131,200153,200159,200171,200177,200183,200191,200201,200227,200231,200237,
    200257,200273,200293,200297,200323,200329,200341,200351,200357] _ lo hi
  native_decide
#print axioms plus
end DoubleFactorial.SquareWindow
