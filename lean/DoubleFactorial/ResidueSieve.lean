import DoubleFactorial.Core
import Mathlib.Tactic.NormNum.Prime
set_option autoImplicit false
namespace DoubleFactorial.ResidueSieve

def residues (q n : ℕ) : Array ℕ :=
  (List.range n).foldl (fun a i => a.push
    (if i < 2 then 1 % q else i * (a[i-2]?).getD 0 % q)) #[]

theorem correct (q n : ℕ) : (residues q n).size = n ∧
    ∀ i < n, (residues q n)[i]? = some (i.doubleFactorial % q) := by
  induction n with
  | zero => simp [residues]
  | succ n ih =>
    have step : residues q (n+1) = (residues q n).push
        (if n < 2 then 1 % q else n * ((residues q n)[n-2]?).getD 0 % q) := by
      simp [residues, List.range_succ]
    rw [step]
    refine ⟨by simp [ih.1], ?_⟩
    intro i hi
    rw [Array.getElem?_push, ih.1]
    split
    · subst i
      match n with
      | 0 => rfl
      | 1 => rfl
      | m+2 =>
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, ih.2 m (by omega)]
        simp [Nat.mul_mod_mod]
    · exact ih.2 i (by omega)

def table (k q : ℕ) := (List.range q).foldl
  (fun a r => a.setIfInBounds (r^k % q) true) (Array.replicate q false)

def sift (k n q : ℕ) (s : List ℕ) : List ℕ :=
  let t := table k q
  if 0 < q ∧ ((List.range q).all fun r => t[r^k % q]? == some true) = true then
    let a := residues q n
    s.filter fun x =>
      let f := (a[x]?).getD 0
      t[(f+1)%q]? == some true || t[(f+ (q-1))%q]? == some true
  else s

theorem preserve {k n x y : ℕ} (hx : x < n) (h : Adjacent x (y^k))
    (q : ℕ) (s : List ℕ) (hs : x ∈ s) : x ∈ sift k n q s := by
  unfold sift
  dsimp only
  split
  · rename_i ht
    have hit := List.all_eq_true.mp ht.2 (y%q) (List.mem_range.mpr (Nat.mod_lt y ht.1))
    rw [← Nat.pow_mod] at hit
    refine List.mem_filter.mpr ⟨hs, ?_⟩
    simp only [(correct q n).2 x hx, Option.getD_some, Nat.mod_add_mod, Bool.or_eq_true]
    rcases h with h|h
    · left
      rwa [h]
    · right
      rw [h, Nat.add_assoc, show 1+(q-1)=q by have := ht.1; omega, Nat.add_mod_right]
      exact hit
  · exact hs

def check (k n : ℕ) (qs : List ℕ) :=
  (qs.foldl (fun s q => sift k n q s) ((List.range n).drop 257)).isEmpty

theorem sound {k n x y : ℕ} (qs : List ℕ) (hc : check k n qs = true)
    (lo : 257 ≤ x) (hi : x < n) : ¬ Adjacent x (y^k) := by
  intro h
  have aux (l s : List ℕ) (hs : x ∈ s) :
      x ∈ l.foldl (fun a q => sift k n q a) s := by
    induction l generalizing s with
    | nil => exact hs
    | cons q l ih => exact ih _ (preserve hi h q s hs)
  have mem : x ∈ (List.range n).drop 257 := by
    rw [List.range_eq_range', List.drop_range']
    simp
    omega
  have hm := aux qs _ mem
  unfold check at hc
  simp at hc
  rw [hc] at hm
  simp at hm
end DoubleFactorial.ResidueSieve

namespace DoubleFactorial.ResidueSieve
theorem smallPrime {x y k : ℕ} (lo : 257 ≤ x) (hi : x < 19999)
    (hp : k.Prime) (hk : k < 11) : ¬ Adjacent x (y^k) := by
  have cases : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by
    interval_cases k <;> first | decide | norm_num at hp
  rcases cases with rfl|rfl|rfl|rfl
  · apply sound [20021, 20029, 20089, 20101, 20113, 20117, 20129, 20149, 20161, 20173, 20177, 20201, 20233, 20249, 20261, 20269, 20297, 20333, 20341, 20353, 20357, 20369, 20389, 20393, 20441, 20477, 20509, 20521, 20533, 20549, 20593, 20641, 20681, 20693, 20717, 20749] _ lo hi
    native_decide
  · apply sound [20011, 20023, 20029, 20047, 20071, 20089, 20101, 20107, 20113, 20143, 20149, 20161, 20173, 20233, 20269, 20287, 20323, 20341] _ lo hi
    native_decide
  · apply sound [20011, 20021, 20051, 20071, 20101, 20161, 20201, 20231, 20261, 20341, 20411] _ lo hi
    native_decide
  · apply sound [20021, 20063, 20147, 20161, 20231, 20287, 20357, 20399, 20441, 20483, 20693, 20707, 20749, 20903, 20959] _ lo hi
    native_decide
#print axioms smallPrime
end DoubleFactorial.ResidueSieve
