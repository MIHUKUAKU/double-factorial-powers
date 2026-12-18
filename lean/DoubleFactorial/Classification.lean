import DoubleFactorial.MainResult
import DoubleFactorial.WalkProof
import DoubleFactorial.OddCertificate

namespace DoubleFactorial
open OddWalk

theorem oddWindowVerified : OddWindow := by
  intro n y hn hu _ he
  change F n + 1 = y^2 at he
  have hit := List.all_eq_true.mp covered (y%65536) (List.mem_range.mpr (Nat.mod_lt y (by decide)))
  rw [← Nat.pow_mod, beq_iff_eq] at hit
  have hh : squares[(F n % 65536+1)%65536]? = some true := by
    rwa [Nat.mod_add_mod, he]
  have h := seed_keep hn he hh 99999999 0 [] (.inr (by omega))
  rw [show F 0 % 65536 = 1 by rfl] at h
  have mem := preserve he moduli _ allPrime h
  change n ∈ run 99999999 at mem
  rw [OddWalk.empty] at mem
  simp at mem

/-- The four arguments are the two Chebyshev estimates and the two
specialized Hotta estimates. All double-factorial deductions, including
the finite sieves, are discharged here. -/
theorem classification_relative (rs : Layers.RS) (rr : RR)
    (hs : SquareSpectral (Hotta.W Hotta.E)) (hp : PowerSpectral (Hotta.W Hotta.V)) :
    Classification :=
  classification_of_inputs rs rr hs hp oddWindowVerified

#print axioms oddWindowVerified
#check classification_relative
#print axioms classification_relative
end DoubleFactorial
