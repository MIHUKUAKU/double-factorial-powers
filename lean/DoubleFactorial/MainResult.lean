import DoubleFactorial.PrimeWeights
import DoubleFactorial.Progression

namespace DoubleFactorial

/-- The analytic estimates are external inputs. The only outstanding bounded
check concerns the positive square shift at odd indices. -/
theorem classification_of_inputs (rs : Layers.RS) (rr : RR)
    (hs : SquareSpectral (Hotta.W Hotta.E)) (hp : PowerSpectral (Hotta.W Hotta.V))
    (ho : OddWindow) : Classification :=
  PrimeWeights.fromLiterature rs (cubeTheta_of_RR rr) hs hp ho

#print axioms classification_of_inputs
end DoubleFactorial
