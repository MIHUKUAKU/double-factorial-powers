import DoubleFactorial

/-!
Inspect the statements together with their axiom reports. Analytic
hypotheses to the cutoffs appear in the types printed by #check.
-/

open DoubleFactorial

#print DoubleFactorial.Classification
#print DoubleFactorial.Listed
#check PowerGap.classification_256
#print axioms DoubleFactorial.PowerGap.classification_256
#check PowerGap.classification_iff_above256
#print axioms DoubleFactorial.PowerGap.classification_iff_above256
#check minus_square
#print axioms DoubleFactorial.minus_square
#check passesEuler_all
#print axioms DoubleFactorial.passesEuler_all
#check selected_log_bound
#print axioms DoubleFactorial.selected_log_bound
#check no_large_prime_below_10000
#print axioms DoubleFactorial.no_large_prime_below_10000
#print DoubleFactorial.SquareSpectral
#print DoubleFactorial.PowerSpectral
#print DoubleFactorial.WeightBounds
#print DoubleFactorial.CubeTheta
#check large_square_cutoff
#print axioms DoubleFactorial.large_square_cutoff
#check high_power_cutoff
#print axioms DoubleFactorial.high_power_cutoff
#check cube_cutoff
#print axioms DoubleFactorial.cube_cutoff
#check high_rhs_lt
#print axioms DoubleFactorial.high_rhs_lt

#print DoubleFactorial.Layers.RS
#print DoubleFactorial.RR
#check Layers.weights
#print axioms DoubleFactorial.Layers.weights
#check cubeTheta_of_RR
#print axioms DoubleFactorial.cubeTheta_of_RR
#check PrimeWeights.high
#print axioms DoubleFactorial.PrimeWeights.high
#check oddWindowVerified
#print axioms DoubleFactorial.oddWindowVerified
#check classification_relative
#print axioms DoubleFactorial.classification_relative
