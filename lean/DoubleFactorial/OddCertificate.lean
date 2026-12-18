import OddWalk
namespace DoubleFactorial.OddWalk
theorem empty : run 99999999 = [] := by native_decide
theorem covered : ((List.range 65536).all fun r =>
    squares[r^2 % 65536]? == some true) = true := by native_decide
#print axioms empty
end DoubleFactorial.OddWalk
