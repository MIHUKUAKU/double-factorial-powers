import Init
namespace DoubleFactorial.OddWalk

def advance (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | t+1, i, r => advance q t (i+1) ((r*(2*i+1))%q)

def seed (a : Array Bool) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | t+1, i, r, acc =>
    let v := (r*(2*i+1))%65536
    seed a t (i+1) v (if 100000 ≤ i+1 ∧ a[(v+1)%65536]? = some true
      then (i+1)::acc else acc)

def sweep (q : Nat) : List Nat → Nat → Nat → List Nat → List Nat
  | [], _, _, acc => acc.reverse
  | j::js, i, r, acc =>
    let v := if i ≤ j then advance q (j-i) i r else advance q j 0 1
    let z := (v+1)%q
    sweep q js j v (if z == 0 || Nat.powMod z ((q-1)/2) q == 1 then j::acc else acc)

def squares := (List.range 65536).foldl
  (fun a r => a.setIfInBounds (r^2 % 65536) true) (Array.replicate 65536 false)

def moduli : List Nat := [200000033, 200000039, 200000051, 200000069, 200000081,
  200000083, 200000089, 200000093, 200000107, 200000117, 200000123, 200000131,
  200000161, 200000183, 200000201, 200000209, 200000221, 200000237, 200000239,
  200000243, 200000299, 200000321, 200000329]

def run (bound : Nat) := moduli.foldl (fun s q => sweep q s 0 1 []) (seed squares bound 0 1 [])
end DoubleFactorial.OddWalk
