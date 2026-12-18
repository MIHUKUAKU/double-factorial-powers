import DoubleFactorial.Consequences
import DoubleFactorial.ResidueSieve
import DoubleFactorial.PowerGap256

namespace DoubleFactorial
theorem primeFinite {x y p : ℕ} (hx : 257 ≤ x) (hn : (x+1)/2 < 10000)
    (hy : 2 ≤ y) (hp : p.Prime) : ¬ Adjacent x (y^p) := by
  by_cases hk : p < 11
  · exact ResidueSieve.smallPrime hx (by omega) hp hk
  exact no_large_prime_below_10000 hx hn hy hp (by omega)

theorem classification_iff_tail :
    Classification ↔ ∀ x b p : ℕ, 10000 ≤ (x+1)/2 → 2 ≤ b → p.Prime →
        ¬ Adjacent x (b ^ p) := by
  rw [PowerGap.classification_iff_above256]
  constructor
  · exact fun h x b p hx => h x b p (by omega)
  · intro h x b p hx hb hp
    by_cases hn : (x+1)/2 < 10000
    · exact primeFinite hx hn hb hp
    exact h x b p (by omega) hb hp
theorem classification_19998 {x y k : ℕ} (hx : x ≤ 19998) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    Adjacent x (y^k) ↔ Listed x y k := by
  by_cases h : x ≤ 256
  · exact PowerGap.classification_256 h hy hk
  refine ⟨fun ha => ?_, of_listed⟩
  obtain ⟨b,p,hb,hp,e⟩ := reduce_exponent hy hk
  rw [e] at ha
  exact (primeFinite (by omega) (by omega) hb hp ha).elim

#print axioms classification_19998
#print axioms classification_iff_tail
end DoubleFactorial
