import DoubleFactorial.PowerGap

/-! Further kernel certificates in bounded blocks. No native_decide. -/
set_option autoImplicit false
namespace DoubleFactorial.PowerGap

def Block (lo size : ℕ) : Prop := ∀ x : ℕ, lo ≤ x → x < lo + size → test x = true

private theorem block_of_all {lo size : ℕ}
    (h : (List.range size).all (fun i => test (lo+i)) = true) : Block lo size := by
  intro x hl hh
  have he : test (lo+(x-lo)) = true :=
    List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hl] at he

private theorem join {lo a b : ℕ} (h : Block lo a) (g : Block (lo+a) b) :
    Block lo (a+b) := by
  intro x hl hh
  by_cases hx : x < lo+a
  · exact h x hl hx
  exact g x (by omega) (by omega)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
private theorem b65 : Block 65 4 := block_of_all (by decide +kernel)
private theorem b69 : Block 69 4 := block_of_all (by decide +kernel)
private theorem b73 : Block 73 4 := block_of_all (by decide +kernel)
private theorem b77 : Block 77 4 := block_of_all (by decide +kernel)
private theorem b81 : Block 81 4 := block_of_all (by decide +kernel)
private theorem b85 : Block 85 4 := block_of_all (by decide +kernel)
private theorem b89 : Block 89 4 := block_of_all (by decide +kernel)
private theorem b93 : Block 93 4 := block_of_all (by decide +kernel)
private theorem b97 : Block 97 4 := block_of_all (by decide +kernel)
private theorem b101 : Block 101 4 := block_of_all (by decide +kernel)
private theorem b105 : Block 105 4 := block_of_all (by decide +kernel)
private theorem b109 : Block 109 4 := block_of_all (by decide +kernel)
private theorem b113 : Block 113 4 := block_of_all (by decide +kernel)
private theorem b117 : Block 117 4 := block_of_all (by decide +kernel)
private theorem b121 : Block 121 4 := block_of_all (by decide +kernel)
private theorem b125 : Block 125 4 := block_of_all (by decide +kernel)
private theorem b129 : Block 129 4 := block_of_all (by decide +kernel)
private theorem b133 : Block 133 4 := block_of_all (by decide +kernel)
private theorem b137 : Block 137 4 := block_of_all (by decide +kernel)
private theorem b141 : Block 141 4 := block_of_all (by decide +kernel)
private theorem b145 : Block 145 4 := block_of_all (by decide +kernel)
private theorem b149 : Block 149 4 := block_of_all (by decide +kernel)
private theorem b153 : Block 153 4 := block_of_all (by decide +kernel)
private theorem b157 : Block 157 4 := block_of_all (by decide +kernel)
private theorem b161 : Block 161 4 := block_of_all (by decide +kernel)
private theorem b165 : Block 165 4 := block_of_all (by decide +kernel)
private theorem b169 : Block 169 4 := block_of_all (by decide +kernel)
private theorem b173 : Block 173 4 := block_of_all (by decide +kernel)
private theorem b177 : Block 177 4 := block_of_all (by decide +kernel)
private theorem b181 : Block 181 4 := block_of_all (by decide +kernel)
private theorem b185 : Block 185 4 := block_of_all (by decide +kernel)
private theorem b189 : Block 189 4 := block_of_all (by decide +kernel)
private theorem b193 : Block 193 4 := block_of_all (by decide +kernel)
private theorem b197 : Block 197 4 := block_of_all (by decide +kernel)
private theorem b201 : Block 201 4 := block_of_all (by decide +kernel)
private theorem b205 : Block 205 4 := block_of_all (by decide +kernel)
private theorem b209 : Block 209 4 := block_of_all (by decide +kernel)
private theorem b213 : Block 213 4 := block_of_all (by decide +kernel)
private theorem b217 : Block 217 4 := block_of_all (by decide +kernel)
private theorem b221 : Block 221 4 := block_of_all (by decide +kernel)
private theorem b225 : Block 225 4 := block_of_all (by decide +kernel)
private theorem b229 : Block 229 4 := block_of_all (by decide +kernel)
private theorem b233 : Block 233 4 := block_of_all (by decide +kernel)
private theorem b237 : Block 237 4 := block_of_all (by decide +kernel)
private theorem b241 : Block 241 4 := block_of_all (by decide +kernel)
private theorem b245 : Block 245 4 := block_of_all (by decide +kernel)
private theorem b249 : Block 249 4 := block_of_all (by decide +kernel)
private theorem b253 : Block 253 4 := block_of_all (by decide +kernel)

theorem block_65_256 : Block 65 192 :=
  join (lo := 65) (a := 4) (b := 188) b65 (join (lo := 69) (a := 4) (b := 184) b69 (join (lo := 73) (a := 4) (b := 180) b73 (join (lo := 77) (a := 4) (b := 176) b77 (join (lo := 81) (a := 4) (b := 172) b81 (join (lo := 85) (a := 4) (b := 168) b85 (join (lo := 89) (a := 4) (b := 164) b89 (join (lo := 93) (a := 4) (b := 160) b93 (join (lo := 97) (a := 4) (b := 156) b97 (join (lo := 101) (a := 4) (b := 152) b101 (join (lo := 105) (a := 4) (b := 148) b105 (join (lo := 109) (a := 4) (b := 144) b109 (join (lo := 113) (a := 4) (b := 140) b113 (join (lo := 117) (a := 4) (b := 136) b117 (join (lo := 121) (a := 4) (b := 132) b121 (join (lo := 125) (a := 4) (b := 128) b125 (join (lo := 129) (a := 4) (b := 124) b129 (join (lo := 133) (a := 4) (b := 120) b133 (join (lo := 137) (a := 4) (b := 116) b137 (join (lo := 141) (a := 4) (b := 112) b141 (join (lo := 145) (a := 4) (b := 108) b145 (join (lo := 149) (a := 4) (b := 104) b149 (join (lo := 153) (a := 4) (b := 100) b153 (join (lo := 157) (a := 4) (b := 96) b157 (join (lo := 161) (a := 4) (b := 92) b161 (join (lo := 165) (a := 4) (b := 88) b165 (join (lo := 169) (a := 4) (b := 84) b169 (join (lo := 173) (a := 4) (b := 80) b173 (join (lo := 177) (a := 4) (b := 76) b177 (join (lo := 181) (a := 4) (b := 72) b181 (join (lo := 185) (a := 4) (b := 68) b185 (join (lo := 189) (a := 4) (b := 64) b189 (join (lo := 193) (a := 4) (b := 60) b193 (join (lo := 197) (a := 4) (b := 56) b197 (join (lo := 201) (a := 4) (b := 52) b201 (join (lo := 205) (a := 4) (b := 48) b205 (join (lo := 209) (a := 4) (b := 44) b209 (join (lo := 213) (a := 4) (b := 40) b213 (join (lo := 217) (a := 4) (b := 36) b217 (join (lo := 221) (a := 4) (b := 32) b221 (join (lo := 225) (a := 4) (b := 28) b225 (join (lo := 229) (a := 4) (b := 24) b229 (join (lo := 233) (a := 4) (b := 20) b233 (join (lo := 237) (a := 4) (b := 16) b237 (join (lo := 241) (a := 4) (b := 12) b241 (join (lo := 245) (a := 4) (b := 8) b245 (join (lo := 249) (a := 4) (b := 4) b249 (b253)))))))))))))))))))))))))))))))))))))))))))))))

theorem classification_256 {x y k : ℕ} (hx : x ≤ 256) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    Adjacent x (y^k) ↔ Listed x y k := by
  by_cases h : x ≤ 64
  · exact classification_64 h hy hk
  have ht := block_65_256 x (by omega) (by omega)
  exact ⟨fun hadj => (sound hy hk ht hadj).elim, of_listed⟩

/-- The exact unbounded statement still needed after the finite certificate. -/
theorem classification_iff_above256 :
    Classification ↔
      ∀ x b p : ℕ, 257 ≤ x → 2 ≤ b → p.Prime → ¬ Adjacent x (b ^ p) := by
  rw [classification_iff_prime_exclusion]
  constructor
  · exact fun h x b p hx => h x b p (by omega)
  · intro tail x b p hx hb hp h
    by_cases hsmall : x ≤ 256
    · have hlist := (classification_256 hsmall hb hp.two_le).mp h
      unfold Listed at hlist
      omega
    exact tail x b p (by omega) hb hp h

#print axioms classification_256
#print axioms classification_iff_above256
end DoubleFactorial.PowerGap
