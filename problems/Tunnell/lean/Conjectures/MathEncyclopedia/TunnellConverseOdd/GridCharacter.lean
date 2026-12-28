import Conjectures.MathEncyclopedia.TunnellConverseOdd.GridCoords

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Comparison of the three local character factors. The identities use
congruences of the actual numerator, so they do not require that numerator
to be a unit. Vanishing terms are transported without any exceptional case.
-/

namespace Farey

lemma jacobi_cancel_square {q : ℕ} {x a j : ℤ} (hc : x.natAbs.Coprime q)
    (h : x*j ≡ a [ZMOD (q:ℤ)]) : jacobiSym (x*a) q = jacobiSym j q := by
  rw [jacobiSym.mod_left' (h.mul_left x).symm,← mul_assoc,← sq,jacobiSym.mul_left,
    jacobiSym_sq_left_eq_one hc,one_mul]

lemma twoChar_odd_sq (n : ℕ) {b : ℕ} (hb : Odd b) :
    twoChar n b * twoChar n b = 1 := by
  have ho : (b:ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hb
  unfold twoChar
  rw [ZMod.χ₄_int_eq_if_mod_four,ZMod.χ₈'_int_eq_if_mod_eight,ho]
  split_ifs <;> first | decide | contradiction

variable {k : OrderKind} {n m : ℕ} [hn : Fact (IsTunnellN n)] {x : Block} {s : Site}

lemma grid_congruences (hm : OrderMatches k n) (hx : x.Primitive k n m)
    (hs : s ∈ sites (m*quadDisc n)) (h : datum (m*quadDisc n) s = encode n x) :
    (x.b:ℤ)*s.1 ≡ x.f [ZMOD ((twoPart n:ℤ)*(oddPart n/x.e:ℕ))] ∧
      -(kScale k:ℤ)*x.c*s.1 ≡ x.a [ZMOD (x.e:ℤ)] := by
  obtain ⟨hC,hB,hU,hV⟩ := datum_spec hs
  rw [h] at hC hB hU hV
  simp only [encode,Nat.cast_mul,Nat.cast_ofNat] at hC hB hU hV
  have hnq : ((m*quadDisc n:ℕ):ℤ) =
      (m:ℤ)*twoPart n*x.e*((oddPart n/x.e:ℕ):ℤ) := by
    have hh : m*quadDisc n = m*twoPart n*x.e*(oddPart n/x.e) := by
      rw [mul_assoc (m*twoPart n),Nat.mul_div_cancel' hx.divisor,
        quadDisc_eq_twoPart_mul hn.out,mul_assoc]
    exact_mod_cast hh
  have hk : (kScale k:ℤ)*twoPart n = 32 := by exact_mod_cast scale_twoPart hm
  rw [Nat.cast_mul] at hnq
  rw [Arc.U,← hB,hnq] at hU
  rw [Arc.V,← hC,hnq,← hk] at hV
  constructor
  · rw [Int.modEq_iff_dvd]
    refine ⟨-s.2.r*m,?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast (pos_of_dvd_oddPart hx.divisor).ne' : (x.e:ℤ) ≠ 0)
    linear_combination hU
  · rw [Int.modEq_iff_dvd]
    refine ⟨s.2.a*m*((oddPart n/x.e:ℕ):ℤ),?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast (twoPart_pos n).ne' : (twoPart n:ℤ) ≠ 0)
    linear_combination hV

theorem grid_weight (hm : OrderMatches k n) (hx : x.Primitive k n m)
    (hs : s ∈ sites (m*quadDisc n)) (h : datum (m*quadDisc n) s = encode n x) :
    weight k n x = discChar n s.1 := by
  obtain ⟨h₁,h₂⟩ := grid_congruences hm hx hs h
  have hc : (-(kScale k:ℤ)*x.c).natAbs.Coprime x.e := by
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (grossScale_coprime k (odd_of_dvd_oddPart hx.divisor)).mul_left hx.ce
  have hb : (x.b:ℤ).natAbs.Coprime (oddPart n/x.e) := by
    rw [Int.natAbs_natCast]
    exact hx.bq
  have hχ : twoChar n ((x.b:ℤ)*x.f) = twoChar n s.1 := by
    have hsmall := h₁.of_dvd (dvd_mul_right _ _)
    rw [twoChar_congr (hsmall.mul_left (x.b:ℤ)).symm,← mul_assoc,twoChar_mul,twoChar_mul,
      twoChar_odd_sq n hx.odd_b,one_mul]
  rw [weight,mul_right_comm (-(kScale k:ℤ)),jacobi_cancel_square hc h₂,
    jacobi_cancel_square hb (h₁.of_dvd (dvd_mul_left _ _)),hχ,discChar_factor hx.divisor]
  ring

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
