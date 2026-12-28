import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossRepresentatives
import Conjectures.MathEncyclopedia.TunnellConverseOdd.EisensteinW1

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The genus series as a linear combination of theta series of integral
ideals. Each theta series includes its zero vector. Normalizing by the
full unit group is essential for the two exceptional quadratic rings.
-/

section Theta

variable {n : ℕ} [Fact (IsTunnellN n)]

noncomputable def idealThetaCoeff (C : ClassGroup (QuadRing n)) (m : ℕ) : ℚ :=
  ((grossShell (GrossRep.ofClass C⁻¹).I m).ncard : ℚ) / quadUnitsCard n

noncomputable def idealTheta (C : ClassGroup (QuadRing n)) : PowerSeries ℚ :=
  PowerSeries.mk (idealThetaCoeff C)

lemma idealThetaCoeff_zero (C : ClassGroup (QuadRing n)) :
    idealThetaCoeff C 0 = 1 / (quadUnitsCard n : ℚ) := by
  rw [idealThetaCoeff,grossShell_zero,Set.ncard_singleton,Nat.cast_one]

lemma idealThetaCoeff_pos (C : ClassGroup (QuadRing n)) {m : ℕ} (hm : 0 < m) :
    idealThetaCoeff C m = (idealCountInClass C m : ℚ) := by
  have hw : (quadUnitsCard n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (quadUnitsCard_pos n).ne'
  rw [idealThetaCoeff,grossShell_card (GrossRep.ofClass C⁻¹).ne hm]
  change ((quadUnitsCard n * idealCountInClass ((GrossRep.ofClass C⁻¹).cls)⁻¹ m : ℕ) : ℚ) / _ = _
  rw [GrossRep.ofClass_cls,inv_inv,Nat.cast_mul,mul_div_cancel_left₀ _ hw]

theorem w1Coeff_as_theta {e : ℕ} (he : e ∣ oddPart n) (m : ℕ) :
    w1Coeff n e m = ∑ C : ClassGroup (QuadRing n),
      (((genusChar n e he C : ℤˣ) : ℤ) : ℚ) * idealThetaCoeff C m := by
  by_cases hm : m = 0
  · subst m
    rw [w1Coeff_zero,w1Constant_eq_character_sum he,Finset.sum_div]
    exact Finset.sum_congr rfl fun C _ => by rw [idealThetaCoeff_zero,mul_one_div]
  · have hp := Nat.pos_of_ne_zero hm
    rw [w1Coeff_pos n e hp,← sum_genusChar_ideals_eq_rDivisor he hp]
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,idealThetaCoeff_pos _ hp]

theorem w1Series_as_theta {e : ℕ} (he : e ∣ oddPart n) :
    w1Series n e = ∑ C : ClassGroup (QuadRing n),
      (((genusChar n e he C : ℤˣ) : ℤ) : ℚ) • idealTheta C := by
  apply PowerSeries.ext
  intro m
  rw [w1Series_coeff,w1Coeff_as_theta he,map_sum]
  simp only [map_smul,smul_eq_mul,idealTheta,PowerSeries.coeff_mk]

end Theta

end Conjectures.MathEncyclopedia.TunnellConverseOdd
