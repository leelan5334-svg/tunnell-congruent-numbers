import Mathlib
import Mathlib.NumberTheory.FLT.Four

namespace TunnellNoAreaTwo

/-- A rational triangle of area 2 would give a nonzero solution of
    A^4 + B^4 = C^2 in integers. This needs no rank theorem. -/
theorem no_area_two (x y z : ℚ) (tri : x^2 + y^2 = z^2)
    (area : ((2 : ℕ) : ℚ) = (2⁻¹ : ℚ) * x * y) : False := by
  have xy : x*y = 4 := by
    push_cast at area
    linear_combination (-2) * area
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_mul] at xy
    norm_num at xy
  have quartic : x^4 + (2 : ℚ)^4 = (x*z)^2 := by
    linear_combination x^2 * tri - (x*y+4) * xy
  let D : ℤ := (x.den : ℤ) * (z.den : ℤ)
  let A : ℤ := x.num * (z.den : ℤ)
  let C : ℤ := z.num * (x.den : ℤ)
  have hD : D ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr x.den_ne_zero) (Int.natCast_ne_zero.mpr z.den_ne_zero)
  have hxden : x * (x.den : ℚ) = x.num :=
    ((div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp x.num_div_den).symm
  have hzden : z * (z.den : ℚ) = z.num :=
    ((div_eq_iff (Nat.cast_ne_zero.mpr z.den_ne_zero)).mp z.num_div_den).symm
  have hA : x * (D : ℚ) = A := by
    simp only [D, A, Int.cast_mul, Int.cast_natCast]
    rw [← mul_assoc, hxden]
  have hC : z * (D : ℚ) = C := by
    simp only [D, C, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm (x.den : ℚ) (z.den : ℚ), ← mul_assoc, hzden]
  have hA0 : A ≠ 0 := by
    have ha : (A : ℚ) ≠ 0 := by
      rw [← hA]
      exact mul_ne_zero hx (Int.cast_ne_zero.mpr hD)
    exact_mod_cast ha
  have scaled : (A : ℚ)^4 + (2 * (D : ℚ))^4 = ((A : ℚ) * (C : ℚ))^2 := by
    rw [← hA, ← hC]
    linear_combination (D : ℚ)^4 * quartic
  have intEq : A^4 + (2*D)^4 = (A*C)^2 := by exact_mod_cast scaled
  exact not_fermat_42 hA0 (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hD) intEq

end TunnellNoAreaTwo

#print axioms TunnellNoAreaTwo.no_area_two
