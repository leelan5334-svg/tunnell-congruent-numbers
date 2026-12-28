import Mathlib

namespace TunnellPrime

/-- A prime has at most one positive representation by `d * x² + y²` for `d ≥ 2`. -/
theorem binary_unique {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) {x y u v : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : (p : ℤ) = (d : ℤ) * x^2 + y^2)
    (huv : (p : ℤ) = (d : ℤ) * u^2 + v^2) : x = u ∧ y = v := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h₁ := mul_pos hx hv
  have h₂ := mul_pos hu hy
  have hprod : (x*v - u*y) * (x*v + u*y) = (p : ℤ) * (x^2 - u^2) := by
    linear_combination u^2 * hxy - x^2 * huv
  have hsq : (x*v + u*y)^2 < (p : ℤ)^2 := by
    calc
      _ < (d : ℤ) * (x*v + u*y)^2 := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right
          (show (1 : ℤ) < d by omega) (pow_pos (add_pos h₁ h₂) 2)
      _ ≤ (d : ℤ) * (x*v + u*y)^2 + ((d : ℤ)*x*u - y*v)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = ((d : ℤ)*x^2 + y^2) * ((d : ℤ)*u^2 + v^2) := by ring
      _ = (p : ℤ)^2 := by rw [← hxy, ← huv, pow_two]
  have hsmall : x*v + u*y < (p : ℤ) := (sq_lt_sq₀ (add_pos h₁ h₂).le hpz.le).mp hsq
  have hdet : x*v - u*y = 0 := by
    have hdiv : (p : ℤ) ∣ (x*v - u*y) * (x*v + u*y) := ⟨_,hprod⟩
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with h | h
    · exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    · exact (hsmall.not_ge (Int.le_of_dvd (add_pos h₁ h₂) h)).elim
  rw [hdet, zero_mul] at hprod
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod.symm).resolve_left hpz.ne')
  have hxu : x = u := (sq_eq_sq₀ hx.le hu.le).mp heq
  rw [hxu] at hdet
  exact ⟨hxu, (mul_left_cancel₀ hu.ne' (sub_eq_zero.mp hdet)).symm⟩

end TunnellPrime

#print axioms TunnellPrime.binary_unique
