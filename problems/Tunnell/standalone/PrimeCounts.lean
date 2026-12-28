import standalone.BinaryExist
import standalone.BinaryUnique
import standalone.SignCount

/- Prime obstructions to the Tunnell equalities. This file and its three
   supporting files use Mathlib alone. There is no external rank input. -/

namespace TunnellPrime

private theorem both_nonzero {p d t : ℕ}
    (hr : (d = 2 ∧ p % 8 = 3) ∨ (d = 4 ∧ p % 8 = 5)) (ht : 8 ∣ t) :
    ∀ q ∈ reps p d t, q.1 ≠ 0 ∧ q.2.1 ≠ 0 := by
  rintro ⟨x,y,z⟩ he
  change (p:ℤ) = (d:ℤ)*x^2 + y^2 + (t:ℤ)*z^2 at he
  change x ≠ 0 ∧ y ≠ 0
  have hs : y^2 % 8 = 0 ∨ y^2 % 8 = 1 ∨ y^2 % 8 = 4 := by
    rw [sq,Int.mul_emod]
    have h0 := Int.emod_nonneg y (show (8 : ℤ) ≠ 0 by decide)
    have h1 := Int.emod_lt_of_pos y (show (0 : ℤ) < 8 by decide)
    interval_cases y % 8 <;> decide
  have hz := dvd_mul_of_dvd_left (show (8:ℤ) ∣ t by exact_mod_cast ht) (z^2)
  constructor
  · rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at he
    omega
  · rintro rfl
    rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> norm_num at he <;> omega

private theorem positive_solution {p d : ℕ} (hp : p.Prime)
    (hr : (d = 2 ∧ p % 8 = 3) ∨ (d = 4 ∧ p % 8 = 5)) :
    ∃! r : ℤ × ℤ, 0 < r.1 ∧ 0 < r.2 ∧ (p:ℤ) = (d:ℤ)*r.1^2 + r.2^2 := by
  obtain ⟨x,y,h⟩ := binary_exists hp hr
  obtain ⟨hx,hy⟩ := both_nonzero hr (dvd_refl 8) (x,y,0) (by simpa [reps] using h)
  have hx' : 0 < |x| := abs_pos.mpr hx
  have hy' : 0 < |y| := abs_pos.mpr hy
  have he : (p:ℤ) = (d:ℤ)*|x|^2 + |y|^2 := by simpa only [sq_abs] using h
  refine ⟨(|x|,|y|),⟨hx',hy',he⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,huv⟩
  obtain ⟨h₁,h₂⟩ := binary_unique hp (show 2 ≤ d by omega) hu hv hx' hy' huv he
  exact Prod.ext h₁ h₂

theorem prime_count {p d t : ℕ} (hp : p.Prime)
    (hr : (d = 2 ∧ p % 8 = 3) ∨ (d = 4 ∧ p % 8 = 5)) (ht : 0 < t) (h8 : 8 ∣ t) :
    (reps p d t).ncard % 8 = 4 :=
  count_mod_eight (by omega) ht (both_nonzero hr h8) (positive_solution hp hr)

/-- Both representation counts leave remainder four modulo eight. -/
theorem prime_mismatch {p d : ℕ} (hp : p.Prime)
    (hr : (d = 2 ∧ p % 8 = 3) ∨ (d = 4 ∧ p % 8 = 5)) :
    2 * (reps p d 32).ncard ≠ (reps p d 8).ncard := by
  have h₁ := prime_count (t := 32) hp hr (by decide) (by decide)
  have h₂ := prime_count (t := 8) hp hr (by decide) (by decide)
  omega

end TunnellPrime

#print axioms TunnellPrime.prime_count
#print axioms TunnellPrime.prime_mismatch
