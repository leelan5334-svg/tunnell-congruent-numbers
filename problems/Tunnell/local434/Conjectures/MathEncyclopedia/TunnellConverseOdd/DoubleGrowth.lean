import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
For a point on the congruent number curve, put u = x/n. Duplication
sends u to (u²+1)² / (4u(u²-1)). Its 2-adic absolute value grows strictly
and is greater than one after the first step. In particular this argument
requires no classification theorem about rational torsion.
-/

namespace Doubling

private lemma unit_residue {z : ℤ_[2]} (hz : ‖z‖ = 1) :
    PadicInt.toZMod z = 1 := by
  have h := ((PadicInt.isUnit_iff.mpr hz).map PadicInt.toZMod).ne_zero
  exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ h

private lemma unit_close {u : ℚ_[2]} (h : ‖u‖ = 1) : ‖u - 1‖ < 1 ∧ ‖u + 1‖ < 1 := by
  let z : ℤ_[2] := ⟨u,h.le⟩
  have hr := unit_residue (z := z) h
  change ‖z - 1‖ < 1 ∧ ‖z + 1‖ < 1
  rw [← PadicInt.not_isUnit_iff,← PadicInt.not_isUnit_iff]
  constructor
  · intro hu
    have H := (hu.map PadicInt.toZMod).ne_zero
    rw [map_sub,hr,map_one,sub_self] at H
    exact H rfl
  · intro hu
    have H := (hu.map PadicInt.toZMod).ne_zero
    rw [map_add,hr,map_one] at H
    exact H (by decide)

private lemma two_norm : ‖(2:ℚ_[2])‖ = 1/2 := by
  simpa using (Padic.norm_p (p := 2))

private lemma unit_square {u : ℚ_[2]} (h : ‖u‖ = 1) :
    ‖u ^ 2 - 1‖ < 1/2 ∧ ‖u ^ 2 + 1‖ = 1/2 := by
  obtain ⟨h₁,h₂⟩ := unit_close h
  have H : ‖u - 1‖ ≤ 1/2 := by
    have hs := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (u-1) 0
    norm_num at hs
    exact hs.mp h₁
  have hl : ‖u ^ 2 - 1‖ < 1/2 := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring,norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right H (norm_nonneg _)) (by linarith)
  refine ⟨hl,?_⟩
  have hs : ‖u ^ 2 - 1‖ < ‖(2:ℚ_[2])‖ := two_norm.symm ▸ hl
  rw [show u ^ 2 + 1 = (u ^ 2 - 1) + 2 by ring,
    Padic.add_eq_max_of_ne hs.ne,max_eq_right hs.le,two_norm]

private lemma square_norm {u : ℚ_[2]} (h : ‖u‖ ≠ 1) :
    ‖u ^ 2 + 1‖ = max (‖u‖ ^ 2) 1 ∧ ‖u ^ 2 - 1‖ = max (‖u‖ ^ 2) 1 := by
  have hn : ‖u ^ 2‖ ≠ 1 := by
    rw [norm_pow]
    rcases lt_or_gt_of_ne h with hl|hl
    · exact ne_of_lt (by nlinarith [norm_nonneg u])
    · exact ne_of_gt (by nlinarith)
  have h₁ : ‖u ^ 2‖ ≠ ‖(1:ℚ_[2])‖ := by rwa [norm_one]
  have h₂ : ‖u ^ 2‖ ≠ ‖(-1:ℚ_[2])‖ := by rwa [norm_neg,norm_one]
  rw [Padic.add_eq_max_of_ne h₁,sub_eq_add_neg,Padic.add_eq_max_of_ne h₂,
    norm_neg,norm_one,norm_pow]
  exact ⟨rfl,rfl⟩

theorem norm_growth {u : ℚ_[2]} (h₀ : u ≠ 0) (h₁ : u ^ 2 - 1 ≠ 0) :
    max ‖u‖ 1 < ‖(u ^ 2 + 1) ^ 2 / (4 * u * (u ^ 2 - 1))‖ := by
  have h4 : ‖(4:ℚ_[2])‖ = 1/4 := by
    rw [show (4:ℚ_[2]) = 2 ^ 2 by norm_num,norm_pow,two_norm]
    norm_num
  rw [norm_div,norm_mul,norm_mul,h4,norm_pow,lt_div_iff₀ (by positivity)]
  by_cases h : ‖u‖ = 1
  · obtain ⟨h₂,h₃⟩ := unit_square h
    rw [h,h₃,max_self]
    linarith
  obtain ⟨h₂,h₃⟩ := square_norm h
  rw [h₂,h₃]
  rcases lt_or_gt_of_ne h with hl|hl
  · have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [max_eq_right hl.le,max_eq_right hsq]
    linarith
  · have hsq : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    rw [max_eq_left hl.le,max_eq_left hsq]
    have hp : 0 < ‖u‖ ^ 4 := by positivity
    linarith

end Doubling

end Conjectures.MathEncyclopedia.TunnellConverseOdd
