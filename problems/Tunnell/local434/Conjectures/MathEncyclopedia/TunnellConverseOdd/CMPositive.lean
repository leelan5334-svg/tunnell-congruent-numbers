import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspIntegral

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The calibration at n = 2. On the imaginary axis the plain theta series
is strictly positive. The derivative factor is positive above 1/8 and
Fricke reflection covers the remaining interval. This proves nonvanishing
without a numerical estimate of the period.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

private lemma plain_theta_positive {t : ℝ} (ht : 0 < t) :
    0 < ∑' m : ℤ, Real.exp (-π * (m:ℝ)^2 * (8*t)) := by
  have hs : Summable (fun m : ℤ => Real.exp (-π * (m:ℝ)^2 * (8*t))) := by
    simpa using summable_abs_shift_pow_mul_exp 0 0 (show 0 < 8*t by positivity)
  exact hs.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

private lemma fCM2_imag_large {t : ℝ} (ht : 1/8 ≤ t) :
    ∃ r : ℝ, 0 < r ∧ fCM2 (ofComplex (I*t)) = (r:ℂ) := by
  have ht' : 0 < t := by linarith
  have him : 0 < (I * (t : ℂ)).im := by simpa using ht'
  refine ⟨_,mul_pos (factor1_real_pos ht) (plain_theta_positive ht'),?_⟩
  rw [fCM2_apply,ofComplex_apply_of_im_pos him,
    four_mul_shThetaDeriv_quarter_32 him,shTheta_add_half_32 him,Complex.ofReal_mul]
  apply congrArg₂ (· * ·)
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_exp]
    apply congrArg₂ (· * ·)
    · push_cast; rfl
    · apply congrArg Complex.exp; push_cast; ring_nf; rw [I_sq]; ring
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    push_cast
    ring_nf
    rw [I_sq]
    ring

theorem fCM2_I_mul_eq_ofReal_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ fCM2 (ofComplex (I*t)) = (r:ℂ) := by
  rcases le_or_gt (1/8 : ℝ) t with h|h
  · exact fCM2_imag_large h
  have hi : 1 / 8 ≤ 1 / (64 * t) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  obtain ⟨r,hrpos,hr⟩ := fCM2_imag_large hi
  have hfr := fCM2_fricke (ofComplex (I*t))
  have him : 0 < (I * (t:ℂ)).im := by simpa using ht
  rw [ofComplex_apply_of_im_pos him] at hfr
  have he : -1 / (64 * (I * (t:ℂ))) = I * ((1 / (64 * t) : ℝ) : ℂ) := by
    push_cast
    have htne : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp [htne,I_ne_zero]
    rw [I_sq]
  have hs : -64 * (I * (t:ℂ)) ^ 2 = ((64 * t ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [he,hr,hs] at hfr
  refine ⟨r / (64 * t ^ 2),div_pos hrpos (by positivity),?_⟩
  have hne : ((64 * t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_div,hfr,mul_div_cancel_left₀ _ hne,ofComplex_apply_of_im_pos him]

private lemma completed_ne_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2)
    (hf : ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧ f (ofComplex (I*t)) = (r:ℂ)) :
    ModularForm.Λ (by norm_num : (0:ℤ) < 2) f 1 ≠ 0 := by
  let F := fun t : ℝ => f (ofComplex (I*t))
  have hi : IntegrableOn F (Set.Ioi 0) := Farey.cusp_integrable f
  have hp (t : ℝ) (ht : t ∈ Set.Ioi (0:ℝ)) : 0 < (F t).re := by
    obtain ⟨r,hr,h⟩ := hf t ht
    simpa [F,h] using hr
  have hpos : 0 < ∫ t in Set.Ioi (0:ℝ), (F t).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hp t ht).le)
      (Complex.reCLM.integrable_comp hi)]
    have hs : Function.support (fun t : ℝ => (F t).re) ∩ Set.Ioi 0 = Set.Ioi 0 := by
      exact Set.inter_eq_self_of_subset_right fun t ht => (hp t ht).ne'
    rw [hs,Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hh : (∫ t in Set.Ioi (0:ℝ), F t).re = ∫ t in Set.Ioi (0:ℝ), (F t).re :=
    (Complex.reCLM.integral_comp_comm hi).symm
  rw [← hh] at hpos
  rw [CuspForm.Λ_eq_mellin]
  have he : mellin F 1 = ∫ t in Set.Ioi (0:ℝ), F t := by simp [mellin]
  rw [show mellin (fun t : ℝ => f (ofComplex (I*t))) 1 = _ from he]
  intro hz
  rw [hz,Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

lemma fCongruentOdd_one_apply (τ : ℍ) : fCongruentOdd 1 τ = fCM τ := by
  have h := hasSum_twistCuspForm_qExpansion fCM squarefree_one odd_one hasSum_fCM_qExpansion τ
  simp only [jacobiSym.one_right,one_mul] at h
  exact h.unique (hasSum_fCM_qExpansion τ)

lemma fCongruentEven_one_apply (τ : ℍ) : fCongruentEven 1 τ = fCM2 τ := by
  have h := hasSum_twistCuspForm_qExpansion fCM2 squarefree_one odd_one hasSum_fCM2_qExpansion τ
  simp only [jacobiSym.one_right,one_mul] at h
  exact h.unique (hasSum_fCM2_qExpansion τ)

theorem completed_odd_one_ne_zero :
    ModularForm.Λ (by norm_num : (0:ℤ) < 2) (fCongruentOdd 1) 1 ≠ 0 := by
  apply completed_ne_zero
  intro t ht
  rw [fCongruentOdd_one_apply]
  exact fCM_I_mul_eq_ofReal_pos ht

theorem completed_even_one_ne_zero :
    ModularForm.Λ (by norm_num : (0:ℤ) < 2) (fCongruentEven 1) 1 ≠ 0 := by
  apply completed_ne_zero
  intro t ht
  rw [fCongruentEven_one_apply]
  exact fCM2_I_mul_eq_ofReal_pos ht

end Conjectures.MathEncyclopedia.TunnellConverseOdd
