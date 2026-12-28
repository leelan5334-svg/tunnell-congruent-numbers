import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspPrimitive

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Weight two is precisely what makes composition of a primitive agree
with the slash operation, up to an additive constant. In particular
the translated primitive has a limit at the cusp infinity.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

open scoped Pointwise

namespace Farey

noncomputable def moved (P : ℂ → ℂ) (g : GL (Fin 2) ℝ) (z : ℂ) :=
  P ((g • ofComplex z : ℍ):ℂ)

@[simp] lemma moved_coe (P : ℂ → ℂ) (g : GL (Fin 2) ℝ) (τ : ℍ) :
    moved P g τ = P ((g • τ : ℍ):ℂ) := by rw [moved,ofComplex_apply]

lemma primitive_constant {F G : ℂ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasDerivAt F (f τ) (τ:ℂ))
    (hG : ∀ τ : ℍ, HasDerivAt G (f τ) (τ:ℂ)) :
    ∃ C : ℂ, ∀ τ : ℍ, F τ - G τ = C := by
  have h (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
      HasDerivAt (fun w => F w - G w) 0 z := by
    have hh := (hF ⟨z,hz⟩).sub (hG ⟨z,hz⟩)
    rw [sub_self] at hh
    exact hh
  refine ⟨F (UpperHalfPlane.I:ℂ) - G (UpperHalfPlane.I:ℂ),fun τ => ?_⟩
  have hconn : IsPreconnected upperHalfPlaneSet := by
    rw [← UpperHalfPlane.range_coe]
    exact isPreconnected_range UpperHalfPlane.continuous_coe
  exact isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero hconn
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) τ.im_pos UpperHalfPlane.I.im_pos

set_option maxHeartbeats 700000 in
lemma CuspPrimitive.moved_deriv {P : ℂ → ℂ} {f : ℍ → ℂ} (hP : CuspPrimitive f P)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (τ : ℍ) :
    HasDerivAt (moved P g) ((f ∣[(2:ℤ)] g) τ) (τ:ℂ) := by
  have hd := (hasStrictDerivAt_smul hg τ).hasDerivAt
  have hh : HasDerivAt P (f (g • τ)) ((g • ofComplex (τ:ℂ) : ℍ):ℂ) := by
    rw [ofComplex_apply]
    exact hP.deriv _
  have he : HasDerivAt (moved P g) (f (g • τ) * ((g.val.det:ℂ) / denom g τ ^ 2)) (τ:ℂ) :=
    hh.comp (τ:ℂ) hd
  rw [ModularForm.slash_def]
  dsimp only
  have hg' : 0 < g.det.val := hg
  rw [sigma_of_det_pos hg',abs_of_pos hg']
  rw [show (2:ℤ)-1 = 1 by decide,zpow_one,zpow_neg (α := ℂ),
    show (denom g τ) ^ (2:ℤ) = (denom g τ) ^ (2:ℕ) by simp]
  rw [mul_assoc,← div_eq_mul_inv]
  exact he

lemma mapGL_conj_arithmetic {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (g : SL(2,ℤ)) :
    (ConjAct.toConjAct (g : GL (Fin 2) ℝ)⁻¹ • Γ).IsArithmetic := by
  have h : GeneralLinearGroup.map (Rat.castHom ℝ) (g : GL (Fin 2) ℚ) =
      (g : GL (Fin 2) ℝ) := by
    ext i j
    simp
  have hh := Subgroup.IsArithmetic.conj Γ ((g : GL (Fin 2) ℚ)⁻¹)
  rw [map_inv,h] at hh
  exact hh

lemma CuspPrimitive.translate_limit {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {f : CuspForm Γ 2} {P : ℂ → ℂ} (hP : CuspPrimitive f P) (g : SL(2,ℤ)) :
    ∃ C : ℂ, Tendsto (fun τ : ℍ => P (((g : GL (Fin 2) ℝ) • τ : ℍ):ℂ))
      atImInfty (𝓝 C) := by
  let Γ' := ConjAct.toConjAct (g : GL (Fin 2) ℝ)⁻¹ • Γ
  let : Γ'.IsArithmetic := mapGL_conj_arithmetic g
  let f' : CuspForm Γ' 2 := CuspForm.translate f (g : GL (Fin 2) ℝ)
  obtain ⟨Q,hQ,_⟩ := cuspPrimitive_exists f' (Subgroup.strictWidthInfty_pos Γ')
    (Subgroup.strictWidthInfty_mem_strictPeriods Γ')
  have hg : 0 < (g : GL (Fin 2) ℝ).val.det := by
    change 0 < (SpecialLinearGroup.mapGL ℝ g).det.val
    rw [mapGL_det_val]
    exact one_pos
  obtain ⟨C,hC⟩ := primitive_constant (hP.moved_deriv hg) hQ.deriv
  refine ⟨C,?_⟩
  have ht := hQ.vanish.const_add C
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with τ
  rw [← moved_coe P _ τ,← hC τ,sub_add_cancel]

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
