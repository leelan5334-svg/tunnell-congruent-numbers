import Conjectures.MathEncyclopedia.TunnellConverseOdd.ThetaModularity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The Weight-2 CM Cusp Forms `fCM ∈ S₂(Γ₀(32))` and `fCM2 ∈ S₂(Γ₀(64))`

We construct the two weight-2 CM cusp forms attached to the congruent number curves `E₁` and `E₂`:
- `fCM(τ) = ∑_{k, r ∈ ℤ} (4k + 1) (-1)^r q^{(4k + 1)² + 4r²} ∈ S₂(Γ₀(32))`
- `fCM2(τ) = ∑_{k, r ∈ ℤ} (4k + 1) q^{(4k + 1)² + 4r²} ∈ S₂(Γ₀(64))`

From the universal `SL(2, ℤ)` Igusa law (`igusaHolds_all`), we prove:
1. Holomorphicity and vanishing at all cusps for any `GL₂⁺(ℚ)` translate of `shThetaProd`.
2. Modularity of `fCM` on `Γ₀(32)` and `fCM2` on `Γ₀(64)`.
3. Exact `q`-expansions `cmCoeff` and `cmCoeff2`.
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

lemma cexp_two_pi_I_int' (m : ℤ) : cexp (2 * π * I * m) = 1 := by
  rw [mul_comm (2 * π * I) (m : ℂ)]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma mapGL_val_apply (M : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ M).val i j = (M i j : ℝ) := rfl

lemma mapGL_det_val (M : SL(2, ℤ)) :
    (Matrix.SpecialLinearGroup.mapGL ℝ M).det.val = 1 := by
  change (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M).1.det = 1
  exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M).2

lemma sigma_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : ℂ) :
    UpperHalfPlane.σ g z = z := by
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hg
  simp [UpperHalfPlane.σ, hg']

lemma re_two_pi_I_mul_real (c : ℝ) (τ : ℂ) :
    (2 * (π : ℂ) * I * (c : ℂ) * τ).re = -2 * π * c * τ.im := by
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma re_pi_I_mul_real (c : ℝ) (τ : ℂ) :
    ((π : ℂ) * I * (c : ℂ) * τ).re = -π * c * τ.im := by
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-! ### Summability, holomorphicity, and cusp decay of `shTheta` and `shThetaDeriv` -/

lemma summable_abs_shift_pow_mul_exp (a : ℝ) (k : ℕ) {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ => |(n : ℝ) + a| ^ k * Real.exp (-π * ((n : ℝ) + a) ^ 2 * T)) := by
  have h1 : Summable (fun n : ℤ => (|(n : ℝ)| + |a|) ^ k *
      Real.exp (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|))) := by
    have hbase : ∀ j : ℕ, Summable (fun n : ℤ => |(n : ℝ)| ^ j *
        Real.exp (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|))) := fun j => by
      have hs := summable_pow_mul_jacobiTheta₂_term_bound (|a| * T) (half_pos hT) j
      simpa [mul_comm, mul_left_comm, mul_assoc] using hs
    have hbin : (fun n : ℤ => (|(n : ℝ)| + |a|) ^ k *
        Real.exp (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|))) =
        fun n : ℤ => ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * |a| ^ (k - j)) *
          (|(n : ℝ)| ^ j * Real.exp (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|))) := by
      ext n
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hbin]
    exact summable_sum fun j _ => (hbase j).mul_left _
  have hdom : Summable (fun n : ℤ => Real.exp (π * T * a ^ 2) *
      ((|(n : ℝ)| + |a|) ^ k *
        Real.exp (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|)))) :=
    h1.mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have habs : |(n : ℝ) + a| ^ k ≤ (|(n : ℝ)| + |a|) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k
  have hsq : -π * ((n : ℝ) + a) ^ 2 * T ≤
      π * T * a ^ 2 + (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|)) := by
    have hna : -((n : ℝ) * a) ≤ |(n : ℝ)| * |a| := by
      rw [← abs_mul]; exact neg_le_abs _
    have hpiT : 0 < π * T := mul_pos Real.pi_pos hT
    have hdiff : π * T * a ^ 2 + (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|)) -
        (-π * ((n : ℝ) + a) ^ 2 * T) =
        (π * T) * ((n : ℝ) ^ 2 / 2 + 2 * a ^ 2 + 2 * (|(n : ℝ)| * |a| + (n : ℝ) * a)) := by ring
    have hnn : 0 ≤ (n : ℝ) ^ 2 / 2 + 2 * a ^ 2 + 2 * (|(n : ℝ)| * |a| + (n : ℝ) * a) := by
      nlinarith [sq_nonneg (n : ℝ), sq_nonneg a, hna]
    nlinarith [mul_nonneg hpiT.le hnn]
  calc |(n : ℝ) + a| ^ k * Real.exp (-π * ((n : ℝ) + a) ^ 2 * T)
      ≤ (|(n : ℝ)| + |a|) ^ k *
        Real.exp (π * T * a ^ 2 + (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|))) :=
        mul_le_mul habs (Real.exp_le_exp.mpr hsq) (Real.exp_nonneg _) (by positivity)
    _ = Real.exp (π * T * a ^ 2) * ((|(n : ℝ)| + |a|) ^ k *
        Real.exp (-π * (T / 2 * (n : ℝ) ^ 2 - 2 * (|a| * T) * |(n : ℝ)|))) := by
        rw [Real.exp_add]; ring

lemma norm_shThetaTerm_eq (a b : ℝ) (τ : ℂ) (n : ℤ) :
    ‖shThetaTerm a b τ n‖ = Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by
  unfold shThetaTerm
  rw [Complex.norm_exp]
  congr 1
  have h1 : ((n : ℂ) + (a : ℂ)) ^ 2 = ((((n : ℝ) + a) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : 2 * (π : ℂ) * I * ((n : ℂ) + (a : ℂ)) * (b : ℂ) =
      (2 * π * ((n : ℝ) + a) * b : ℝ) * I := by push_cast; ring
  rw [add_re, h1, h2, re_pi_I_mul_real]
  simp only [mul_re, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma norm_shThetaDerivTerm_eq (a b : ℝ) (τ : ℂ) (n : ℤ) :
    ‖shThetaDerivTerm a b τ n‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by
  unfold shThetaDerivTerm
  rw [norm_mul, norm_shThetaTerm_eq]
  congr 1
  rw [show (n : ℂ) + (a : ℂ) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs]

private lemma isPreconnected_im_gt (T : ℝ) : IsPreconnected {z : ℂ | T < z.im} := by
  have hconv : Convex ℝ {z : ℂ | T < z.im} := by
    intro x hx y hy c d hc hd hcd
    change T < (c • x + d • y).im
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hx' : T < x.im := hx
    have hy' : T < y.im := hy
    by_cases hc0 : c = 0
    · have hd1 : d = 1 := by linarith
      rw [hc0, hd1]; linarith
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have h1 : c * T < c * x.im := mul_lt_mul_of_pos_left hx' hcpos
      have h2 : d * T ≤ d * y.im := mul_le_mul_of_nonneg_left hy'.le hd
      have hT : c * T + d * T = T := by rw [← add_mul, hcd, one_mul]
      linarith
  exact hconv.isPreconnected

lemma differentiableAt_shTheta (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (shTheta a b) τ := by
  obtain ⟨T, hTpos, hTlt⟩ := exists_between hτ
  let U : Set ℂ := {z : ℂ | T < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let g : ℤ → ℂ → ℂ := fun n z => shThetaTerm a b z n
  let g' : ℤ → ℂ → ℂ := fun n z => (π * I * ((n : ℂ) + a) ^ 2) * shThetaTerm a b z n
  let u : ℤ → ℝ := fun n => π * |(n : ℝ) + a| ^ 2 * Real.exp (-π * ((n : ℝ) + a) ^ 2 * T)
  have hu : Summable u := by
    have := (summable_abs_shift_pow_mul_exp a 2 hTpos).mul_left π
    simpa [u, mul_assoc] using this
  have hg : ∀ n z, z ∈ U → HasDerivAt (g n) (g' n z) z := by
    intro n z _
    have hexp : HasDerivAt (fun w : ℂ =>
        π * I * ((n : ℂ) + a) ^ 2 * w + 2 * π * I * ((n : ℂ) + a) * b)
        (π * I * ((n : ℂ) + a) ^ 2) z := by
      simpa using ((hasDerivAt_id z).const_mul (π * I * ((n : ℂ) + a) ^ 2)).add_const
        (2 * π * I * ((n : ℂ) + a) * b)
    have hcexp := hexp.cexp
    have hder : cexp (π * I * ((n : ℂ) + a) ^ 2 * z + 2 * π * I * ((n : ℂ) + a) * b) *
        (π * I * ((n : ℂ) + a) ^ 2) = g' n z := by
      dsimp only [g', shThetaTerm]; ring
    rw [hder] at hcexp
    exact hcexp
  have hg' : ∀ n z, z ∈ U → ‖g' n z‖ ≤ u n := by
    intro n z hz
    have hzT : T < z.im := hz
    unfold g' u
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow,
      show (n : ℂ) + (a : ℂ) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, norm_shThetaTerm_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : 0 ≤ π * ((n : ℝ) + a) ^ 2 := by positivity
    nlinarith
  have hg0 : Summable (fun n => g n τ) := by
    refine Summable.of_norm_bounded (g := fun n => |(n : ℝ) + a| ^ 0 *
        Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im))
      (summable_abs_shift_pow_mul_exp a 0 hτ) fun n => ?_
    simp [g, norm_shThetaTerm_eq]
  have hd : HasDerivAt (fun z => ∑' n, g n z) (∑' n, g' n τ) τ :=
    hasDerivAt_tsum_of_isPreconnected hu hUo (isPreconnected_im_gt T) hg hg' hTlt hg0 hTlt
  have heq : (fun z => ∑' n, g n z) =ᶠ[𝓝 τ] shTheta a b := by
    filter_upwards [hUo.mem_nhds hTlt] with z hz
    exact (shTheta_eq_tsum a b (lt_trans hTpos hz)).symm
  exact (hd.congr_of_eventuallyEq heq.symm).differentiableAt

lemma differentiableAt_shThetaDeriv (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (shThetaDeriv a b) τ := by
  obtain ⟨T, hTpos, hTlt⟩ := exists_between hτ
  let U : Set ℂ := {z : ℂ | T < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let g : ℤ → ℂ → ℂ := fun n z => shThetaDerivTerm a b z n
  let g' : ℤ → ℂ → ℂ := fun n z => (π * I * ((n : ℂ) + a) ^ 3) * shThetaTerm a b z n
  let u : ℤ → ℝ := fun n => π * |(n : ℝ) + a| ^ 3 * Real.exp (-π * ((n : ℝ) + a) ^ 2 * T)
  have hu : Summable u := by
    have := (summable_abs_shift_pow_mul_exp a 3 hTpos).mul_left π
    simpa [u, mul_assoc] using this
  have hg : ∀ n z, z ∈ U → HasDerivAt (g n) (g' n z) z := by
    intro n z _
    have hexp : HasDerivAt (fun w : ℂ =>
        π * I * ((n : ℂ) + a) ^ 2 * w + 2 * π * I * ((n : ℂ) + a) * b)
        (π * I * ((n : ℂ) + a) ^ 2) z := by
      simpa using ((hasDerivAt_id z).const_mul (π * I * ((n : ℂ) + a) ^ 2)).add_const
        (2 * π * I * ((n : ℂ) + a) * b)
    have hcexp := hexp.cexp.const_mul ((n : ℂ) + a)
    have hder : ((n : ℂ) + a) * (cexp (π * I * ((n : ℂ) + a) ^ 2 * z +
        2 * π * I * ((n : ℂ) + a) * b) * (π * I * ((n : ℂ) + a) ^ 2)) = g' n z := by
      dsimp only [g', shThetaTerm]; ring
    rw [hder] at hcexp
    exact hcexp
  have hg' : ∀ n z, z ∈ U → ‖g' n z‖ ≤ u n := by
    intro n z hz
    have hzT : T < z.im := hz
    unfold g' u
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow,
      show (n : ℂ) + (a : ℂ) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, norm_shThetaTerm_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : 0 ≤ π * ((n : ℝ) + a) ^ 2 := by positivity
    nlinarith
  have hg0 : Summable (fun n => g n τ) := by
    refine Summable.of_norm_bounded (g := fun n => |(n : ℝ) + a| ^ 1 *
        Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im))
      (summable_abs_shift_pow_mul_exp a 1 hτ) fun n => ?_
    simp [g, norm_shThetaDerivTerm_eq]
  have hd : HasDerivAt (fun z => ∑' n, g n z) (∑' n, g' n τ) τ :=
    hasDerivAt_tsum_of_isPreconnected hu hUo (isPreconnected_im_gt T) hg hg' hTlt hg0 hTlt
  have heq : (fun z => ∑' n, g n z) =ᶠ[𝓝 τ] shThetaDeriv a b := by
    filter_upwards [hUo.mem_nhds hTlt] with z hz
    exact (shThetaDeriv_eq_tsum a b (lt_trans hTpos hz)).symm
  exact (hd.congr_of_eventuallyEq heq.symm).differentiableAt

lemma mdifferentiable_shThetaProd (a b c d : ℝ) : MDiff (shThetaProd a b c d) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w => shThetaDeriv a b w * shTheta c d w) z :=
    (differentiableAt_shThetaDeriv a b hz).mul (differentiableAt_shTheta c d hz)
  have heq : (shThetaProd a b c d ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z]
      (fun w => shThetaDeriv a b w * shTheta c d w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    simp [shThetaProd, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (h1.congr_of_eventuallyEq heq).differentiableWithinAt

lemma isBoundedAtImInfty_shTheta (a b : ℝ) :
    UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ => shTheta a b τ) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨∑' n : ℤ, Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1), 1, fun τ hτ => ?_⟩
  rw [shTheta_eq_tsum a b τ.2]
  have hsum : Summable (fun n : ℤ => Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by
    simpa using summable_abs_shift_pow_mul_exp a 0 one_pos
  have hle : ∀ n : ℤ, ‖shThetaTerm a b (τ : ℂ) n‖ ≤ Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1) := by
    intro n
    rw [norm_shThetaTerm_eq, UpperHalfPlane.coe_im]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ π * ((n : ℝ) + a) ^ 2 := by positivity
    nlinarith [hτ]
  have hsn : Summable (fun n : ℤ => ‖shThetaTerm a b (τ : ℂ) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  exact (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hle hsn hsum)

private lemma exists_pos_dist_int (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, (n : ℝ) + a ≠ 0 → δ ≤ |(n : ℝ) + a| := by
  by_cases h : ∃ m : ℤ, (m : ℝ) + a = 0
  · obtain ⟨m, hm⟩ := h
    refine ⟨1, one_pos, fun n hn => ?_⟩
    have hne : n ≠ m := by rintro rfl; exact hn hm
    have h1 : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |n - m| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast this
    have heq : (n : ℝ) + a = ((n - m : ℤ) : ℝ) := by push_cast; linarith
    rw [heq]; exact h1
  · push Not at h
    let k : ℤ := ⌊a⌋
    have hlt : (k : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (by
      intro heq; exact h (-k) (by push_cast; linarith))
    have hgt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
    let δ : ℝ := min (a - k) ((k : ℝ) + 1 - a)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ, fun n _ => ?_⟩
    rcases le_or_gt n (-k - 1) with hle | hge
    · have hle' : (n : ℝ) ≤ -(k : ℝ) - 1 := by exact_mod_cast hle
      calc δ ≤ (k : ℝ) + 1 - a := min_le_right _ _
        _ ≤ -((n : ℝ) + a) := by linarith
        _ ≤ |(n : ℝ) + a| := neg_le_abs _
    · have hge' : -(k : ℝ) ≤ (n : ℝ) := by
        have : -k ≤ n := by omega
        exact_mod_cast this
      calc δ ≤ a - (k : ℝ) := min_le_left _ _
        _ ≤ (n : ℝ) + a := by linarith
        _ ≤ |(n : ℝ) + a| := le_abs_self _

lemma isZeroAtImInfty_shThetaDeriv (a b : ℝ) :
    UpperHalfPlane.IsZeroAtImInfty (fun τ : ℍ => shThetaDeriv a b τ) := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_dist_int a
  have hsum1 : Summable (fun n : ℤ => |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by
    simpa using summable_abs_shift_pow_mul_exp a 1 one_pos
  let C : ℝ := ∑' n : ℤ, |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)
  have hbound : ∀ τ : ℍ, 1 ≤ τ.im →
      ‖shThetaDeriv a b τ‖ ≤ Real.exp (-π * δ ^ 2 * (τ.im - 1)) * C := by
    intro τ hτ
    rw [shThetaDeriv_eq_tsum a b τ.2]
    have hterm : ∀ n : ℤ, ‖shThetaDerivTerm a b (τ : ℂ) n‖ ≤
        Real.exp (-π * δ ^ 2 * (τ.im - 1)) *
          (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by
      intro n
      rw [norm_shThetaDerivTerm_eq, UpperHalfPlane.coe_im]
      by_cases h0 : (n : ℝ) + a = 0
      · simp [h0]
      · have hδn : δ ≤ |(n : ℝ) + a| := hδ n h0
        have hsq : δ ^ 2 ≤ ((n : ℝ) + a) ^ 2 := by
          rw [← sq_abs ((n : ℝ) + a)]
          exact pow_le_pow_left₀ hδpos.le hδn 2
        have hexp_le : -π * ((n : ℝ) + a) ^ 2 * τ.im ≤
            -π * δ ^ 2 * (τ.im - 1) + (-π * ((n : ℝ) + a) ^ 2 * 1) := by
          have hpi : 0 < π := Real.pi_pos
          have hsub : 0 ≤ (τ.im - 1) := by linarith
          have hprod : 0 ≤ π * (τ.im - 1) := mul_nonneg hpi.le hsub
          nlinarith
        calc |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im)
            ≤ |(n : ℝ) + a| * Real.exp (-π * δ ^ 2 * (τ.im - 1) +
                (-π * ((n : ℝ) + a) ^ 2 * 1)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (abs_nonneg _)
          _ = Real.exp (-π * δ ^ 2 * (τ.im - 1)) *
                (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by
              rw [Real.exp_add]; ring
    have hsum_rhs := hsum1.mul_left (Real.exp (-π * δ ^ 2 * (τ.im - 1)))
    have hsum_lhs : Summable (fun n : ℤ => ‖shThetaDerivTerm a b (τ : ℂ) n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_rhs
    calc ‖∑' n : ℤ, shThetaDerivTerm a b (τ : ℂ) n‖
        ≤ ∑' n : ℤ, ‖shThetaDerivTerm a b (τ : ℂ) n‖ := norm_tsum_le_tsum_norm hsum_lhs
      _ ≤ ∑' n : ℤ, Real.exp (-π * δ ^ 2 * (τ.im - 1)) *
            (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) :=
          Summable.tsum_le_tsum hterm hsum_lhs hsum_rhs
      _ = Real.exp (-π * δ ^ 2 * (τ.im - 1)) * C := tsum_mul_left
  rw [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun τ : ℍ => Real.exp (-π * δ ^ 2 * (τ.im - 1)) * C) ?_ ?_
  · rw [UpperHalfPlane.atImInfty, Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy τ hτ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound τ (by linarith)
  · have hpos : 0 < π * δ ^ 2 := by positivity
    have ht1 : Tendsto (fun τ : ℍ => -π * δ ^ 2 * (τ.im - 1)) UpperHalfPlane.atImInfty atBot := by
      have him : Tendsto (fun τ : ℍ => τ.im) UpperHalfPlane.atImInfty atTop :=
        tendsto_comap
      have hsub : Tendsto (fun τ : ℍ => τ.im - 1) UpperHalfPlane.atImInfty atTop :=
        him.atTop_add tendsto_const_nhds
      have hneg : (-π * δ ^ 2) < 0 := by linarith
      exact Filter.Tendsto.const_mul_atTop_of_neg hneg hsub
    simpa using (Real.tendsto_exp_atBot.comp ht1).mul_const C

lemma isZeroAtImInfty_shThetaProd (a b c d : ℝ) :
    UpperHalfPlane.IsZeroAtImInfty (shThetaProd a b c d) := by
  have h1 := isZeroAtImInfty_shThetaDeriv a b
  have h2 := isBoundedAtImInfty_shTheta c d
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at h2
  obtain ⟨M, A, hM⟩ := h2
  rw [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
  refine squeeze_zero_norm' (a := fun τ : ℍ => ‖shThetaDeriv a b τ‖ * max M 0) ?_
    (by simpa using h1.mul_const (max M 0))
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop A] with y hy τ hτ
  rw [Real.norm_of_nonneg (norm_nonneg _), shThetaProd, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM τ (by linarith)).trans (le_max_left M 0)) (norm_nonneg _)

/-! ### Rational Iwasawa factorization `A = M · U` and cusp vanishing at all cusps -/

lemma exists_SL2Z_mul_upperTriangular (A : GL (Fin 2) ℝ)
    (p r : ℤ) (c : ℝ) (_hc : c ≠ 0) (hp : A 0 0 = c * p) (hr : A 1 0 = c * r) :
    ∃ (M : SL(2, ℤ)) (U : GL (Fin 2) ℝ),
      A = Matrix.SpecialLinearGroup.mapGL ℝ M * U ∧ U 1 0 = 0 := by
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    push Not at h
    have h00 : A 0 0 = 0 := by rw [hp, h.1, Int.cast_zero, mul_zero]
    have h10 : A 1 0 = 0 := by rw [hr, h.2, Int.cast_zero, mul_zero]
    have hdet : A.val.det = 0 := by rw [Matrix.det_fin_two, h00, h10]; ring
    exact A.det_ne_zero (by simpa using hdet)
  let g : ℤ := (Int.gcd p r : ℤ)
  have hgp : g ∣ p := Int.gcd_dvd_left p r
  have hgr : g ∣ r := Int.gcd_dvd_right p r
  let p' : ℤ := p / g
  let r' : ℤ := r / g
  have hp'g : g * p' = p := Int.mul_ediv_cancel' hgp
  have hr'g : g * r' = r := Int.mul_ediv_cancel' hgr
  have hcop : IsCoprime p' r' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : Int.gcd (g * p') (g * r') = g.natAbs * Int.gcd p' r' := by
      simpa using Int.gcd_mul_left g p' r'
    rw [hp'g, hr'g] at h1
    have hgn : g.natAbs = Int.gcd p r := by simp [g]
    have hpos : 0 < Int.gcd p r := Int.gcd_pos_iff.mpr hpr
    rw [hgn] at h1
    nlinarith
  obtain ⟨y, x, hbez⟩ := hcop
  let M : SL(2, ℤ) := ⟨!![p', -x; r', y], by rw [Matrix.det_fin_two]; simp; linarith⟩
  let U : GL (Fin 2) ℝ := (Matrix.SpecialLinearGroup.mapGL ℝ M)⁻¹ * A
  refine ⟨M, U, by simp [U], ?_⟩
  have hMinv : ((Matrix.SpecialLinearGroup.mapGL ℝ M)⁻¹ : GL (Fin 2) ℝ).val =
      !![(y : ℝ), (x : ℝ); -(r' : ℝ), (p' : ℝ)] := by
    have hbezR : (y : ℝ) * (p' : ℝ) + (x : ℝ) * (r' : ℝ) = 1 := by exact_mod_cast hbez
    have hmul : (!![(y : ℝ), (x : ℝ); -(r' : ℝ), (p' : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.mapGL ℝ M).val = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; simp [M]; linarith)
    have hdet1 : Matrix.det (!![(y : ℝ), (x : ℝ); -(r' : ℝ), (p' : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
      rw [Matrix.det_fin_two]; simp; linarith
    let N : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet1
    have hNM : N * Matrix.SpecialLinearGroup.mapGL ℝ M = 1 := by
      ext i j; exact congr_fun (congr_fun hmul i) j
    have : N = (Matrix.SpecialLinearGroup.mapGL ℝ M)⁻¹ := eq_inv_of_mul_eq_one_left hNM
    rw [← this]; rfl
  change ((Matrix.SpecialLinearGroup.mapGL ℝ M)⁻¹.val * A.val) 1 0 = 0
  rw [hMinv, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    hp, hr]
  have hp'R : (g : ℝ) * (p' : ℝ) = (p : ℝ) := by exact_mod_cast hp'g
  have hr'R : (g : ℝ) * (r' : ℝ) = (r : ℝ) := by exact_mod_cast hr'g
  rw [← hp'R, ← hr'R]
  ring

lemma isZeroAtImInfty_shThetaProd_slash_of_rat (a b c d : ℝ) (A : GL (Fin 2) ℝ)
    (hdet : 0 < A.det.val)
    (p r : ℤ) (s : ℝ) (hs : s ≠ 0) (hp : A 0 0 = s * p) (hr : A 1 0 = s * r) :
    UpperHalfPlane.IsZeroAtImInfty ((shThetaProd a b c d) ∣[(2 : ℤ)] A) := by
  obtain ⟨M, U, hA, hU⟩ := exists_SL2Z_mul_upperTriangular A p r s hs hp hr
  have hUdet : 0 < U.det.val := by
    have hd : A.det.val = (Matrix.SpecialLinearGroup.mapGL ℝ M).det.val * U.det.val := by
      rw [hA, map_mul, Units.val_mul]
    rw [mapGL_det_val, one_mul] at hd
    linarith
  rw [hA, SlashAction.slash_mul]
  have hM : (shThetaProd a b c d) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ M =
      (I ^ (chi4SL M).val * cexp (π * I * ((igusaPsi M a b : ℂ) + igusaPsi M c d))) •
        shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
          (igusaAct M c d).1 (igusaAct M c d).2 := by
    ext τ
    change ((shThetaProd a b c d) ∣[(2 : ℤ)] M) τ = _
    rw [igusaHolds_all M a b c d]
    simp [mul_assoc]
  rw [hM, ModularForm.smul_slash, sigma_of_det_pos hUdet]
  set α : ℂ := I ^ (chi4SL M).val * cexp (π * I * ((igusaPsi M a b : ℂ) + igusaPsi M c d))
  have hz := (isZeroAtImInfty_shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
    (igusaAct M c d).1 (igusaAct M c d).2).slash (2 : ℤ) hU
  change Tendsto (fun τ : ℍ => α * ((shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
    (igusaAct M c d).1 (igusaAct M c d).2) ∣[(2 : ℤ)] U) τ) UpperHalfPlane.atImInfty (𝓝 0)
  simpa using hz.const_mul α

/-! ### Diagonal scaling matrix `diagGL` and basic `θ`-combinations -/

/-- Diagonal positive-determinant matrix `diag(N, 1) ∈ GL₂(ℝ)`. -/
noncomputable def diagGL (N : ℕ) (hN : 0 < N) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(N : ℝ), 0; 0, 1] (by
    rw [Matrix.det_fin_two]; simp; positivity)

lemma diagGL_det (N : ℕ) (hN : 0 < N) : ((diagGL N hN).det : ℝ) = (N : ℝ) := by
  simp [diagGL, Matrix.det_fin_two]

lemma diagGL_smul (N : ℕ) (hN : 0 < N) (τ : ℍ) :
    ((diagGL N hN • τ : ℍ) : ℂ) = (N : ℂ) * (τ : ℂ) := by
  have hdet : 0 < (diagGL N hN).det.val := by rw [diagGL_det]; exact_mod_cast hN
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [diagGL, UpperHalfPlane.num, UpperHalfPlane.denom]

lemma slash_diagGL (f : ℍ → ℂ) (N : ℕ) (hN : 0 < N) (τ : ℍ) :
    (f ∣[(2 : ℤ)] diagGL N hN) τ = (N : ℂ) * f (diagGL N hN • τ) := by
  rw [ModularForm.slash_apply]
  have hdet : ((diagGL N hN).det : ℝ) = (N : ℝ) := diagGL_det N hN
  have hdet_pos : 0 < (diagGL N hN).det.val := by rw [hdet]; exact_mod_cast hN
  have hden : UpperHalfPlane.denom (diagGL N hN) τ = 1 := by
    simp [UpperHalfPlane.denom, diagGL]
  rw [sigma_of_det_pos hdet_pos, hdet, hden, abs_of_nonneg (Nat.cast_nonneg N)]
  simp [mul_comm]

/-- Weight-2 theta difference `ϑ'_{1/4,0} (ϑ_{0,0} - ϑ_{1/2,0})`. -/
noncomputable def thetaF (τ : ℍ) : ℂ :=
  shThetaProd (1 / 4) 0 0 0 τ - shThetaProd (1 / 4) 0 (1 / 2) 0 τ

/-- Weight-2 theta sum `ϑ'_{1/4,0} (ϑ_{0,0} + ϑ_{1/2,0})`. -/
noncomputable def thetaF2 (τ : ℍ) : ℂ :=
  shThetaProd (1 / 4) 0 0 0 τ + shThetaProd (1 / 4) 0 (1 / 2) 0 τ

/-! ### Exact `SL(2, ℤ)` action on `thetaF` and `thetaF2` when `32 ∣ M 0 1` -/

private lemma chi4_of_q_zero (p r s : ZMod 4) (hp : p.val % 2 = 1) :
    chi4 p 0 r s = p - 1 := by
  unfold chi4
  have hne : p.val % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  split_ifs <;> ring

private lemma I_pow_odd_zmod4 (p : ℤ) (hp : Odd p) :
    I ^ ((p : ZMod 4) - 1).val = if p % 4 = 1 then (1 : ℂ) else -1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hp; omega
  rcases hmod with h1 | h3
  · have hz : (p : ZMod 4) = 1 := by
      have : p = 4 * (p / 4) + 1 := by omega
      conv_lhs => rw [this]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      rw [h4]; ring
    simp [h1, hz]
  · have hz : (p : ZMod 4) = 3 := by
      have : p = 4 * (p / 4) + 3 := by omega
      conv_lhs => rw [this]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      rw [h4]; ring
    have hne : p % 4 ≠ 1 := by omega
    simp only [hne, ↓reduceIte, hz]
    change I ^ 2 = -1
    exact I_sq

private lemma shThetaDeriv_quarter_shift (p r k : ℤ) (hp : Odd p) (hk : 8 ∣ k) {τ : ℂ}
    (hτ : 0 < τ.im) :
    shThetaDeriv ((p : ℝ) / 4 + (p : ℝ) * r / 2) (k : ℝ) τ =
      (if p % 4 = 1 then (1 : ℂ) else -1) * (if Even r then (1 : ℂ) else -1) *
        shThetaDeriv (1 / 4) 0 τ := by
  obtain ⟨k0, rfl⟩ := hk
  have hval : ∃ (ε : ℤ) (m : ℤ), (ε = 1 ∨ ε = -1) ∧
      ((p : ℝ) / 4 + (p : ℝ) * r / 2) = (ε : ℝ) / 4 + (m : ℝ) ∧
      (ε : ℂ) = (if p % 4 = 1 then (1 : ℂ) else -1) * (if Even r then (1 : ℂ) else -1) := by
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨t, rfl⟩ := hp; omega
    rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hrE : Even (t + t) := ⟨t, rfl⟩
      rcases hmod with h1 | h3
      · refine ⟨1, p / 4 + p * t, Or.inl rfl, ?_, ?_⟩
        · have hp4 : p = 4 * (p / 4) + 1 := by omega
          have hpR : (p : ℝ) = 4 * ((p / 4 : ℤ) : ℝ) + 1 := by exact_mod_cast hp4
          push_cast; linarith
        · simp [h1, hrE]
      · refine ⟨-1, p / 4 + 1 + p * t, Or.inr rfl, ?_, ?_⟩
        · have hp4 : p = 4 * (p / 4) + 3 := by omega
          have hpR : (p : ℝ) = 4 * ((p / 4 : ℤ) : ℝ) + 3 := by exact_mod_cast hp4
          push_cast; linarith
        · have hne : p % 4 ≠ 1 := by omega
          simp [hne, hrE]
    · have hrO : ¬ Even (2 * t + 1) := by rintro ⟨u, hu⟩; omega
      rcases hmod with h1 | h3
      · refine ⟨-1, p / 4 + 2 * (p / 4) + 1 + p * t, Or.inr rfl, ?_, ?_⟩
        · have hp4 : p = 4 * (p / 4) + 1 := by omega
          have hpR : (p : ℝ) = 4 * ((p / 4 : ℤ) : ℝ) + 1 := by exact_mod_cast hp4
          push_cast; linarith
        · simp [h1, hrO]
      · refine ⟨1, p / 4 + 2 * (p / 4) + 2 + p * t, Or.inl rfl, ?_, ?_⟩
        · have hp4 : p = 4 * (p / 4) + 3 := by omega
          have hpR : (p : ℝ) = 4 * ((p / 4 : ℤ) : ℝ) + 3 := by exact_mod_cast hp4
          push_cast; linarith
        · have hne : p % 4 ≠ 1 := by omega
          simp [hne, hrO]
  obtain ⟨ε, m, hε, hshift, hεeq⟩ := hval
  rw [hshift]
  have hadd := shThetaDeriv_add_int ((ε : ℝ) / 4) 0 m (8 * k0) hτ
  simp only [zero_add] at hadd
  rw [hadd]
  have hexp : cexp (2 * π * I * ↑((ε : ℝ) / 4) * ↑(8 * k0)) = 1 := by
    have : 2 * π * I * ↑((ε : ℝ) / 4) * ↑(8 * k0) = 2 * π * I * ((2 * ε * k0 : ℤ) : ℂ) := by
      push_cast; ring
    rw [this, cexp_two_pi_I_int']
  rw [hexp, one_mul, ← hεeq]
  rcases hε with rfl | rfl
  · simp
  · have hneg := shThetaDeriv_neg (1 / 4) 0 hτ
    simp only [neg_zero] at hneg
    rw [show ((-1 : ℤ) : ℝ) / 4 = -(1 / 4 : ℝ) by norm_num, hneg]
    simp

private lemma shTheta_half_shift (p r k : ℤ) (hp : Odd p) (hk : 2 ∣ k) {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta ((p : ℝ) * r / 2) (k : ℝ) τ =
      (if Even r then shTheta 0 0 τ else shTheta (1 / 2) 0 τ) ∧
    shTheta ((p : ℝ) / 2 + (p : ℝ) * r / 2) (k : ℝ) τ =
      (if Even r then shTheta (1 / 2) 0 τ else shTheta 0 0 τ) := by
  obtain ⟨k0, rfl⟩ := hk
  have hadd0 : ∀ m : ℤ, shTheta ((m : ℝ)) ((2 * k0 : ℤ) : ℝ) τ = shTheta 0 0 τ := fun m => by
    have h := shTheta_add_int 0 0 m (2 * k0) hτ
    rw [zero_add, zero_add, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h
    exact h
  have hadd1 : ∀ m : ℤ, shTheta ((1 / 2 : ℝ) + (m : ℝ)) ((2 * k0 : ℤ) : ℝ) τ = shTheta (1 / 2) 0 τ := fun m => by
    have h := shTheta_add_int (1 / 2) 0 m (2 * k0) hτ
    have hexp : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) * ((2 * k0 : ℤ) : ℂ)) = 1 := by
      have : 2 * π * I * ((1 / 2 : ℝ) : ℂ) * ((2 * k0 : ℤ) : ℂ) = 2 * π * I * ((k0 : ℤ) : ℂ) := by
        push_cast; ring
      rw [this, cexp_two_pi_I_int']
    rw [zero_add, hexp, one_mul] at h
    exact h
  obtain ⟨u, rfl⟩ := hp
  rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hrE : Even (t + t) := ⟨t, rfl⟩
    simp only [hrE, ↓reduceIte]
    constructor
    · have h1 : ((2 * u + 1 : ℤ) : ℝ) * ((t + t : ℤ) : ℝ) / 2 = (((2 * u + 1) * t : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1]; exact hadd0 ((2 * u + 1) * t)
    · have h2 : ((2 * u + 1 : ℤ) : ℝ) / 2 + ((2 * u + 1 : ℤ) : ℝ) * ((t + t : ℤ) : ℝ) / 2 =
          (1 / 2 : ℝ) + ((u + (2 * u + 1) * t : ℤ) : ℝ) := by
        push_cast; ring
      rw [h2]; exact hadd1 (u + (2 * u + 1) * t)
  · have hrO : ¬ Even (2 * t + 1) := by rintro ⟨v, hv⟩; omega
    simp only [hrO, ↓reduceIte]
    constructor
    · have h1 : ((2 * u + 1 : ℤ) : ℝ) * ((2 * t + 1 : ℤ) : ℝ) / 2 =
          (1 / 2 : ℝ) + ((u + (2 * u + 1) * t : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1]; exact hadd1 (u + (2 * u + 1) * t)
    · have h2 : ((2 * u + 1 : ℤ) : ℝ) / 2 + ((2 * u + 1 : ℤ) : ℝ) * ((2 * t + 1 : ℤ) : ℝ) / 2 =
          ((2 * u + 1 + (2 * u + 1) * t : ℤ) : ℝ) := by
        push_cast; ring
      rw [h2]; exact hadd0 (2 * u + 1 + (2 * u + 1) * t)

lemma shThetaProd_slash_of_q_mul32 (M : SL(2, ℤ)) (q : ℤ) (hq : M 0 1 = 32 * q) :
    (shThetaProd (1 / 4) 0 0 0 ∣[(2 : ℤ)] M =
      fun τ => (if Even (M 1 0) then (1 : ℂ) else -1) *
        (if Even (M 1 0) then shThetaProd (1 / 4) 0 0 0 τ
         else shThetaProd (1 / 4) 0 (1 / 2) 0 τ)) ∧
    (shThetaProd (1 / 4) 0 (1 / 2) 0 ∣[(2 : ℤ)] M =
      fun τ => (if Even (M 1 0) then (1 : ℂ) else -1) *
        (if Even (M 1 0) then shThetaProd (1 / 4) 0 (1 / 2) 0 τ
         else shThetaProd (1 / 4) 0 0 0 τ)) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := M.2; rwa [Matrix.det_fin_two] at this
  have hp_odd : Odd (M 0 0) := by
    rw [hq] at hdet
    rcases Int.even_or_odd (M 0 0) with ⟨t, ht⟩ | h
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 := by
        refine ⟨t * M 1 1 - 16 * q * M 1 0, ?_⟩
        linear_combination -hdet + ht * M 1 1
      omega
    · exact h
  have hq4 : (M 0 1 : ZMod 4) = 0 := by
    rw [hq]; push_cast
    have : (32 : ZMod 4) = 0 := rfl
    rw [this, zero_mul]
  have hp_val : (M 0 0 : ZMod 4).val % 2 = 1 := by
    set p : ℤ := M 0 0
    have h1 : ((p : ZMod 4).val : ℤ) = p % 4 := by
      simpa using ZMod.val_intCast (n := 4) p
    have hp_odd' : Odd p := hp_odd
    obtain ⟨t, ht⟩ := hp_odd'
    omega
  have hchi : chi4SL M = (M 0 0 : ZMod 4) - 1 := by
    unfold chi4SL; rw [hq4]; exact chi4_of_q_zero _ _ _ hp_val
  have hIchi : I ^ (chi4SL M).val = if M 0 0 % 4 = 1 then (1 : ℂ) else -1 := by
    rw [hchi]; exact I_pow_odd_zmod4 (M 0 0) hp_odd
  have hpsi_q : igusaPsi M (1 / 4) 0 = ((-2 * M 0 0 * q - 8 * M 0 0 * q * M 1 1 : ℤ) : ℝ) := by
    simp only [igusaPsi, hq]; push_cast; ring
  have hpsi_0 : igusaPsi M 0 0 = 0 := by simp [igusaPsi]
  have hpsi_h : igusaPsi M (1 / 2) 0 = ((-8 * M 0 0 * q - 16 * M 0 0 * q * M 1 1 : ℤ) : ℝ) := by
    simp only [igusaPsi, hq]; push_cast; ring
  have hexp0 : cexp (π * I * ((igusaPsi M (1 / 4) 0 : ℂ) + igusaPsi M 0 0)) = 1 := by
    rw [hpsi_q, hpsi_0, Complex.ofReal_intCast, Complex.ofReal_zero]
    have harg : π * I * (((-2 * M 0 0 * q - 8 * M 0 0 * q * M 1 1 : ℤ) : ℂ) + 0) =
        2 * π * I * ((-M 0 0 * q - 4 * M 0 0 * q * M 1 1 : ℤ) : ℂ) := by push_cast; ring
    rw [harg, cexp_two_pi_I_int']
  have hexp1 : cexp (π * I * ((igusaPsi M (1 / 4) 0 : ℂ) + igusaPsi M (1 / 2) 0)) = 1 := by
    rw [hpsi_q, hpsi_h, Complex.ofReal_intCast, Complex.ofReal_intCast]
    have harg : π * I * (((-2 * M 0 0 * q - 8 * M 0 0 * q * M 1 1 : ℤ) : ℂ) +
        ((-8 * M 0 0 * q - 16 * M 0 0 * q * M 1 1 : ℤ) : ℂ)) =
        2 * π * I * ((-5 * M 0 0 * q - 12 * M 0 0 * q * M 1 1 : ℤ) : ℂ) := by push_cast; ring
    rw [harg, cexp_two_pi_I_int']
  have ha_eq : (igusaAct M (1 / 4) 0).1 = (M 0 0 : ℝ) / 4 + (M 0 0 : ℝ) * (M 1 0 : ℝ) / 2 := by
    simp [igusaAct]; ring
  have hb_eq : (igusaAct M (1 / 4) 0).2 = ((8 * q + 16 * q * M 1 1 : ℤ) : ℝ) := by
    simp only [igusaAct, hq]; push_cast; ring
  have hc0_eq : (igusaAct M 0 0).1 = (M 0 0 : ℝ) * (M 1 0 : ℝ) / 2 := by
    simp [igusaAct]
  have hd0_eq : (igusaAct M 0 0).2 = ((16 * q * M 1 1 : ℤ) : ℝ) := by
    simp only [igusaAct, hq]; push_cast; ring
  have hch_eq : (igusaAct M (1 / 2) 0).1 = (M 0 0 : ℝ) / 2 + (M 0 0 : ℝ) * (M 1 0 : ℝ) / 2 := by
    simp [igusaAct]; ring
  have hdh_eq : (igusaAct M (1 / 2) 0).2 = ((16 * q + 16 * q * M 1 1 : ℤ) : ℝ) := by
    simp only [igusaAct, hq]; push_cast; ring
  constructor
  · rw [igusaHolds_all M (1 / 4) 0 0 0]
    ext τ
    rw [hIchi, hexp0, mul_one]
    unfold shThetaProd
    rw [ha_eq, hb_eq, hc0_eq, hd0_eq]
    rw [shThetaDeriv_quarter_shift (M 0 0) (M 1 0) (8 * q + 16 * q * M 1 1) hp_odd
        ⟨q + 2 * q * M 1 1, by ring⟩ τ.2]
    rw [(shTheta_half_shift (M 0 0) (M 1 0) (16 * q * M 1 1) hp_odd
        ⟨8 * q * M 1 1, by ring⟩ τ.2).1]
    split_ifs <;> ring
  · rw [igusaHolds_all M (1 / 4) 0 (1 / 2) 0]
    ext τ
    rw [hIchi, hexp1, mul_one]
    unfold shThetaProd
    rw [ha_eq, hb_eq, hch_eq, hdh_eq]
    rw [shThetaDeriv_quarter_shift (M 0 0) (M 1 0) (8 * q + 16 * q * M 1 1) hp_odd
        ⟨q + 2 * q * M 1 1, by ring⟩ τ.2]
    rw [(shTheta_half_shift (M 0 0) (M 1 0) (16 * q + 16 * q * M 1 1) hp_odd
        ⟨8 * q + 8 * q * M 1 1, by ring⟩ τ.2).2]
    split_ifs <;> ring

lemma thetaF_slash_of_q_mul32 (M : SL(2, ℤ)) (q : ℤ) (hq : M 0 1 = 32 * q) :
    thetaF ∣[(2 : ℤ)] M = thetaF := by
  have ⟨h0, h1⟩ := shThetaProd_slash_of_q_mul32 M q hq
  ext τ
  have hsub : thetaF ∣[(2 : ℤ)] M =
      shThetaProd (1 / 4) 0 0 0 ∣[(2 : ℤ)] M - shThetaProd (1 / 4) 0 (1 / 2) 0 ∣[(2 : ℤ)] M := by
    ext z; simp [thetaF, ModularForm.SL_slash_apply, sub_mul]
  rw [hsub]
  change (shThetaProd (1 / 4) 0 0 0 ∣[(2 : ℤ)] M) τ -
      (shThetaProd (1 / 4) 0 (1 / 2) 0 ∣[(2 : ℤ)] M) τ = thetaF τ
  rw [h0, h1]
  unfold thetaF
  split_ifs <;> ring

lemma thetaF2_slash_of_q_mul32_r_even (M : SL(2, ℤ)) (q : ℤ) (hq : M 0 1 = 32 * q)
    (hr : Even (M 1 0)) : thetaF2 ∣[(2 : ℤ)] M = thetaF2 := by
  have ⟨h0, h1⟩ := shThetaProd_slash_of_q_mul32 M q hq
  ext τ
  have hadd : thetaF2 ∣[(2 : ℤ)] M =
      shThetaProd (1 / 4) 0 0 0 ∣[(2 : ℤ)] M + shThetaProd (1 / 4) 0 (1 / 2) 0 ∣[(2 : ℤ)] M := by
    ext z; simp [thetaF2, ModularForm.SL_slash_apply, add_mul]
  rw [hadd]
  change (shThetaProd (1 / 4) 0 0 0 ∣[(2 : ℤ)] M) τ +
      (shThetaProd (1 / 4) 0 (1 / 2) 0 ∣[(2 : ℤ)] M) τ = thetaF2 τ
  rw [h0, h1]
  unfold thetaF2
  simp [hr]

/-! ### Construction of `fCM : CuspForm (Gamma0 32) 2` and `fCM2 : CuspForm (Gamma0 64) 2` -/

private lemma diag32_conj_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 32) :
    ∃ M : SL(2, ℤ), M 0 1 = 32 * γ 0 1 ∧ M 1 0 = γ 1 0 / 32 ∧
      diagGL 32 (by norm_num) * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ M * diagGL 32 (by norm_num) := by
  have hdvd : (32 : ℤ) ∣ γ 1 0 := by
    have h0 : (γ 1 0 : ZMod 32) = 0 := Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 32).mp h0
  obtain ⟨r', hr'⟩ := hdvd
  have hdet : γ 0 0 * γ 1 1 - (32 * γ 0 1) * r' = 1 := by
    have := γ.2; rw [Matrix.det_fin_two, hr'] at this; linarith
  let M : SL(2, ℤ) := ⟨!![γ 0 0, 32 * γ 0 1; r', γ 1 1], by
    rw [Matrix.det_fin_two]; simp; linarith⟩
  refine ⟨M, by simp [M], ?_, ?_⟩
  · simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hr']
    omega
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]; simp [M, hr'])
    all_goals ring

private lemma isZeroAt_thetaF_diag32 (c : OnePoint ℝ) (hc : IsCusp c 𝒮ℒ) :
    c.IsZeroAt ((1 / 8 : ℂ) • (thetaF ∣[(2 : ℤ)] diagGL 32 (by norm_num))) 2 := by
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
  intro γ _
  have hsmul : ((1 / 8 : ℂ) • (thetaF ∣[(2 : ℤ)] diagGL 32 (by norm_num))) ∣[(2 : ℤ)] γ =
      fun τ => (1 / 8 : ℂ) *
        ((shThetaProd (1 / 4) 0 0 0 ∣[(2 : ℤ)]
            (diagGL 32 (by norm_num) * Matrix.SpecialLinearGroup.mapGL ℝ γ)) τ -
         (shThetaProd (1 / 4) 0 (1 / 2) 0 ∣[(2 : ℤ)]
            (diagGL 32 (by norm_num) * Matrix.SpecialLinearGroup.mapGL ℝ γ)) τ) := by
    rw [ModularForm.SL_smul_slash]
    have hsub : thetaF = shThetaProd (1 / 4) 0 0 0 - shThetaProd (1 / 4) 0 (1 / 2) 0 := rfl
    rw [hsub]
    ext τ
    change (1 / 8 : ℂ) * (((shThetaProd (1 / 4) 0 0 0 - shThetaProd (1 / 4) 0 (1 / 2) 0) ∣[(2 : ℤ)]
        diagGL 32 (by norm_num)) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = _
    rw [← SlashAction.slash_mul, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash]
    rfl
  rw [hsmul]
  set A : GL (Fin 2) ℝ := diagGL 32 (by norm_num) * Matrix.SpecialLinearGroup.mapGL ℝ γ
  have hAdet : 0 < A.det.val := by
    have : A.det.val = (diagGL 32 (by norm_num)).det.val * (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by
      simp [A]
    rw [this, diagGL_det, mapGL_det_val]; norm_num
  have hA0 : A 0 0 = 1 * ((32 * γ 0 0 : ℤ) : ℝ) := by
    simp [A, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hA1 : A 1 0 = 1 * ((γ 1 0 : ℤ) : ℝ) := by
    simp [A, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hz0 := isZeroAtImInfty_shThetaProd_slash_of_rat (1 / 4) 0 0 0 A hAdet
    (32 * γ 0 0) (γ 1 0) 1 one_ne_zero hA0 hA1
  have hz1 := isZeroAtImInfty_shThetaProd_slash_of_rat (1 / 4) 0 (1 / 2) 0 A hAdet
    (32 * γ 0 0) (γ 1 0) 1 one_ne_zero hA0 hA1
  simpa [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter] using (hz0.sub hz1).const_mul (1 / 8 : ℂ)

private lemma isZeroAt_thetaF2_diag32 (c : OnePoint ℝ) (hc : IsCusp c 𝒮ℒ) :
    c.IsZeroAt ((1 / 8 : ℂ) • (thetaF2 ∣[(2 : ℤ)] diagGL 32 (by norm_num))) 2 := by
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
  intro γ _
  have hsmul : ((1 / 8 : ℂ) • (thetaF2 ∣[(2 : ℤ)] diagGL 32 (by norm_num))) ∣[(2 : ℤ)] γ =
      fun τ => (1 / 8 : ℂ) *
        ((shThetaProd (1 / 4) 0 0 0 ∣[(2 : ℤ)]
            (diagGL 32 (by norm_num) * Matrix.SpecialLinearGroup.mapGL ℝ γ)) τ +
         (shThetaProd (1 / 4) 0 (1 / 2) 0 ∣[(2 : ℤ)]
            (diagGL 32 (by norm_num) * Matrix.SpecialLinearGroup.mapGL ℝ γ)) τ) := by
    rw [ModularForm.SL_smul_slash]
    have hadd : thetaF2 = shThetaProd (1 / 4) 0 0 0 + shThetaProd (1 / 4) 0 (1 / 2) 0 := rfl
    rw [hadd]
    ext τ
    change (1 / 8 : ℂ) * (((shThetaProd (1 / 4) 0 0 0 + shThetaProd (1 / 4) 0 (1 / 2) 0) ∣[(2 : ℤ)]
        diagGL 32 (by norm_num)) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = _
    rw [← SlashAction.slash_mul, SlashAction.add_slash]
    rfl
  rw [hsmul]
  set A : GL (Fin 2) ℝ := diagGL 32 (by norm_num) * Matrix.SpecialLinearGroup.mapGL ℝ γ
  have hAdet : 0 < A.det.val := by
    have : A.det.val = (diagGL 32 (by norm_num)).det.val * (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by
      simp [A]
    rw [this, diagGL_det, mapGL_det_val]; norm_num
  have hA0 : A 0 0 = 1 * ((32 * γ 0 0 : ℤ) : ℝ) := by
    simp [A, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hA1 : A 1 0 = 1 * ((γ 1 0 : ℤ) : ℝ) := by
    simp [A, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hz0 := isZeroAtImInfty_shThetaProd_slash_of_rat (1 / 4) 0 0 0 A hAdet
    (32 * γ 0 0) (γ 1 0) 1 one_ne_zero hA0 hA1
  have hz1 := isZeroAtImInfty_shThetaProd_slash_of_rat (1 / 4) 0 (1 / 2) 0 A hAdet
    (32 * γ 0 0) (γ 1 0) 1 one_ne_zero hA0 hA1
  simpa [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter] using (hz0.add hz1).const_mul (1 / 8 : ℂ)

/-- The weight-2 CM cusp form `fCM(τ) = ∑_{k, r ∈ ℤ} (4k + 1) (-1)^r q^{(4k + 1)² + 4r²} ∈ S₂(Γ₀(32))`. -/
noncomputable def fCM : CuspForm (Gamma0 32) 2 where
  toFun := (1 / 8 : ℂ) • (thetaF ∣[(2 : ℤ)] diagGL 32 (by norm_num))
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    change γ ∈ Gamma0 32 at hγ
    obtain ⟨M, hq, _, hconj⟩ := diag32_conj_Gamma0 hγ
    rw [ModularForm.smul_slash, sigma_of_det_pos (by rw [mapGL_det_val]; norm_num),
      ← SlashAction.slash_mul, hconj, SlashAction.slash_mul]
    have hM : thetaF ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ M = thetaF :=
      thetaF_slash_of_q_mul32 M (γ 0 1) hq
    rw [hM]
  holo' := by
    have hF : MDiff thetaF :=
      (mdifferentiable_shThetaProd (1 / 4) 0 0 0).sub (mdifferentiable_shThetaProd (1 / 4) 0 (1 / 2) 0)
    exact mdifferentiable_const.mul (hF.slash 2 (diagGL 32 (by norm_num)))
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact isZeroAt_thetaF_diag32 _ hc

/-- The weight-2 CM cusp form `fCM2(τ) = ∑_{k, r ∈ ℤ} (4k + 1) q^{(4k + 1)² + 4r²} ∈ S₂(Γ₀(64))`. -/
noncomputable def fCM2 : CuspForm (Gamma0 64) 2 where
  toFun := (1 / 8 : ℂ) • (thetaF2 ∣[(2 : ℤ)] diagGL 32 (by norm_num))
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    change γ ∈ Gamma0 64 at hγ
    have hγ32 : γ ∈ Gamma0 32 := by
      rw [Gamma0_mem] at hγ ⊢
      have hdvd : (64 : ℤ) ∣ γ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 64).mp hγ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 32).mpr (dvd_trans ⟨2, by norm_num⟩ hdvd)
    obtain ⟨M, hq, hr, hconj⟩ := diag32_conj_Gamma0 hγ32
    have hM_even : Even (M 1 0) := by
      have hdvd : (64 : ℤ) ∣ γ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 64).mp (Gamma0_mem.mp hγ)
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      rw [hr, ht]; omega
    rw [ModularForm.smul_slash, sigma_of_det_pos (by rw [mapGL_det_val]; norm_num),
      ← SlashAction.slash_mul, hconj, SlashAction.slash_mul]
    have hM : thetaF2 ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ M = thetaF2 :=
      thetaF2_slash_of_q_mul32_r_even M (γ 0 1) hq hM_even
    rw [hM]
  holo' := by
    have hF : MDiff thetaF2 :=
      (mdifferentiable_shThetaProd (1 / 4) 0 0 0).add (mdifferentiable_shThetaProd (1 / 4) 0 (1 / 2) 0)
    exact mdifferentiable_const.mul (hF.slash 2 (diagGL 32 (by norm_num)))
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact isZeroAt_thetaF2_diag32 _ hc

lemma fCM_apply (τ : ℍ) :
    fCM τ = 4 * shThetaDeriv (1 / 4) 0 (32 * (τ : ℂ)) *
      (shTheta 0 0 (32 * (τ : ℂ)) - shTheta (1 / 2) 0 (32 * (τ : ℂ))) := by
  change (1 / 8 : ℂ) * (thetaF ∣[(2 : ℤ)] diagGL 32 (by norm_num)) τ = _
  rw [slash_diagGL]
  simp only [thetaF, shThetaProd, diagGL_smul]
  push_cast
  ring

lemma fCM2_apply (τ : ℍ) :
    fCM2 τ = 4 * shThetaDeriv (1 / 4) 0 (32 * (τ : ℂ)) *
      (shTheta 0 0 (32 * (τ : ℂ)) + shTheta (1 / 2) 0 (32 * (τ : ℂ))) := by
  change (1 / 8 : ℂ) * (thetaF2 ∣[(2 : ℤ)] diagGL 32 (by norm_num)) τ = _
  rw [slash_diagGL]
  simp only [thetaF2, shThetaProd, diagGL_smul]
  push_cast
  ring

/-! ### Explicit `q`-expansions of `fCM` and `fCM2` -/

/-- The `m`-th Fourier coefficient of `fCM(τ) = ∑_{k, r ∈ ℤ} (4k + 1) (-1)^r q^{(4k + 1)² + 4r²}`. -/
def cmCoeff (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-(m : ℤ)) m, ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
    if (4 * k + 1) ^ 2 + 4 * r ^ 2 = (m : ℤ) then
      if Even r then (4 * k + 1) else -(4 * k + 1)
    else 0

/-- The `m`-th Fourier coefficient of `fCM2(τ) = ∑_{k, r ∈ ℤ} (4k + 1) q^{(4k + 1)² + 4r²}`. -/
def cmCoeff2 (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-(m : ℤ)) m, ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
    if (4 * k + 1) ^ 2 + 4 * r ^ 2 = (m : ℤ) then (4 * k + 1) else 0

def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl m => 2 * m
    | Sum.inr m => 2 * m + 1
  invFun := fun r => if r % 2 = 0 then Sum.inl (r / 2) else Sum.inr ((r - 1) / 2)
  left_inv := by
    rintro (m | m)
    · dsimp only; split_ifs with h
      · congr 1; omega
      · exfalso; omega
    · dsimp only; split_ifs with h
      · exfalso; omega
      · congr 1; omega
  right_inv := by
    intro r
    dsimp only
    split_ifs with h <;> dsimp only <;> omega

lemma tsum_int_even_odd {f : ℤ → ℂ} (hf : Summable f) :
    ∑' r : ℤ, f r = (∑' m : ℤ, f (2 * m)) + (∑' m : ℤ, f (2 * m + 1)) := by
  rw [← intEvenOddEquiv.tsum_eq]
  have hse : Summable (f ∘ intEvenOddEquiv) := intEvenOddEquiv.summable_iff.mpr hf
  have hL : Summable ((f ∘ intEvenOddEquiv) ∘ Sum.inl) := hse.comp_injective Sum.inl_injective
  have hR : Summable ((f ∘ intEvenOddEquiv) ∘ Sum.inr) := hse.comp_injective Sum.inr_injective
  exact hL.tsum_sum hR

lemma four_mul_shThetaDeriv_quarter_32 {τ : ℂ} (hτ : 0 < τ.im) :
    4 * shThetaDeriv (1 / 4) 0 (32 * τ) =
      ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (2 * π * I * ((4 * k + 1) ^ 2 : ℤ) * τ) := by
  have h32 : 0 < (32 * τ).im := by simp [hτ]
  rw [shThetaDeriv_eq_tsum (1 / 4) 0 h32, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold shThetaDerivTerm shThetaTerm
  have h1 : (4 : ℂ) * ((k : ℂ) + ↑(1 / 4 : ℝ)) = ((4 * k + 1 : ℤ) : ℂ) := by push_cast; ring
  have h2 : π * I * ((k : ℂ) + ↑(1 / 4 : ℝ)) ^ 2 * (32 * τ) +
      2 * π * I * ((k : ℂ) + ↑(1 / 4 : ℝ)) * (0 : ℝ) =
      2 * π * I * (((4 * k + 1) ^ 2 : ℤ) : ℂ) * τ := by push_cast; ring
  rw [← mul_assoc, h1, h2]

lemma shTheta_sub_half_32 {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta 0 0 (32 * τ) - shTheta (1 / 2) 0 (32 * τ) =
      ∑' r : ℤ, (if Even r then (1 : ℂ) else -1) * cexp (2 * π * I * (4 * r ^ 2 : ℤ) * τ) := by
  have h32 : 0 < (32 * τ).im := by simp [hτ]
  have hsr : Summable (fun r : ℤ => (if Even r then (1 : ℂ) else -1) *
      cexp (2 * π * I * (4 * r ^ 2 : ℤ) * τ)) := by
    have h8 : 0 < (8 * τ).im := by simp [hτ]
    refine Summable.of_norm_bounded (g := fun r : ℤ => Real.exp (-π * ((r : ℝ) + 0) ^ 2 * (8 * τ).im))
      (by simpa using summable_abs_shift_pow_mul_exp 0 0 h8) fun r => ?_
    rw [norm_mul]
    have hsign : ‖if Even r then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    rw [hsign, one_mul, Complex.norm_exp,
      show (((4 * r ^ 2 : ℤ) : ℂ)) = ((4 * (r : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      re_two_pi_I_mul_real]
    apply le_of_eq; congr 1
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    ring
  rw [shTheta_eq_tsum 0 0 h32, shTheta_eq_tsum (1 / 2) 0 h32, tsum_int_even_odd hsr]
  have hL : (∑' m : ℤ, (if Even (2 * m) then (1 : ℂ) else -1) * cexp (2 * π * I * (4 * (2 * m) ^ 2 : ℤ) * τ)) =
      ∑' m : ℤ, shThetaTerm 0 0 (32 * τ) m := by
    refine tsum_congr fun m => ?_
    have he : Even (2 * m) := ⟨m, by ring⟩
    simp only [he, ↓reduceIte, one_mul, shThetaTerm]
    apply congrArg Complex.exp; push_cast; ring
  have hR : (∑' m : ℤ, (if Even (2 * m + 1) then (1 : ℂ) else -1) * cexp (2 * π * I * (4 * (2 * m + 1) ^ 2 : ℤ) * τ)) =
      -(∑' m : ℤ, shThetaTerm (1 / 2) 0 (32 * τ) m) := by
    rw [← tsum_neg]
    refine tsum_congr fun m => ?_
    have ho : ¬ Even (2 * m + 1) := by rintro ⟨u, hu⟩; omega
    simp only [ho, ↓reduceIte, neg_one_mul, shThetaTerm]
    apply congrArg (-Complex.exp ·); push_cast; ring
  rw [hL, hR, sub_eq_add_neg]

lemma shTheta_add_half_32 {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta 0 0 (32 * τ) + shTheta (1 / 2) 0 (32 * τ) =
      ∑' r : ℤ, cexp (2 * π * I * (4 * r ^ 2 : ℤ) * τ) := by
  have h32 : 0 < (32 * τ).im := by simp [hτ]
  have hsr : Summable (fun r : ℤ => cexp (2 * π * I * (4 * r ^ 2 : ℤ) * τ)) := by
    have h8 : 0 < (8 * τ).im := by simp [hτ]
    refine Summable.of_norm_bounded (g := fun r : ℤ => Real.exp (-π * ((r : ℝ) + 0) ^ 2 * (8 * τ).im))
      (by simpa using summable_abs_shift_pow_mul_exp 0 0 h8) fun r => ?_
    rw [Complex.norm_exp,
      show (((4 * r ^ 2 : ℤ) : ℂ)) = ((4 * (r : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      re_two_pi_I_mul_real]
    apply le_of_eq; congr 1
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    ring
  rw [shTheta_eq_tsum 0 0 h32, shTheta_eq_tsum (1 / 2) 0 h32, tsum_int_even_odd hsr]
  apply congrArg₂ (· + ·)
  · refine tsum_congr fun m => ?_
    unfold shThetaTerm; apply congrArg Complex.exp; push_cast; ring
  · refine tsum_congr fun m => ?_
    unfold shThetaTerm; apply congrArg Complex.exp; push_cast; ring

lemma summable_cm_k (τ : ℍ) :
    Summable (fun k : ℤ => ‖((4 * k + 1 : ℤ) : ℂ) * cexp (2 * π * I * ((4 * k + 1) ^ 2 : ℤ) * τ)‖) := by
  have h32 : 0 < 32 * τ.im := by linarith [τ.im_pos]
  have hdom := (summable_abs_shift_pow_mul_exp (1 / 4) 1 h32).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
  rw [norm_mul, Complex.norm_exp,
    show (((4 * k + 1) ^ 2 : ℤ) : ℂ) = (((4 * (k : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    re_two_pi_I_mul_real, UpperHalfPlane.coe_im]
  have habs : ‖((4 * k + 1 : ℤ) : ℂ)‖ = 4 * |(k : ℝ) + 1 / 4| := by
    rw [show ((4 * k + 1 : ℤ) : ℂ) = ((4 * ((k : ℝ) + 1 / 4) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hexp : -2 * π * (4 * (k : ℝ) + 1) ^ 2 * τ.im =
      -π * ((k : ℝ) + 1 / 4) ^ 2 * (32 * τ.im) := by ring
  rw [habs, hexp, pow_one]
  apply le_of_eq; ring

lemma summable_cm_r_sign (τ : ℍ) :
    Summable (fun r : ℤ => ‖(if Even r then (1 : ℂ) else -1) *
      cexp (2 * π * I * (4 * r ^ 2 : ℤ) * τ)‖) := by
  have h8 : 0 < 8 * τ.im := by linarith [τ.im_pos]
  have hdom := summable_abs_shift_pow_mul_exp 0 0 h8
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom
  rw [norm_mul, Complex.norm_exp,
    show ((4 * r ^ 2 : ℤ) : ℂ) = ((4 * (r : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    re_two_pi_I_mul_real, UpperHalfPlane.coe_im]
  have hs : ‖if Even r then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
  rw [hs, one_mul, pow_zero, one_mul, add_zero]
  apply le_of_eq; congr 1; ring

lemma summable_cm_r_plain (τ : ℍ) :
    Summable (fun r : ℤ => ‖cexp (2 * π * I * (4 * r ^ 2 : ℤ) * τ)‖) := by
  have h8 : 0 < 8 * τ.im := by linarith [τ.im_pos]
  have hdom := summable_abs_shift_pow_mul_exp 0 0 h8
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom
  rw [Complex.norm_exp,
    show ((4 * r ^ 2 : ℤ) : ℂ) = ((4 * (r : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    re_two_pi_I_mul_real, UpperHalfPlane.coe_im, pow_zero, one_mul, add_zero]
  apply le_of_eq; congr 1; ring

private lemma hasSum_double_qExpansion {w : ℤ → ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ k r : ℤ, ‖w k r‖ ≤ C * |(4 * k + 1 : ℝ)|)
    (τ : ℍ) :
    HasSum (fun m : ℕ =>
        (∑ k ∈ Finset.Icc (-(m : ℤ)) m, ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
          if (4 * k + 1) ^ 2 + 4 * r ^ 2 = (m : ℤ) then w k r else 0) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (∑' p : ℤ × ℤ, w p.1 p.2 * cexp (2 * π * I * (((4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℂ) * τ)) := by
  have h32 : 0 < 32 * τ.im := by linarith [τ.im_pos]
  have h8 : 0 < 8 * τ.im := by linarith [τ.im_pos]
  have hsum_k : Summable (fun k : ℤ => C * |(4 * k + 1 : ℝ)| *
      Real.exp (-2 * π * ((4 * k + 1 : ℝ) ^ 2) * τ.im)) := by
    have h1 := (summable_abs_shift_pow_mul_exp (1 / 4) 1 h32).mul_left (4 * C)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
    have habs : |(4 * k + 1 : ℝ)| = 4 * |(k : ℝ) + 1 / 4| := by
      rw [show (4 * k + 1 : ℝ) = 4 * ((k : ℝ) + 1 / 4) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hexp : -2 * π * ((4 * k + 1 : ℝ) ^ 2) * τ.im =
        -π * ((k : ℝ) + 1 / 4) ^ 2 * (32 * τ.im) := by ring
    rw [habs, hexp, pow_one]; apply le_of_eq; ring
  have hsum_r : Summable (fun r : ℤ => Real.exp (-2 * π * (4 * (r : ℝ) ^ 2) * τ.im)) := by
    have h1 := summable_abs_shift_pow_mul_exp 0 0 h8
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) h1
    simp only [add_zero, pow_zero, one_mul]
    apply le_of_eq; congr 1; ring
  have hsum_prod : Summable (fun p : ℤ × ℤ =>
      w p.1 p.2 * cexp (2 * π * I * (((4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℂ) * τ)) := by
    refine Summable.of_norm_bounded (hsum_k.mul_of_nonneg hsum_r
        (fun k => by positivity) (fun r => by positivity)) fun p => ?_
    rw [norm_mul, Complex.norm_exp,
      show (((4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℂ) =
        (((4 * (p.1 : ℝ) + 1) ^ 2 + 4 * (p.2 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      re_two_pi_I_mul_real, UpperHalfPlane.coe_im]
    have hsplit : -2 * π * ((4 * (p.1 : ℝ) + 1) ^ 2 + 4 * (p.2 : ℝ) ^ 2) * τ.im =
        -2 * π * ((4 * (p.1 : ℝ) + 1) ^ 2) * τ.im + -2 * π * (4 * (p.2 : ℝ) ^ 2) * τ.im := by ring
    rw [hsplit, Real.exp_add]
    calc ‖w p.1 p.2‖ * (Real.exp (-2 * π * ((4 * (p.1 : ℝ) + 1) ^ 2) * τ.im) *
          Real.exp (-2 * π * (4 * (p.2 : ℝ) ^ 2) * τ.im))
        ≤ (C * |(4 * p.1 + 1 : ℝ)|) * (Real.exp (-2 * π * ((4 * (p.1 : ℝ) + 1) ^ 2) * τ.im) *
          Real.exp (-2 * π * (4 * (p.2 : ℝ) ^ 2) * τ.im)) :=
          mul_le_mul_of_nonneg_right (hw p.1 p.2) (by positivity)
      _ = _ := by ring
  let φ : ℤ × ℤ → ℕ := fun p => ((4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2).toNat
  have hfib := hsum_prod.hasSum.tsum_fiberwise φ
  refine hfib.congr_fun fun m => ?_
  have hqpow : Function.Periodic.qParam 1 (τ : ℂ) ^ m = cexp (2 * π * I * (m : ℂ) * τ) := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [smul_eq_mul, hqpow]
  let S : Finset (ℤ × ℤ) := (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun p => φ p = m)
  have hsub : ∀ p : ℤ × ℤ, p ∈ φ ⁻¹' {m} ↔ p ∈ S := by
    intro ⟨k, r⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, S, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, φ]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have hnn : 0 ≤ (4 * k + 1) ^ 2 + 4 * r ^ 2 := by positivity
    have heq : (4 * k + 1) ^ 2 + 4 * r ^ 2 = (m : ℤ) := by omega
    have hk2 : (4 * k + 1) ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg r]
    have hr2 : 4 * r ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg (4 * k + 1)]
    have hk_abs : |k| ≤ (m : ℤ) := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg hk0]; nlinarith
      · rw [abs_of_neg hk0]; nlinarith
    have hr_abs : |r| ≤ (m : ℤ) := by
      rcases le_or_gt 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0]; nlinarith
      · rw [abs_of_neg hr0]; nlinarith
    exact ⟨⟨by linarith [neg_le_of_abs_le hk_abs], by linarith [le_of_abs_le hk_abs]⟩,
      ⟨by linarith [neg_le_of_abs_le hr_abs], by linarith [le_of_abs_le hr_abs]⟩⟩
  have htsum_eq : (∑' p : (φ ⁻¹' {m}),
      w p.1.1 p.1.2 * cexp (2 * π * I * (((4 * p.1.1 + 1) ^ 2 + 4 * p.1.2 ^ 2 : ℤ) : ℂ) * τ)) =
      ∑ p ∈ S, w p.1 p.2 * cexp (2 * π * I * (m : ℂ) * τ) := by
    have hfin : (∑' p : (φ ⁻¹' {m}),
        w p.1.1 p.1.2 * cexp (2 * π * I * (((4 * p.1.1 + 1) ^ 2 + 4 * p.1.2 ^ 2 : ℤ) : ℂ) * τ)) =
        ∑' p : {p : ℤ × ℤ // p ∈ S},
        w p.1.1 p.1.2 * cexp (2 * π * I * (m : ℂ) * τ) := by
      let e : (φ ⁻¹' {m}) ≃ {p : ℤ × ℤ // p ∈ S} := Equiv.subtypeEquivRight hsub
      rw [← e.tsum_eq]
      refine tsum_congr fun ⟨p, hp⟩ => ?_
      have hnn : 0 ≤ (4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 := by positivity
      have heq : (4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (m : ℤ) := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, φ] at hp; omega
      simp [e, heq]
    rw [hfin, tsum_fintype]
    exact Finset.sum_coe_sort S (fun p => w p.1 p.2 * cexp (2 * π * I * (m : ℂ) * τ))
  rw [htsum_eq, ← Finset.sum_mul]
  refine congrArg (· * cexp (2 * π * I * (m : ℂ) * τ)) ?_
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  have hiff : φ (k, r) = m ↔ (4 * k + 1) ^ 2 + 4 * r ^ 2 = (m : ℤ) := by
    have hnn : 0 ≤ (4 * k + 1) ^ 2 + 4 * r ^ 2 := by positivity
    dsimp [φ]; omega
  simp [hiff]

lemma hasSum_fCM_qExpansion (τ : ℍ) :
    HasSum (fun m : ℕ => (cmCoeff m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (fCM τ) := by
  let w : ℤ → ℤ → ℂ := fun k r =>
    ((4 * k + 1 : ℤ) : ℂ) * (if Even r then (1 : ℂ) else -1)
  have hdouble := hasSum_double_qExpansion (w := w) (C := 1) zero_le_one (fun k r => by
    simp only [w, norm_mul, one_mul]
    have hs : ‖if Even r then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    rw [hs, mul_one, show ((4 * k + 1 : ℤ) : ℂ) = ((4 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]) τ
  have hval : (∑' p : ℤ × ℤ, w p.1 p.2 *
      cexp (2 * π * I * (((4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℂ) * τ)) = fCM τ := by
    rw [fCM_apply, four_mul_shThetaDeriv_quarter_32 τ.2, shTheta_sub_half_32 τ.2]
    rw [tsum_mul_tsum_of_summable_norm (summable_cm_k τ) (summable_cm_r_sign τ)]
    refine tsum_congr fun ⟨k, r⟩ => ?_
    simp only [w]
    rw [show 2 * π * I * (((4 * k + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) * τ =
        2 * π * I * (((4 * k + 1) ^ 2 : ℤ) : ℂ) * τ + 2 * π * I * ((4 * r ^ 2 : ℤ) : ℂ) * τ by
      push_cast; ring, Complex.exp_add]
    ring
  rw [hval] at hdouble
  refine hdouble.congr_fun fun m => ?_
  congr 1
  simp only [cmCoeff, w, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

lemma hasSum_fCM2_qExpansion (τ : ℍ) :
    HasSum (fun m : ℕ => (cmCoeff2 m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (fCM2 τ) := by
  let w : ℤ → ℤ → ℂ := fun k _ => ((4 * k + 1 : ℤ) : ℂ)
  have hdouble := hasSum_double_qExpansion (w := w) (C := 1) zero_le_one (fun k _ => by
    simp only [w, one_mul]
    rw [show ((4 * k + 1 : ℤ) : ℂ) = ((4 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]) τ
  have hval : (∑' p : ℤ × ℤ, w p.1 p.2 *
      cexp (2 * π * I * (((4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℂ) * τ)) = fCM2 τ := by
    rw [fCM2_apply, four_mul_shThetaDeriv_quarter_32 τ.2, shTheta_add_half_32 τ.2]
    rw [tsum_mul_tsum_of_summable_norm (summable_cm_k τ) (summable_cm_r_plain τ)]
    refine tsum_congr fun ⟨k, r⟩ => ?_
    simp only [w]
    rw [show 2 * π * I * (((4 * k + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) * τ =
        2 * π * I * (((4 * k + 1) ^ 2 : ℤ) : ℂ) * τ + 2 * π * I * ((4 * r ^ 2 : ℤ) : ℂ) * τ by
      push_cast; ring, Complex.exp_add]
    ring
  rw [hval] at hdouble
  refine hdouble.congr_fun fun m => ?_
  congr 1
  simp only [cmCoeff2, w, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

lemma qExpansion_fCM_coeff (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 fCM).coeff m = (cmCoeff m : ℂ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 32 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma0 32]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  exact (ModularFormClass.qExpansion_coeff_unique one_pos h1 hasSum_fCM_qExpansion m).symm

lemma qExpansion_fCM2_coeff (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 fCM2).coeff m = (cmCoeff2 m : ℂ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 64 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma0 64]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  exact (ModularFormClass.qExpansion_coeff_unique one_pos h1 hasSum_fCM2_qExpansion m).symm

end Conjectures.MathEncyclopedia.TunnellConverseOdd
