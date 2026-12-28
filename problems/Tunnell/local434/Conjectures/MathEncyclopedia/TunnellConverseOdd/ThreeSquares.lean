import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
import Conjectures.MathEncyclopedia.TunnellConverseOdd.TunnellBijections

/-!
# Legendre Three-Square Theorem for `n ≡ 1, 2, 3 (mod 8)` and Nonempty Embeddings

This file proves Legendre's three-square theorem for every positive integer `n` satisfying
`n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3` via Ankeny's (1957) elementary proof using:
1. Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`),
2. Quadratic reciprocity via `jacobiSym`,
3. Explicit Cholesky factorization and 2D/3D Minkowski convex body theorem
   (`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`).

As an immediate corollary, we prove that for each of the four Eichler orders
(`Rw`, `Ri`, `Rs2`, `Rs10`), at least one embedding set `embSet k n a` is nonempty.
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open MeasureTheory
open scoped Matrix

section MinkowskiLattice

private lemma countable_span_range_fin {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin d) ℝ E) :
    Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
  have hsub : ((Submodule.span ℤ (Set.range b)).toAddSubgroup : Set E) ⊆
      Set.range (fun c : Fin d → ℤ => ∑ i : Fin d, c i • b i) := by
    intro x hx
    have hx' : x ∈ Submodule.span ℤ (Set.range b) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    exact hx'
  exact Set.Countable.to_subtype ((Set.countable_range _).mono hsub)

private lemma volume_fundamentalDomain_euclideanBasis (d : ℕ) :
    volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) = 1 := by
  have hpres := PiLp.volume_preserving_toLp (Fin d)
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis =
      ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d)) := by
    ext x
    simp [ZSpan.mem_fundamentalDomain, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Pi.basisFun_repr]
  rw [← hpres.measure_preimage
    (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet, hpre,
    ZSpan.volume_fundamentalDomain]
  have hdet : (Matrix.of (Pi.basisFun ℝ (Fin d))).det = 1 := by
    have : Matrix.of (Pi.basisFun ℝ (Fin d)) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.det_one]
  simp [hdet]

/-- 2D Minkowski lemma for unimodular positive definite binary quadratic forms. -/
private lemma exists_minkowski_vec2 {a b c : ℤ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) :
    ∃ x y : ℤ, a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = 1 := by
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr haR
  have hsa_ne : Real.sqrt (a : ℝ) ≠ 0 := hsa.ne'
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt (a : ℝ), (b : ℝ) / Real.sqrt (a : ℝ);
    0, 1 / Real.sqrt (a : ℝ)]
  have hMdet : M.det = 1 := by
    simp [M, Matrix.det_fin_two]
    field_simp [hsa_ne]
  let e₀ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (e₀.equivFun.trans ((Matrix.toLin' M).equivOfDetNeZero
      (by rw [LinearMap.det_toLin', hMdet]; norm_num))).trans e₀.equivFun.symm
  let bL : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := e₀.map f
  have hdet_bL : e₀.det bL = 1 := by
    rw [Module.Basis.det_apply]
    have hmat : e₀.toMatrix bL = M := by
      ext i j
      rw [Module.Basis.toMatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [bL, f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Finsupp.single_apply]
    rw [hmat, hMdet]
  have hvol_fund : volume (ZSpan.fundamentalDomain bL) = 1 := by
    rw [ZSpan.measure_fundamentalDomain bL volume e₀, hdet_bL, abs_one, ENNReal.ofReal_one,
      one_mul, volume_fundamentalDomain_euclideanBasis]
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (Real.sqrt 2)
  have hvol_s : volume s = ENNReal.ofReal (2 * Real.pi) := by
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 := by simp
    rw [InnerProductSpace.volume_ball_of_dim_even hfr 0 (Real.sqrt 2)]
    rw [hfr, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hlt : volume (ZSpan.fundamentalDomain bL) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) <
      volume s := by
    rw [hvol_fund, one_mul, hvol_s, finrank_euclideanSpace_fin]
    have h4 : (2 : ENNReal) ^ 2 = ENNReal.ofReal 4 := by norm_num
    rw [h4, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [Real.pi_gt_three]
  have hsymm : ∀ x ∈ s, -x ∈ s := by intro x hx; simpa [s] using hx
  have hconv : Convex ℝ s := convex_ball 0 (Real.sqrt 2)
  have : Countable (Submodule.span ℤ (Set.range bL)).toAddSubgroup := countable_span_range_fin bL
  obtain ⟨v, hv_ne, hv_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' bL volume) hsymm hconv hlt
  have hv_span : (v : EuclideanSpace ℝ (Fin 2)) ∈ Submodule.span ℤ (Set.range bL) := v.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
  obtain ⟨coeff, hcoeff⟩ := hv_span
  refine ⟨coeff 0, coeff 1, ?_⟩
  have hb_ofLp : ∀ (j i : Fin 2), (bL j).ofLp i = M i j := by
    intro j i
    have h1 : e₀.repr (bL j) i = M i j := by
      fin_cases j <;> fin_cases i <;>
        simp [bL, f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Finsupp.single_apply]
    simpa [e₀, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using h1
  have hv_norm_sq : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ((a * coeff 0 ^ 2 + 2 * b * coeff 0 * coeff 1 + c * coeff 1 ^ 2 : ℤ) : ℝ) := by
    have hv_eq : (v : EuclideanSpace ℝ (Fin 2)) =
        (coeff 0 : ℝ) • bL 0 + (coeff 1 : ℝ) • bL 1 := by
      rw [← hcoeff, Fin.sum_univ_two, Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hv_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_ofLp,
      Real.norm_eq_abs, sq_abs, M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hdetR : (a : ℝ) * (c : ℝ) - (b : ℝ) ^ 2 = 1 := by exact_mod_cast hdet
    have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt haR.le
    push_cast
    field_simp [hsa_ne]
    rw [hsq]
    linear_combination -((coeff 1 : ℝ) ^ 2 * hdetR)
  have hlt2 : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < 2 := by
    have h1 : ‖(v : EuclideanSpace ℝ (Fin 2))‖ < Real.sqrt 2 := by
      simpa [s, dist_zero_right] using hv_mem
    nlinarith [norm_nonneg (v : EuclideanSpace ℝ (Fin 2)), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    have hv0 : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro h0; exact hv_ne (Subtype.ext h0)
    exact pow_pos (norm_pos_iff.mpr hv0) 2
  rw [hv_norm_sq] at hlt2 hpos
  have hposZ : (0 : ℤ) < a * coeff 0 ^ 2 + 2 * b * coeff 0 * coeff 1 + c * coeff 1 ^ 2 := by
    exact_mod_cast hpos
  have hlt2Z : a * coeff 0 ^ 2 + 2 * b * coeff 0 * coeff 1 + c * coeff 1 ^ 2 < 2 := by
    exact_mod_cast hlt2
  omega

/-- 3D Minkowski lemma for the explicit unimodular ternary matrix `A = M⁻¹`. -/
private lemma exists_minkowski_vec3 {n a b c d : ℤ}
    (hn : 0 < n) (hc : 0 < c) (h1 : d * c - b ^ 2 = n) (h2 : a * n - d = 1) :
    let A : Matrix (Fin 3) (Fin 3) ℤ :=
      !![n, b, -d; b, a * c - 1, -a * b; -d, -a * b, a * d]
    ∃ v : Fin 3 → ℤ, v ⬝ᵥ (A *ᵥ v) = 1 := by
  intro A
  have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hsc : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcR
  have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := hsn.ne'
  have hsc_ne : Real.sqrt (c : ℝ) ≠ 0 := hsc.ne'
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (n : ℝ), (b : ℝ) / Real.sqrt (n : ℝ), -(d : ℝ) / Real.sqrt (n : ℝ);
       0, Real.sqrt (c : ℝ) / Real.sqrt (n : ℝ), -(b : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (c : ℝ));
       0, 0, 1 / Real.sqrt (c : ℝ)]
  have hMdet : M.det = 1 := by
    simp [M, Matrix.det_fin_three]
    field_simp [hsn_ne, hsc_ne]
  let e₀ : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (e₀.equivFun.trans ((Matrix.toLin' M).equivOfDetNeZero
      (by rw [LinearMap.det_toLin', hMdet]; norm_num))).trans e₀.equivFun.symm
  let bL : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := e₀.map f
  have hdet_bL : e₀.det bL = 1 := by
    rw [Module.Basis.det_apply]
    have hmat : e₀.toMatrix bL = M := by
      ext i j
      rw [Module.Basis.toMatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [bL, f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Finsupp.single_apply]
    rw [hmat, hMdet]
  have hvol_fund : volume (ZSpan.fundamentalDomain bL) = 1 := by
    rw [ZSpan.measure_fundamentalDomain bL volume e₀, hdet_bL, abs_one, ENNReal.ofReal_one,
      one_mul, volume_fundamentalDomain_euclideanBasis]
  let s : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (Real.sqrt 2)
  have hvol_s : volume s = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (Real.pi * 4 / 3)) := by
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 := by simp
    rw [InnerProductSpace.volume_ball_of_dim_odd hfr 0 (Real.sqrt 2)]
    rw [hfr, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg 2) 3)]
    norm_num [Nat.doubleFactorial]
  have hlt : volume (ZSpan.fundamentalDomain bL) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
      volume s := by
    rw [hvol_fund, one_mul, hvol_s, finrank_euclideanSpace_fin]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hsq2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hcube : (2.744 : ℝ) < Real.sqrt 2 ^ 3 := by
      calc (2.744 : ℝ) = 1.4 ^ 3 := by norm_num
        _ < Real.sqrt 2 ^ 3 := pow_lt_pow_left₀ hsq2 (by norm_num) (by norm_num)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hsymm : ∀ x ∈ s, -x ∈ s := by intro x hx; simpa [s] using hx
  have hconv : Convex ℝ s := convex_ball 0 (Real.sqrt 2)
  have : Countable (Submodule.span ℤ (Set.range bL)).toAddSubgroup := countable_span_range_fin bL
  obtain ⟨v, hv_ne, hv_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' bL volume) hsymm hconv hlt
  have hv_span : (v : EuclideanSpace ℝ (Fin 3)) ∈ Submodule.span ℤ (Set.range bL) := v.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
  obtain ⟨coeff, hcoeff⟩ := hv_span
  refine ⟨coeff, ?_⟩
  have h1R : (d : ℝ) * (c : ℝ) - (b : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast h1
  have h2R : (a : ℝ) * (n : ℝ) - (d : ℝ) = 1 := by exact_mod_cast h2
  have hb_ofLp : ∀ (j i : Fin 3), (bL j).ofLp i = M i j := by
    intro j i
    have h1' : e₀.repr (bL j) i = M i j := by
      fin_cases j <;> fin_cases i <;>
        simp [bL, f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Finsupp.single_apply]
    simpa [e₀, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using h1'
  have hv_norm_sq : ‖(v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ((coeff ⬝ᵥ (A *ᵥ coeff) : ℤ) : ℝ) := by
    have hv_eq : (v : EuclideanSpace ℝ (Fin 3)) =
        (coeff 0 : ℝ) • bL 0 + (coeff 1 : ℝ) • bL 1 + (coeff 2 : ℝ) • bL 2 := by
      rw [← hcoeff, Fin.sum_univ_three, Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ,
        Int.cast_smul_eq_zsmul ℝ]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hv_eq, hb_ofLp, M, A, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have hsn2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
    have hsc2 : Real.sqrt (c : ℝ) ^ 2 = (c : ℝ) := Real.sq_sqrt hcR.le
    have hkey1 : (b : ℝ) ^ 2 + (c : ℝ) = (n : ℝ) * ((a : ℝ) * (c : ℝ) - 1) := by
      nlinarith [h1R, h2R]
    have hkey2 : (d : ℝ) + 1 = (a : ℝ) * (n : ℝ) := by linarith [h2R]
    have hkey3 : (d : ℝ) ^ 2 * (c : ℝ) + (b : ℝ) ^ 2 + (n : ℝ) =
        (n : ℝ) * (c : ℝ) * ((a : ℝ) * (d : ℝ)) := by nlinarith [h1R, h2R]
    field_simp [hsn_ne, hsc_ne]
    rw [sq_abs, sq_abs, hsn2, hsc2]
    linear_combination
      ((coeff 1 : ℝ) ^ 2 * (c : ℝ) * hkey1
      - 2 * (coeff 1 : ℝ) * (coeff 2 : ℝ) * (b : ℝ) * (c : ℝ) * hkey2
      + (coeff 2 : ℝ) ^ 2 * hkey3) * (c : ℝ)
  have hlt2 : ‖(v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < 2 := by
    have h1' : ‖(v : EuclideanSpace ℝ (Fin 3))‖ < Real.sqrt 2 := by
      simpa [s, dist_zero_right] using hv_mem
    nlinarith [norm_nonneg (v : EuclideanSpace ℝ (Fin 3)), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : 0 < ‖(v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
    have hv0 : (v : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0; exact hv_ne (Subtype.ext h0)
    exact pow_pos (norm_pos_iff.mpr hv0) 2
  rw [hv_norm_sq] at hlt2 hpos
  have hposZ : (0 : ℤ) < coeff ⬝ᵥ (A *ᵥ coeff) := by exact_mod_cast hpos
  have hlt2Z : coeff ⬝ᵥ (A *ᵥ coeff) < 2 := by exact_mod_cast hlt2
  omega

/-- Positive definiteness of the explicit matrix `A`: `v ≠ 0 → 0 < vᵀ A v`. -/
private lemma quadForm3_pos {n a b c d : ℤ}
    (hn : 0 < n) (hc : 0 < c) (h1 : d * c - b ^ 2 = n) (h2 : a * n - d = 1)
    {v : Fin 3 → ℤ} (hv : v ≠ 0) :
    let A : Matrix (Fin 3) (Fin 3) ℤ :=
      !![n, b, -d; b, a * c - 1, -a * b; -d, -a * b, a * d]
    0 < v ⬝ᵥ (A *ᵥ v) := by
  intro A
  have hquad : n * c * (v ⬝ᵥ (A *ᵥ v)) =
      c * (n * v 0 + b * v 1 - d * v 2) ^ 2 + (c * v 1 - b * v 2) ^ 2 + n * v 2 ^ 2 := by
    simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have hkey1 : b ^ 2 + c = n * (a * c - 1) := by nlinarith [h1, h2]
    have hkey2 : d + 1 = a * n := by linarith [h2]
    have hkey3 : d ^ 2 * c + b ^ 2 + n = n * c * (a * d) := by nlinarith [h1, h2]
    linear_combination
      -(v 1 ^ 2 * c * hkey1)
      + 2 * v 1 * v 2 * b * c * hkey2
      - v 2 ^ 2 * hkey3
  have hnn : 0 ≤ c * (n * v 0 + b * v 1 - d * v 2) ^ 2 + (c * v 1 - b * v 2) ^ 2 + n * v 2 ^ 2 := by
    positivity
  have hne : c * (n * v 0 + b * v 1 - d * v 2) ^ 2 + (c * v 1 - b * v 2) ^ 2 + n * v 2 ^ 2 ≠ 0 := by
    intro h0
    have ha1 : 0 ≤ c * (n * v 0 + b * v 1 - d * v 2) ^ 2 := by positivity
    have ha2 : 0 ≤ (c * v 1 - b * v 2) ^ 2 := sq_nonneg _
    have ha3 : 0 ≤ n * v 2 ^ 2 := by positivity
    have h3 : n * v 2 ^ 2 = 0 := by linarith
    have hv2_sq : v 2 ^ 2 = 0 := by nlinarith
    have hv2 : v 2 = 0 := sq_eq_zero_iff.mp hv2_sq
    have h2' : (c * v 1 - b * v 2) ^ 2 = 0 := by linarith
    rw [hv2, mul_zero, sub_zero] at h2'
    have hcv1 : c * v 1 = 0 := sq_eq_zero_iff.mp h2'
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hcv1).resolve_left hc.ne'
    have h1' : c * (n * v 0 + b * v 1 - d * v 2) ^ 2 = 0 := by linarith
    rw [hv1, hv2, mul_zero, add_zero, mul_zero, sub_zero] at h1'
    have hnv0_sq : (n * v 0) ^ 2 = 0 := (mul_eq_zero.mp h1').resolve_left hc.ne'
    have hnv0 : n * v 0 = 0 := sq_eq_zero_iff.mp hnv0_sq
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hnv0).resolve_left hn.ne'
    apply hv; ext i; fin_cases i <;> assumption
  have hpos_prod : 0 < n * c * (v ⬝ᵥ (A *ᵥ v)) := by
    rw [hquad]; exact lt_of_le_of_ne hnn hne.symm
  exact pos_of_mul_pos_right hpos_prod (by positivity)

/-- Given a unimodular triple `(v₁, w₁)` with `v₁ ⬝ᵥ w₁ = 1`, construct `P ∈ SL₃(ℤ)` with first
column `v₁` and remaining columns orthogonal to `w₁`. -/
private lemma exists_sl3_split {v₁ w₁ : Fin 3 → ℤ} (hdot : v₁ ⬝ᵥ w₁ = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P.det = 1 ∧ (∀ i, P i 0 = v₁ i) ∧
      (∑ i : Fin 3, w₁ i * P i 1 = 0) ∧ (∑ i : Fin 3, w₁ i * P i 2 = 0) := by
  by_cases hg0 : w₁ 0 = 0 ∧ w₁ 1 = 0
  · obtain ⟨hw0, hw1⟩ := hg0
    let P : Matrix (Fin 3) (Fin 3) ℤ := !![v₁ 0, 1, 0; v₁ 1, 0, w₁ 2; v₁ 2, 0, 0]
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · simp [P, Matrix.det_fin_three]
      have hd : v₁ 0 * w₁ 0 + v₁ 1 * w₁ 1 + v₁ 2 * w₁ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using hdot
      rw [hw0, hw1] at hd
      linarith
    · intro i; fin_cases i <;> simp [P]
    · simp [Fin.sum_univ_three, P, hw0]
    · simp [Fin.sum_univ_three, P, hw1]
  · set g : ℤ := (Int.gcd (w₁ 0) (w₁ 1) : ℤ)
    have hg_pos : 0 < g := by
      have : Int.gcd (w₁ 0) (w₁ 1) ≠ 0 := by
        intro h
        rw [Int.gcd_eq_zero_iff] at h
        exact hg0 h
      exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero this)
    have hd0 : g ∣ w₁ 0 := Int.gcd_dvd_left (w₁ 0) (w₁ 1)
    have hd1 : g ∣ w₁ 1 := Int.gcd_dvd_right (w₁ 0) (w₁ 1)
    obtain ⟨q0, hq0⟩ := hd0
    obtain ⟨q1, hq1⟩ := hd1
    have hbez : g = w₁ 0 * Int.gcdA (w₁ 0) (w₁ 1) + w₁ 1 * Int.gcdB (w₁ 0) (w₁ 1) :=
      Int.gcd_eq_gcd_ab (w₁ 0) (w₁ 1)
    set x := Int.gcdA (w₁ 0) (w₁ 1)
    set y := Int.gcdB (w₁ 0) (w₁ 1)
    have hq_bez : q0 * x + q1 * y = 1 := by
      have : g * (q0 * x + q1 * y) = g * 1 := by
        calc g * (q0 * x + q1 * y) = (g * q0) * x + (g * q1) * y := by ring
          _ = w₁ 0 * x + w₁ 1 * y := by rw [← hq0, ← hq1]
          _ = g := hbez.symm
          _ = g * 1 := by ring
      exact mul_left_cancel₀ hg_pos.ne' this
    let P : Matrix (Fin 3) (Fin 3) ℤ :=
      !![v₁ 0, -q1, -w₁ 2 * x;
         v₁ 1,  q0, -w₁ 2 * y;
         v₁ 2,   0,  g]
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · simp [P, Matrix.det_fin_three]
      have hd : v₁ 0 * w₁ 0 + v₁ 1 * w₁ 1 + v₁ 2 * w₁ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using hdot
      linear_combination hd - v₁ 0 * hq0 - v₁ 1 * hq1 + v₁ 2 * w₁ 2 * hq_bez
    · intro i; fin_cases i <;> simp [P]
    · simp [Fin.sum_univ_three, P, hq0, hq1]; ring
    · simp [Fin.sum_univ_three, P]; linear_combination w₁ 2 * hbez

/-- Reduction of the explicit unimodular ternary matrix `A` to `I₃`, proving `n = x² + y² + z²`. -/
private lemma three_squares_of_matrix_params {n a b c d : ℤ}
    (hn : 0 < n) (hc : 0 < c) (h1 : d * c - b ^ 2 = n) (h2 : a * n - d = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![n, b, -d; b, a * c - 1, -a * b; -d, -a * b, a * d]
  have hAsymm : A.transpose = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAdet : A.det = 1 := by
    let M₀ : Matrix (Fin 3) (Fin 3) ℤ := !![a, 0, 1; 0, d, b; 1, b, c]
    have hM₀det : M₀.det = 1 := by
      simp [M₀, Matrix.det_fin_three]
      linear_combination a * h1 + h2
    have hM₀A : M₀ * A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₀, A, Matrix.mul_apply, Fin.sum_univ_three] <;>
        first | (ring; done) | linear_combination a * h1 + h2 | linear_combination -h1 | linear_combination h2
    have hprod : M₀.det * A.det = 1 := by
      rw [← Matrix.det_mul, hM₀A, Matrix.det_one]
    rw [hM₀det, one_mul] at hprod
    exact hprod
  obtain ⟨v₁, hv₁⟩ := exists_minkowski_vec3 hn hc h1 h2
  let w₁ : Fin 3 → ℤ := A *ᵥ v₁
  obtain ⟨P, hPdet, hP0, hP1, hP2⟩ := exists_sl3_split (v₁ := v₁) (w₁ := w₁) hv₁
  let A' : Matrix (Fin 3) (Fin 3) ℤ := P.transpose * A * P
  have hA'symm : A'.transpose = A' := by
    simp [A', Matrix.transpose_mul, hAsymm, Matrix.mul_assoc]
  have hA'det : A'.det = 1 := by
    simp [A', Matrix.det_mul, Matrix.det_transpose, hPdet, hAdet]
  have hA'00 : A' 0 0 = 1 := by
    have : A' 0 0 = v₁ ⬝ᵥ (A *ᵥ v₁) := by
      simp only [A', Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three, hP0]
      ring
    rw [this, hv₁]
  have hA'01 : A' 0 1 = 0 := by
    have : A' 0 1 = ∑ i : Fin 3, w₁ i * P i 1 := by
      simp only [A', w₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hP0]
      have hs01 : A 0 1 = A 1 0 := by simp [A]
      have hs02 : A 0 2 = A 2 0 := by simp [A]
      have hs12 : A 1 2 = A 2 1 := by simp [A]
      rw [hs01, hs02, hs12]; ring
    rw [this, hP1]
  have hA'02 : A' 0 2 = 0 := by
    have : A' 0 2 = ∑ i : Fin 3, w₁ i * P i 2 := by
      simp only [A', w₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hP0]
      have hs01 : A 0 1 = A 1 0 := by simp [A]
      have hs02 : A 0 2 = A 2 0 := by simp [A]
      have hs12 : A 1 2 = A 2 1 := by simp [A]
      rw [hs01, hs02, hs12]; ring
    rw [this, hP2]
  have hA'10 : A' 1 0 = 0 := by
    simpa [Matrix.transpose_apply, hA'01] using (congrFun (congrFun hA'symm 1) 0).symm
  have hA'20 : A' 2 0 = 0 := by
    simpa [Matrix.transpose_apply, hA'02] using (congrFun (congrFun hA'symm 2) 0).symm
  have hA'21 : A' 2 1 = A' 1 2 := by
    simpa [Matrix.transpose_apply] using (congrFun (congrFun hA'symm 2) 1).symm
  have hBdet : A' 1 1 * A' 2 2 - A' 1 2 ^ 2 = 1 := by
    have h := hA'det
    rw [Matrix.det_fin_three, hA'00, hA'01, hA'02, hA'10, hA'20, hA'21] at h
    linarith
  have hB11_pos : 0 < A' 1 1 := by
    let u₂ : Fin 3 → ℤ := fun i => P i 1
    have hu₂_ne : u₂ ≠ 0 := by
      intro h0
      have hdet0 : P.det = 0 := by
        rw [Matrix.det_fin_three]
        have h00 : P 0 1 = 0 := congrFun h0 0
        have h10 : P 1 1 = 0 := congrFun h0 1
        have h20 : P 2 1 = 0 := congrFun h0 2
        rw [h00, h10, h20]; ring
      omega
    have hval : A' 1 1 = u₂ ⬝ᵥ (A *ᵥ u₂) := by
      simp only [A', u₂, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three]
      ring
    rw [hval]
    exact quadForm3_pos hn hc h1 h2 hu₂_ne
  obtain ⟨p, q, hpq⟩ := exists_minkowski_vec2 hB11_pos hBdet
  set a₀ := A' 1 1
  set b₀ := A' 1 2
  set c₀ := A' 2 2
  set r := a₀ * p + b₀ * q
  set s := b₀ * p + c₀ * q
  have hprqs : p * r + q * s = 1 := by dsimp only [r, s]; linarith [hpq]
  let Q : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, p, -s; 0, q, r]
  have hQdet : Q.det = 1 := by
    simp [Q, Matrix.det_fin_three]; linarith [hprqs]
  have hQA'Q : Q.transpose * A' * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'00]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'01, hA'02]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'01, hA'02]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'10, hA'20]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'21]
      linarith [hpq]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'21]
      dsimp only [r, s, a₀, b₀, c₀]; ring
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'10, hA'20]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'21]
      dsimp only [r, s, a₀, b₀, c₀]; ring
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three, hA'21]
      dsimp only [r, s, a₀, b₀, c₀]
      linear_combination (A' 1 1 * p ^ 2 + 2 * A' 1 2 * p * q + A' 2 2 * q ^ 2) * hBdet + hpq
  let R : Matrix (Fin 3) (Fin 3) ℤ := P * Q
  have hRdet : R.det = 1 := by simp [R, Matrix.det_mul, hPdet, hQdet]
  have hRAR : R.transpose * A * R = 1 := by
    calc R.transpose * A * R = Q.transpose * (P.transpose * A * P) * Q := by
          simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q.transpose * A' * Q := rfl
      _ = 1 := hQA'Q
  let S : Matrix (Fin 3) (Fin 3) ℤ := R.adjugate
  have hSR : S * R = 1 := by
    have := Matrix.adjugate_mul R
    rwa [hRdet, one_smul] at this
  have hRS : R * S = 1 := by
    have := Matrix.mul_adjugate R
    rwa [hRdet, one_smul] at this
  have hA_eq : A = S.transpose * S := by
    calc A = (R * S).transpose * A * (R * S) := by rw [hRS, Matrix.transpose_one, one_mul, mul_one]
      _ = S.transpose * (R.transpose * A * R) * S := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S.transpose * S := by rw [hRAR, Matrix.mul_one]
  refine ⟨S 0 0, S 1 0, S 2 0, ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) hA_eq
  simp [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h00
  linarith

end MinkowskiLattice

section LegendreThreeSquares

private lemma exists_sq_mod_prime_of_jacobiSym_one {p : ℕ} (hp : p.Prime)
    {x : ℤ} (hjac : jacobiSym x p = 1) : ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 - x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hjac
  have hsq : IsSquare (x : ZMod p) := (legendreSym.eq_one_iff p (by
    intro h0
    rw [(legendreSym.eq_zero_iff p x).mpr h0] at hjac
    norm_num at hjac)).mp hjac
  obtain ⟨r, hr⟩ := hsq
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [hr, sq]

private lemma chi4_of_mod4_eq_one {k : ℕ} (hk : k % 4 = 1) : ZMod.χ₄ (k : ZMod 4) = 1 := by
  have : (k : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hk]; rfl
  rw [this]; rfl

private lemma chi4_of_mod4_eq_three {k : ℕ} (hk : k % 4 = 3) : ZMod.χ₄ (k : ZMod 4) = -1 := by
  have : (k : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hk]; rfl
  rw [this]; rfl

private lemma chi8_of_mod8_eq_three {k : ℕ} (hk : k % 8 = 3) : ZMod.χ₈ (k : ZMod 8) = -1 := by
  have : (k : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, hk]; rfl
  rw [this]; rfl

/-- Legendre's three-square theorem for all `n : ℕ` with `n % 8 ∈ {1, 2, 3}`. -/
theorem exists_sq_add_sq_add_sq_of_mod_eight {n : ℕ}
    (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by
  have hn_pos : 0 < n := by omega
  rcases hn with h1 | h2 | h3
  · -- Case n % 8 = 1
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨1, 0, 0, by norm_num⟩
    have hcop : Nat.Coprime (2 * n - 1) (4 * n) := by
      set g := Nat.gcd (2 * n - 1) (4 * n)
      have hd1 : g ∣ 2 * n - 1 := Nat.gcd_dvd_left _ _
      have hd2 : g ∣ 4 * n := Nat.gcd_dvd_right _ _
      have hrel : 2 * (2 * n - 1) + 2 = 4 * n := by omega
      have hd_two : g ∣ 2 := by
        have h1' : g ∣ 2 * (2 * n - 1) := dvd_mul_of_dvd_right hd1 2
        have h2' : g ∣ 2 * (2 * n - 1) + 2 := by rw [hrel]; exact hd2
        exact (Nat.dvd_add_right h1').mp h2'
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with hg | hg
      · exact hg
      · exfalso
        have h2div : 2 ∣ 2 * n - 1 := hg ▸ hd1
        omega
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 4 * n ≠ 0) hcop
    have hp_mod4 : p % 4 = 1 := by
      have h4 : p % 4 = (2 * n - 1) % 4 :=
        Nat.ModEq.of_dvd (show 4 ∣ 4 * n from dvd_mul_right 4 n) hp_mod
      omega
    have hp_mod_n : p + 1 ≡ 2 * n [MOD n] := by
      have hn' : p ≡ 2 * n - 1 [MOD n] :=
        Nat.ModEq.of_dvd (show n ∣ 4 * n from dvd_mul_left n 4) hp_mod
      have hadd := hn'.add_right 1
      have hsub : 2 * n - 1 + 1 = 2 * n := by omega
      rwa [hsub] at hadd
    have hndiv : n ∣ p + 1 := by
      have : (p + 1) % n = (2 * n) % n := hp_mod_n
      rw [Nat.mul_mod_left] at this
      exact Nat.dvd_of_mod_eq_zero this
    have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
    have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
    have hjac : jacobiSym (-(n : ℤ)) p = 1 := by
      rw [show -(n : ℤ) = (-1) * (n : ℤ) by ring, jacobiSym.mul_left]
      rw [jacobiSym.at_neg_one hp_odd, chi4_of_mod4_eq_one hp_mod4, one_mul]
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hn_odd hp_mod4]
      have hmodZ : (p : ℤ) ≡ (-1 : ℤ) [ZMOD (n : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        obtain ⟨k, hk⟩ := hndiv
        refine ⟨-(k : ℤ), ?_⟩
        have hkZ : (p : ℤ) + 1 = (n : ℤ) * (k : ℤ) := by exact_mod_cast hk
        linarith
      rw [jacobiSym.mod_left' hmodZ, jacobiSym.at_neg_one hn_odd,
        chi4_of_mod4_eq_one (by omega : n % 4 = 1)]
    obtain ⟨b, hb⟩ := exists_sq_mod_prime_of_jacobiSym_one hp_prime hjac
    have hdiv : (p : ℤ) ∣ b ^ 2 + (n : ℤ) := by simpa [sub_neg_eq_add] using hb
    obtain ⟨c, hc_eq⟩ := hdiv
    have hc_pos : 0 < c := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_prime.pos
      have hbn_pos : (0 : ℤ) < b ^ 2 + (n : ℤ) := by positivity
      nlinarith
    obtain ⟨a, ha_eq⟩ := hndiv
    have haZ : (a : ℤ) * (n : ℤ) - (p : ℤ) = 1 := by
      have : (p : ℤ) + 1 = (n : ℤ) * (a : ℤ) := by exact_mod_cast ha_eq
      linarith
    exact three_squares_of_matrix_params (n := (n : ℤ)) (a := (a : ℤ)) (b := b) (c := c)
      (d := (p : ℤ)) (Int.natCast_pos.mpr hn_pos) hc_pos (by linarith) haZ
  · -- Case n % 8 = 2
    set m : ℕ := n / 2
    have hn_eq : n = 2 * m := by omega
    have hm_mod4 : m % 4 = 1 := by omega
    have hm_pos : 0 < m := by omega
    have hcop : Nat.Coprime (4 * m - 1) (8 * m) := by
      set g := Nat.gcd (4 * m - 1) (8 * m)
      have hd1 : g ∣ 4 * m - 1 := Nat.gcd_dvd_left _ _
      have hd2 : g ∣ 8 * m := Nat.gcd_dvd_right _ _
      have hrel : 2 * (4 * m - 1) + 2 = 8 * m := by omega
      have hd_two : g ∣ 2 := by
        have h1' : g ∣ 2 * (4 * m - 1) := dvd_mul_of_dvd_right hd1 2
        have h2' : g ∣ 2 * (4 * m - 1) + 2 := by rw [hrel]; exact hd2
        exact (Nat.dvd_add_right h1').mp h2'
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with hg | hg
      · exact hg
      · exfalso
        have h2div : 2 ∣ 4 * m - 1 := hg ▸ hd1
        omega
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 8 * m ≠ 0) hcop
    have hp_mod8 : p % 8 = 3 := by
      have h8 : p % 8 = (4 * m - 1) % 8 :=
        Nat.ModEq.of_dvd (show 8 ∣ 8 * m from dvd_mul_right 8 m) hp_mod
      omega
    have hndiv : n ∣ p + 1 := by
      have h2m : p ≡ 4 * m - 1 [MOD (2 * m)] :=
        Nat.ModEq.of_dvd (show 2 * m ∣ 8 * m from ⟨4, by ring⟩) hp_mod
      have hadd := h2m.add_right 1
      have hsub : 4 * m - 1 + 1 = 2 * (2 * m) := by omega
      rw [hsub] at hadd
      have hrem : (p + 1) % (2 * m) = (2 * (2 * m)) % (2 * m) := hadd
      rw [Nat.mul_mod_left] at hrem
      rw [hn_eq]; exact Nat.dvd_of_mod_eq_zero hrem
    have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
    have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
    have hjac : jacobiSym (-(n : ℤ)) p = 1 := by
      have hcast : -(n : ℤ) = (-1) * 2 * (m : ℤ) := by omega
      rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left]
      have hneg1 : jacobiSym (-1) p = -1 := by
        rw [jacobiSym.at_neg_one hp_odd, chi4_of_mod4_eq_three (by omega : p % 4 = 3)]
      have htwo : jacobiSym 2 p = -1 := by
        rw [jacobiSym.at_two hp_odd, chi8_of_mod8_eq_three hp_mod8]
      have hm_sym : jacobiSym (m : ℤ) p = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hm_mod4 hp_odd]
        have hmodZ : (p : ℤ) ≡ (-1 : ℤ) [ZMOD (m : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          obtain ⟨k, hk⟩ := hndiv
          refine ⟨-(2 * (k : ℤ)), ?_⟩
          have hkZ : (p : ℤ) + 1 = 2 * (m : ℤ) * (k : ℤ) := by
            rw [hn_eq] at hk; exact_mod_cast hk
          linarith
        rw [jacobiSym.mod_left' hmodZ, jacobiSym.at_neg_one hm_odd, chi4_of_mod4_eq_one hm_mod4]
      rw [hneg1, htwo, hm_sym]; norm_num
    obtain ⟨b, hb⟩ := exists_sq_mod_prime_of_jacobiSym_one hp_prime hjac
    have hdiv : (p : ℤ) ∣ b ^ 2 + (n : ℤ) := by simpa [sub_neg_eq_add] using hb
    obtain ⟨c, hc_eq⟩ := hdiv
    have hc_pos : 0 < c := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_prime.pos
      have hbn_pos : (0 : ℤ) < b ^ 2 + (n : ℤ) := by positivity
      nlinarith
    obtain ⟨a, ha_eq⟩ := hndiv
    have haZ : (a : ℤ) * (n : ℤ) - (p : ℤ) = 1 := by
      have : (p : ℤ) + 1 = (n : ℤ) * (a : ℤ) := by exact_mod_cast ha_eq
      linarith
    exact three_squares_of_matrix_params (n := (n : ℤ)) (a := (a : ℤ)) (b := b) (c := c)
      (d := (p : ℤ)) (Int.natCast_pos.mpr hn_pos) hc_pos (by linarith) haZ
  · -- Case n % 8 = 3
    set r : ℕ := (n - 1) / 2
    have hr_rel : 2 * r + 1 = n := by omega
    have hcop : Nat.Coprime r n := by
      set g := Nat.gcd r n
      have hd1 : g ∣ r := Nat.gcd_dvd_left _ _
      have hd2 : g ∣ n := Nat.gcd_dvd_right _ _
      have hd_one : g ∣ 1 := by
        have h1' : g ∣ 2 * r := dvd_mul_of_dvd_right hd1 2
        have h2' : g ∣ 2 * r + 1 := by rw [hr_rel]; exact hd2
        exact (Nat.dvd_add_right h1').mp h2'
      rw [Nat.coprime_iff_gcd_eq_one]
      exact Nat.dvd_one.mp hd_one
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : n ≠ 0) hcop
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
    have hndiv : n ∣ 2 * p + 1 := by
      have hadd := (hp_mod.mul_left 2).add_right 1
      rw [hr_rel] at hadd
      have hrem : (2 * p + 1) % n = n % n := hadd
      rw [Nat.mod_self] at hrem
      exact Nat.dvd_of_mod_eq_zero hrem
    have h2p_mod : (2 * (p : ℤ)) ≡ (-1 : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨k, hk⟩ := hndiv
      refine ⟨-(k : ℤ), ?_⟩
      have hkZ : 2 * (p : ℤ) + 1 = (n : ℤ) * (k : ℤ) := by exact_mod_cast hk
      linarith
    have hjac : jacobiSym (-(n : ℤ)) p = 1 := by
      rw [show -(n : ℤ) = (-1) * (n : ℤ) by ring, jacobiSym.mul_left]
      rw [jacobiSym.at_neg_one hp_odd]
      have hmul2 : jacobiSym 2 n * jacobiSym (p : ℤ) n = -1 := by
        rw [← jacobiSym.mul_left, jacobiSym.mod_left' h2p_mod, jacobiSym.at_neg_one hn_odd,
          chi4_of_mod4_eq_three (by omega : n % 4 = 3)]
      have h2n : jacobiSym 2 n = -1 := by
        rw [jacobiSym.at_two hn_odd, chi8_of_mod8_eq_three h3]
      have hpn : jacobiSym (p : ℤ) n = 1 := by rw [h2n] at hmul2; omega
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
        have := Nat.odd_iff.mp hp_odd; omega
      rcases hp_mod4 with hp1 | hp3
      · rw [chi4_of_mod4_eq_one hp1, one_mul,
          jacobiSym.quadratic_reciprocity_one_mod_four' hn_odd hp1, hpn]
      · rw [chi4_of_mod4_eq_three hp3,
          jacobiSym.quadratic_reciprocity_three_mod_four (by omega : n % 4 = 3) hp3, hpn]
        norm_num
    obtain ⟨b₀, hb₀⟩ := exists_sq_mod_prime_of_jacobiSym_one hp_prime hjac
    have hdiv0 : (p : ℤ) ∣ b₀ ^ 2 + (n : ℤ) := by simpa [sub_neg_eq_add] using hb₀
    let b : ℤ := if b₀ % 2 = 1 then b₀ else b₀ + (p : ℤ)
    have hb_odd : b % 2 = 1 := by
      have hp2 : (p : ℤ) % 2 = 1 := by have := Nat.odd_iff.mp hp_odd; omega
      dsimp only [b]; split_ifs <;> omega
    have hdiv_p : (p : ℤ) ∣ b ^ 2 + (n : ℤ) := by
      dsimp only [b]; split_ifs
      · exact hdiv0
      · have : (b₀ + (p : ℤ)) ^ 2 + (n : ℤ) =
            (b₀ ^ 2 + (n : ℤ)) + (p : ℤ) * (2 * b₀ + (p : ℤ)) := by ring
        rw [this]
        exact dvd_add hdiv0 (dvd_mul_right _ _)
    have hdiv_2 : (2 : ℤ) ∣ b ^ 2 + (n : ℤ) := by
      have hsq : b ^ 2 % 2 = 1 := by
        have : b = 2 * (b / 2) + 1 := by omega
        rw [this]; ring_nf; omega
      omega
    have hdiv_2p : (2 * (p : ℤ)) ∣ b ^ 2 + (n : ℤ) := by
      have hcop2p : IsCoprime (2 : ℤ) (p : ℤ) := by
        exact_mod_cast (Nat.prime_two.coprime_iff_not_dvd.mpr (by
          have := Nat.odd_iff.mp hp_odd; omega))
      exact hcop2p.mul_dvd hdiv_2 hdiv_p
    obtain ⟨c, hc_eq⟩ := hdiv_2p
    have hc_pos : 0 < c := by
      have hp_pos : (0 : ℤ) < 2 * (p : ℤ) := by positivity
      have hbn_pos : (0 : ℤ) < b ^ 2 + (n : ℤ) := by positivity
      nlinarith
    obtain ⟨a, ha_eq⟩ := hndiv
    have haZ : (a : ℤ) * (n : ℤ) - 2 * (p : ℤ) = 1 := by
      have : 2 * (p : ℤ) + 1 = (n : ℤ) * (a : ℤ) := by exact_mod_cast ha_eq
      linarith
    exact three_squares_of_matrix_params (n := (n : ℤ)) (a := (a : ℤ)) (b := b) (c := c)
      (d := 2 * (p : ℤ)) (Int.natCast_pos.mpr hn_pos) hc_pos (by linarith) haZ

end LegendreThreeSquares

section NonemptyEmbeddings

private lemma odd_of_sq_add_sq_add_sq_mod8_eq3 {x y z : ℤ}
    (h : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 3) : x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have hsq : ∀ t : ℤ, (t % 2 = 0 → t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 4) ∧
      (t % 2 = 1 → t ^ 2 % 8 = 1) := by
    intro t
    have hcases : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
        t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
    have hm : t ^ 2 % 8 = (t % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
    rw [hm]
    rcases hcases with c | c | c | c | c | c | c | c <;> simp [c] <;> omega
  have hx := hsq x; have hy := hsq y; have hz := hsq z
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hz2 : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1 <;> rcases hz2 with hz0 | hz1
  · rcases hx.1 hx0 with a | a <;> rcases hy.1 hy0 with b | b <;> rcases hz.1 hz0 with c | c <;> omega
  · rcases hx.1 hx0 with a | a <;> rcases hy.1 hy0 with b | b <;> have c := hz.2 hz1 <;> omega
  · rcases hx.1 hx0 with a | a <;> have b := hy.2 hy1 <;> rcases hz.1 hz0 with c | c <;> omega
  · rcases hx.1 hx0 with a | a <;> have b := hy.2 hy1 <;> have c := hz.2 hz1 <;> omega
  · have a := hx.2 hx1; rcases hy.1 hy0 with b | b <;> rcases hz.1 hz0 with c | c <;> omega
  · have a := hx.2 hx1; rcases hy.1 hy0 with b | b <;> have c := hz.2 hz1 <;> omega
  · have a := hx.2 hx1; have b := hy.2 hy1; rcases hz.1 hz0 with c | c <;> omega
  · exact ⟨hx1, hy1, hz1⟩

/-- Every `n ≡ 3 (mod 8)` has at least one embedding in `embSet .Rw n a` for some `a`. -/
theorem exists_embSet_Rw_nonempty {n : ℕ} (hn : n % 8 = 3) :
    ∃ a : Fin (OrderKind.classNum .Rw), (embSet .Rw n a).Nonempty := by
  obtain ⟨x, y, z, hxyz⟩ := exists_sq_add_sq_add_sq_of_mod_eight (n := n) (Or.inr (Or.inr hn))
  obtain ⟨hx_odd, hy_odd, hz_odd⟩ := odd_of_sq_add_sq_add_sq_mod8_eq3 (x := x) (y := y) (z := z)
    (by omega)
  have hsq32 : ((x % 16) ^ 2 + (y % 16) ^ 2 + (z % 16) ^ 2) % 32 = ((n % 32 : ℕ) : ℤ) := by
    have hmod : ∀ t : ℤ, t ^ 2 % 32 = (t % 16) ^ 2 % 32 := by
      intro t
      have hq : t = 16 * (t / 16) + t % 16 := by omega
      have hsq : t ^ 2 = (t % 16) ^ 2 + 32 * ((t / 16) * (8 * (t / 16) + t % 16)) := by
        calc t ^ 2 = (16 * (t / 16) + t % 16) ^ 2 := by rw [← hq]
          _ = (t % 16) ^ 2 + 32 * ((t / 16) * (8 * (t / 16) + t % 16)) := by ring
      rw [hsq, Int.add_mul_emod_self_left]
    have h1 := hmod x; have h2 := hmod y; have h3 := hmod z
    omega
  let signedPerms : ℤ → ℤ → ℤ → List (ℤ × ℤ × ℤ) := fun u v w =>
    let signs : List (ℤ × ℤ × ℤ) :=
      [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
    let perms : List (ℤ × ℤ × ℤ) := [(u,v,w),(v,w,u),(w,u,v)]
    perms.flatMap fun p => signs.map fun ε => (ε.1 * p.1, ε.2.1 * p.2.1, ε.2.2 * p.2.2)
  have hdec : ∀ m ∈ ([3, 11, 19, 27] : List ℕ),
      ∀ B ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ),
      ∀ C ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ),
      ∀ D ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ),
      (B ^ 2 + C ^ 2 + D ^ 2) % 32 = (m : ℤ) →
      ∃ p ∈ signedPerms B C D,
        ((p.1 : ZMod 8) = OrderKind.localParam .Rw m ∧
         (p.2.1 : ZMod 8) = OrderKind.localParam .Rw m ∧
         (p.2.2 : ZMod 8) = OrderKind.localParam .Rw m) ∨
        ((p.1 : ZMod 8) = 5 * OrderKind.localParam .Rw m ∧
         (p.2.1 : ZMod 8) = 7 * OrderKind.localParam .Rw m ∧
         (p.2.2 : ZMod 8) = 3 * OrderKind.localParam .Rw m) := by
    decide
  have hmem16 : ∀ t : ℤ, t % 2 = 1 → t % 16 ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ) := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨p, hp_mem, hp_cond⟩ := hdec (n % 32)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (x % 16) (hmem16 x hx_odd) (y % 16) (hmem16 y hy_odd) (z % 16) (hmem16 z hz_odd) hsq32
  have hlift : ∃ q ∈ signedPerms x y z,
      (q.1 : ZMod 8) = (p.1 : ZMod 8) ∧ (q.2.1 : ZMod 8) = (p.2.1 : ZMod 8) ∧
      (q.2.2 : ZMod 8) = (p.2.2 : ZMod 8) := by
    have hcast : ∀ t : ℤ, ((t % 16 : ℤ) : ZMod 8) = (t : ZMod 8) := by
      intro t; rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; exact ⟨2 * (t / 16), by omega⟩
    simp only [signedPerms, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hp_mem ⊢
    obtain ⟨perm, hperm, ε, hε, rfl⟩ := hp_mem
    rcases hperm with rfl | rfl | rfl
    · refine ⟨_, ⟨(x, y, z), Or.inl rfl, ε, hε, rfl⟩, ?_, ?_, ?_⟩ <;> simp [hcast]
    · refine ⟨_, ⟨(y, z, x), Or.inr (Or.inl rfl), ε, hε, rfl⟩, ?_, ?_, ?_⟩ <;> simp [hcast]
    · refine ⟨_, ⟨(z, x, y), Or.inr (Or.inr rfl), ε, hε, rfl⟩, ?_, ?_, ?_⟩ <;> simp [hcast]
  obtain ⟨⟨b, c, d⟩, hq_mem, hqb, hqc, hqd⟩ := hlift
  have hq_sq : b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
    simp only [signedPerms, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hq_mem
    obtain ⟨perm, hperm, ε, hε, heq⟩ := hq_mem
    rcases hperm with rfl | rfl | rfl <;>
      rcases hε with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        linarith
  have hq_odd : b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 := by
    simp only [signedPerms, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hq_mem
    obtain ⟨perm, hperm, ε, hε, heq⟩ := hq_mem
    rcases hperm with rfl | rfl | rfl <;>
      rcases hε with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        omega
  have hlp : OrderKind.localParam .Rw (n % 32) = OrderKind.localParam .Rw n := by
    simp [OrderKind.localParam]
  rw [hlp, ← hqb, ← hqc, ← hqd] at hp_cond
  have hnorm : 4 * (Hurwitz.ofHalfOdd b c d).norm = (n : ℤ) + 1 := by
    rw [Hurwitz.four_mul_norm_ofHalfOdd hq_odd.1 hq_odd.2.1 hq_odd.2.2]
    linarith
  rcases hp_cond with h0 | h1
  · refine ⟨0, Hurwitz.ofHalfOdd b c d, ?_⟩
    refine ⟨Hurwitz.trace_ofHalfOdd hq_odd.2.2, hnorm, ?_⟩
    rw [OrderKind.inTarget8_Rw_iff hn hq_odd.1 hq_odd.2.1 hq_odd.2.2 hq_sq 0]
    simpa using h0
  · refine ⟨1, Hurwitz.ofHalfOdd b c d, ?_⟩
    refine ⟨Hurwitz.trace_ofHalfOdd hq_odd.2.2, hnorm, ?_⟩
    rw [OrderKind.inTarget8_Rw_iff hn hq_odd.1 hq_odd.2.1 hq_odd.2.2 hq_sq 1]
    simp [OrderKind.classNum, h1]

private lemma lift_signedPerms8 (x y z : ℤ) (p : ZMod 8 × ZMod 8 × ZMod 8)
    (hp : p ∈ let signs : List (ZMod 8 × ZMod 8 × ZMod 8) :=
        [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
      let perms : List (ZMod 8 × ZMod 8 × ZMod 8) :=
        [((x : ZMod 8),(y : ZMod 8),(z : ZMod 8)),((y : ZMod 8),(z : ZMod 8),(x : ZMod 8)),
         ((z : ZMod 8),(x : ZMod 8),(y : ZMod 8))]
      perms.flatMap fun q => signs.map fun ε => (ε.1 * q.1, ε.2.1 * q.2.1, ε.2.2 * q.2.2)) :
    ∃ b c d : ℤ, b ^ 2 + c ^ 2 + d ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      (b : ZMod 8) = p.1 ∧ (c : ZMod 8) = p.2.1 ∧ (d : ZMod 8) = p.2.2 := by
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨perm, hperm, ε, hε, rfl⟩ := hp
  rcases hperm with rfl | rfl | rfl <;>
    rcases hε with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨x, y, z, by ring, by simp, by simp, by simp⟩
  · exact ⟨x, y, -z, by ring, by simp, by simp, by simp⟩
  · exact ⟨x, -y, z, by ring, by simp, by simp, by simp⟩
  · exact ⟨x, -y, -z, by ring, by simp, by simp, by simp⟩
  · exact ⟨-x, y, z, by ring, by simp, by simp, by simp⟩
  · exact ⟨-x, y, -z, by ring, by simp, by simp, by simp⟩
  · exact ⟨-x, -y, z, by ring, by simp, by simp, by simp⟩
  · exact ⟨-x, -y, -z, by ring, by simp, by simp, by simp⟩
  · exact ⟨y, z, x, by ring, by simp, by simp, by simp⟩
  · exact ⟨y, z, -x, by ring, by simp, by simp, by simp⟩
  · exact ⟨y, -z, x, by ring, by simp, by simp, by simp⟩
  · exact ⟨y, -z, -x, by ring, by simp, by simp, by simp⟩
  · exact ⟨-y, z, x, by ring, by simp, by simp, by simp⟩
  · exact ⟨-y, z, -x, by ring, by simp, by simp, by simp⟩
  · exact ⟨-y, -z, x, by ring, by simp, by simp, by simp⟩
  · exact ⟨-y, -z, -x, by ring, by simp, by simp, by simp⟩
  · exact ⟨z, x, y, by ring, by simp, by simp, by simp⟩
  · exact ⟨z, x, -y, by ring, by simp, by simp, by simp⟩
  · exact ⟨z, -x, y, by ring, by simp, by simp, by simp⟩
  · exact ⟨z, -x, -y, by ring, by simp, by simp, by simp⟩
  · exact ⟨-z, x, y, by ring, by simp, by simp, by simp⟩
  · exact ⟨-z, x, -y, by ring, by simp, by simp, by simp⟩
  · exact ⟨-z, -x, y, by ring, by simp, by simp, by simp⟩
  · exact ⟨-z, -x, -y, by ring, by simp, by simp, by simp⟩

private lemma sq_mod16_eq_zmod8_val (t : ℤ) : t ^ 2 % 16 = ((t : ZMod 8).val : ℤ) ^ 2 % 16 := by
  have hv : ((t : ZMod 8).val : ℤ) = t % 8 := by
    have := ZMod.val_intCast t (n := 8)
    omega
  rw [hv]
  have hq : t = 8 * (t / 8) + t % 8 := by omega
  have : t ^ 2 = (t % 8) ^ 2 + 16 * ((t / 8) * (4 * (t / 8) + t % 8)) := by
    calc t ^ 2 = (8 * (t / 8) + t % 8) ^ 2 := by rw [← hq]
      _ = (t % 8) ^ 2 + 16 * ((t / 8) * (4 * (t / 8) + t % 8)) := by ring
  rw [this, Int.add_mul_emod_self_left]

/-- Every `n ≡ 1 (mod 8)` has at least one embedding in `embSet .Ri n a` for some `a`. -/
theorem exists_embSet_Ri_nonempty {n : ℕ} (hn : n % 8 = 1) :
    ∃ a : Fin (OrderKind.classNum .Ri), (embSet .Ri n a).Nonempty := by
  obtain ⟨x, y, z, hxyz⟩ := exists_sq_add_sq_add_sq_of_mod_eight (n := n) (Or.inl hn)
  have h16 : ((((x : ZMod 8).val : ℤ) ^ 2 + ((y : ZMod 8).val : ℤ) ^ 2 +
      ((z : ZMod 8).val : ℤ) ^ 2) % 16) = (n % 16 : ℤ) := by
    have h1 := sq_mod16_eq_zmod8_val x
    have h2 := sq_mod16_eq_zmod8_val y
    have h3 := sq_mod16_eq_zmod8_val z
    omega
  let signedPerms8 : ZMod 8 → ZMod 8 → ZMod 8 → List (ZMod 8 × ZMod 8 × ZMod 8) := fun u v w =>
    let signs : List (ZMod 8 × ZMod 8 × ZMod 8) :=
      [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
    let perms : List (ZMod 8 × ZMod 8 × ZMod 8) := [(u,v,w),(v,w,u),(w,u,v)]
    perms.flatMap fun p => signs.map fun ε => (ε.1 * p.1, ε.2.1 * p.2.1, ε.2.2 * p.2.2)
  let okRi : ZMod 8 → ZMod 8 × ZMod 8 × ZMod 8 → Bool := fun s0 p =>
    (p.1 == s0 && ((p.2.1 == 0 && p.2.2 == 0) || (p.2.1 == 4 && p.2.2 == 4))) ||
    (p.2.1 == 4 - s0 && ((p.1 == 2 && p.2.2 == 6) || (p.1 == 6 && p.2.2 == 2))) ||
    (p.2.1 == 4 - s0 && ((p.1 == 2 && p.2.2 == 2) || (p.1 == 6 && p.2.2 == 6))) ||
    (p.1 == s0 && ((p.2.1 == 0 && p.2.2 == 4) || (p.2.1 == 4 && p.2.2 == 0)))
  have hdec : ∀ s0 ∈ ([1, 3] : List (ZMod 8)),
      ∀ (B C D : ZMod 8),
      (((B.val : ℤ) ^ 2 + (C.val : ℤ) ^ 2 + (D.val : ℤ) ^ 2) % 16 = (s0.val : ℤ) ^ 2) →
      (signedPerms8 B C D).any (okRi s0) = true := by
    decide
  have hs : OrderKind.localParam .Ri n = 1 ∨ OrderKind.localParam .Ri n = 3 := by
    simp only [OrderKind.localParam]; split_ifs <;> simp
  have hsq_s : ((OrderKind.localParam .Ri n).val : ℤ) ^ 2 = (n % 16 : ℤ) := by
    simp only [OrderKind.localParam]
    split_ifs with h16_1
    · have h1' : ((1 : ZMod 8).val : ℤ) = 1 := rfl
      rw [h1']; omega
    · have h3' : ((3 : ZMod 8).val : ℤ) = 3 := rfl
      rw [h3']; omega
  have hany := hdec (OrderKind.localParam .Ri n) (by simp [hs])
    (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) (by rw [h16, hsq_s])
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp_mem, hp_ok⟩ := hany
  obtain ⟨b, c, d, hq_sq, hqb, hqc, hqd⟩ := lift_signedPerms8 x y z p hp_mem
  have hp_cond :
      (p.1 = OrderKind.localParam .Ri n ∧ ((p.2.1 = 0 ∧ p.2.2 = 0) ∨ (p.2.1 = 4 ∧ p.2.2 = 4))) ∨
      (p.2.1 = 4 - OrderKind.localParam .Ri n ∧ ((p.1 = 2 ∧ p.2.2 = 6) ∨ (p.1 = 6 ∧ p.2.2 = 2))) ∨
      (p.2.1 = 4 - OrderKind.localParam .Ri n ∧ ((p.1 = 2 ∧ p.2.2 = 2) ∨ (p.1 = 6 ∧ p.2.2 = 6))) ∨
      (p.1 = OrderKind.localParam .Ri n ∧ ((p.2.1 = 0 ∧ p.2.2 = 4) ∨ (p.2.1 = 4 ∧ p.2.2 = 0))) := by
    simpa [okRi, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using hp_ok
  rcases hp_cond with hc0 | hc1 | hc2 | hc3
  · refine ⟨0, Hurwitz.ofPureInt b c d, ?_, ?_, ?_⟩
    · simp [Hurwitz.ofPureInt, Hurwitz.ofLipschitz, Hurwitz.trace]
    · simp only [Hurwitz.norm_ofPureInt]; linarith
    · rw [OrderKind.inTarget8_Ri_iff hs b c d 0, hqb, hqc, hqd]; simpa using hc0
  · refine ⟨1, Hurwitz.ofPureInt b c d, ?_, ?_, ?_⟩
    · simp [Hurwitz.ofPureInt, Hurwitz.ofLipschitz, Hurwitz.trace]
    · simp only [Hurwitz.norm_ofPureInt]; linarith
    · rw [OrderKind.inTarget8_Ri_iff hs b c d 1, hqb, hqc, hqd]; simpa [OrderKind.classNum] using hc1
  · refine ⟨2, Hurwitz.ofPureInt b c d, ?_, ?_, ?_⟩
    · simp [Hurwitz.ofPureInt, Hurwitz.ofLipschitz, Hurwitz.trace]
    · simp only [Hurwitz.norm_ofPureInt]; linarith
    · rw [OrderKind.inTarget8_Ri_iff hs b c d 2, hqb, hqc, hqd]; simpa [OrderKind.classNum] using hc2
  · refine ⟨3, Hurwitz.ofPureInt b c d, ?_, ?_, ?_⟩
    · simp [Hurwitz.ofPureInt, Hurwitz.ofLipschitz, Hurwitz.trace]
    · simp only [Hurwitz.norm_ofPureInt]; linarith
    · rw [OrderKind.inTarget8_Ri_iff hs b c d 3, hqb, hqc, hqd]; simpa [OrderKind.classNum] using hc3

/-- Every `n ≡ 2 (mod 16)` has at least one embedding in `embSet .Rs2 n a` for some `a`. -/
theorem exists_embSet_Rs2_nonempty {n : ℕ} (hn : n % 16 = 2) :
    ∃ a : Fin (OrderKind.classNum .Rs2), (embSet .Rs2 n a).Nonempty := by
  obtain ⟨x, y, z, hxyz⟩ := exists_sq_add_sq_add_sq_of_mod_eight (n := n) (Or.inr (Or.inl (by omega)))
  have h16 : ((((x : ZMod 8).val : ℤ) ^ 2 + ((y : ZMod 8).val : ℤ) ^ 2 +
      ((z : ZMod 8).val : ℤ) ^ 2) % 16) = 2 := by
    have h1 := sq_mod16_eq_zmod8_val x
    have h2 := sq_mod16_eq_zmod8_val y
    have h3 := sq_mod16_eq_zmod8_val z
    omega
  let signedPerms8 : ZMod 8 → ZMod 8 → ZMod 8 → List (ZMod 8 × ZMod 8 × ZMod 8) := fun u v w =>
    let signs : List (ZMod 8 × ZMod 8 × ZMod 8) :=
      [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
    let perms : List (ZMod 8 × ZMod 8 × ZMod 8) := [(u,v,w),(v,w,u),(w,u,v)]
    perms.flatMap fun p => signs.map fun ε => (ε.1 * p.1, ε.2.1 * p.2.1, ε.2.2 * p.2.2)
  have hdec : ∀ s0 ∈ ([1, 3] : List (ZMod 8)), ∀ (B C D : ZMod 8),
      (((B.val : ℤ) ^ 2 + (C.val : ℤ) ^ 2 + (D.val : ℤ) ^ 2) % 16 = 2) →
      ∃ p ∈ signedPerms8 B C D, ∃ a : Fin (OrderKind.classNum .Rs2),
        if a.val = 0 then (p.1 = s0 ∧ p.2.1 = s0 ∧ p.2.2 = 0) ∨
          (p.1 = s0 + 4 ∧ p.2.1 = s0 + 4 ∧ p.2.2 = 0)
        else (p.1 = 4 ∧ p.2.1 = s0 ∧ p.2.2 = -s0) ∨
          (p.1 = 4 ∧ p.2.1 = s0 + 4 ∧ p.2.2 = -s0 + 4) := by
    decide
  have hs : OrderKind.localParam .Rs2 n = 1 ∨ OrderKind.localParam .Rs2 n = 3 := by
    simp only [OrderKind.localParam]; split_ifs <;> simp
  obtain ⟨p, hp_mem, a, ha_cond⟩ := hdec (OrderKind.localParam .Rs2 n) (by simp [hs])
    (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) h16
  obtain ⟨b, c, d, hq_sq, hqb, hqc, hqd⟩ := lift_signedPerms8 x y z p hp_mem
  refine ⟨a, Hurwitz.ofPureInt b c d, ?_, ?_, ?_⟩
  · simp [Hurwitz.ofPureInt, Hurwitz.ofLipschitz, Hurwitz.trace]
  · simp only [Hurwitz.norm_ofPureInt]; linarith
  · rw [OrderKind.inTarget8_Rs2_iff hs b c d a, hqb, hqc, hqd]
    exact ha_cond

/-- Every `n ≡ 10 (mod 16)` has at least one embedding in `embSet .Rs10 n a` for some `a`. -/
theorem exists_embSet_Rs10_nonempty {n : ℕ} (hn : n % 16 = 10) :
    ∃ a : Fin (OrderKind.classNum .Rs10), (embSet .Rs10 n a).Nonempty := by
  obtain ⟨x, y, z, hxyz⟩ := exists_sq_add_sq_add_sq_of_mod_eight (n := n) (Or.inr (Or.inl (by omega)))
  have h16 : ((((x : ZMod 8).val : ℤ) ^ 2 + ((y : ZMod 8).val : ℤ) ^ 2 +
      ((z : ZMod 8).val : ℤ) ^ 2) % 16) = 10 := by
    have h1 := sq_mod16_eq_zmod8_val x
    have h2 := sq_mod16_eq_zmod8_val y
    have h3 := sq_mod16_eq_zmod8_val z
    omega
  let signedPerms8 : ZMod 8 → ZMod 8 → ZMod 8 → List (ZMod 8 × ZMod 8 × ZMod 8) := fun u v w =>
    let signs : List (ZMod 8 × ZMod 8 × ZMod 8) :=
      [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
    let perms : List (ZMod 8 × ZMod 8 × ZMod 8) := [(u,v,w),(v,w,u),(w,u,v)]
    perms.flatMap fun p => signs.map fun ε => (ε.1 * p.1, ε.2.1 * p.2.1, ε.2.2 * p.2.2)
  have hdec : ∀ s0 ∈ ([1, 3] : List (ZMod 8)), ∀ (B C D : ZMod 8),
      (((B.val : ℤ) ^ 2 + (C.val : ℤ) ^ 2 + (D.val : ℤ) ^ 2) % 16 = 10) →
      ∃ p ∈ signedPerms8 B C D, ∃ a : Fin (OrderKind.classNum .Rs10),
        if a.val = 0 then (p.1 = s0 ∧ p.2.1 = 3 * s0 ∧ p.2.2 = 0) ∨
          (p.1 = s0 + 4 ∧ p.2.1 = 3 * s0 + 4 ∧ p.2.2 = 0)
        else (p.1 = 4 ∧ p.2.1 = s0 ∧ p.2.2 = 3 * s0) ∨
          (p.1 = 4 ∧ p.2.1 = s0 + 4 ∧ p.2.2 = 3 * s0 + 4) := by
    decide
  have hs : OrderKind.localParam .Rs10 n = 1 ∨ OrderKind.localParam .Rs10 n = 3 := by
    simp only [OrderKind.localParam]; split_ifs <;> simp
  obtain ⟨p, hp_mem, a, ha_cond⟩ := hdec (OrderKind.localParam .Rs10 n) (by simp [hs])
    (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) h16
  obtain ⟨b, c, d, hq_sq, hqb, hqc, hqd⟩ := lift_signedPerms8 x y z p hp_mem
  refine ⟨a, Hurwitz.ofPureInt b c d, ?_, ?_, ?_⟩
  · simp [Hurwitz.ofPureInt, Hurwitz.ofLipschitz, Hurwitz.trace]
  · simp only [Hurwitz.norm_ofPureInt]; linarith
  · rw [OrderKind.inTarget8_Rs10_iff hs b c d a, hqb, hqc, hqd]
    exact ha_cond

end NonemptyEmbeddings

end Conjectures.MathEncyclopedia.TunnellConverseOdd
