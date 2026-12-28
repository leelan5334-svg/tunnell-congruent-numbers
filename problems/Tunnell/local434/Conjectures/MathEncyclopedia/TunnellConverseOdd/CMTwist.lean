import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMFricke
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussianHecke
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Shimura Quadratic Twists of `fCM` and `fCM2` and Root-Number `-1` Vanishing

For any odd squarefree `m : ℕ`, we construct:
- `fCongruentOdd m : CuspForm (Gamma0 (32 * m ^ 2)) 2` (`fCM ⊗ jacobiChar m`), attached to `E_m`;
- `fCongruentEven m : CuspForm (Gamma0 (64 * m ^ 2)) 2` (`fCM2 ⊗ jacobiChar m`), attached to `E_{2 m}`.

We prove:
1. `isPrimitive_jacobiChar` and `gaussSum_jacobiChar_ne_zero` for odd squarefree `m`.
2. `twistCuspForm`: general Shimura twist of a weight-2 cusp form on `Γ_0(N)` by `jacobiChar m`,
   with exact Fourier expansion (`qExpansion_twistCuspForm_coeff`) and Fricke involution
   (`twistCuspForm_fricke`).
3. Full Hecke multiplicativity, Euler recurrence, and Ramanujan bound for `congruentCoeff n`.
4. `L_fCongruentOdd_one_eq_zero_of_mod_eight` (`m % 8 = 5 ∨ m % 8 = 7`) and
   `L_fCongruentEven_one_eq_zero_of_mod_four` (`m % 4 = 3`, i.e., `2 * m % 8 = 6`).
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

/-! ### Primitive Jacobi Dirichlet character for odd squarefree modulus -/

/-- The quadratic Dirichlet character `u ↦ (u / m)` modulo `m`. -/
noncomputable def jacobiChar (m : ℕ) [NeZero m] : DirichletCharacter ℂ m where
  toFun u := (jacobiSym (u.val : ℤ) m : ℂ)
  map_one' := by
    by_cases hm : m = 1
    · subst hm
      have h0 : (1 : ZMod 1).val = 0 := by decide
      simp [h0]
    · have : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
      simp [ZMod.val_one]
  map_mul' x y := by
    rw [← Int.cast_mul, ← jacobiSym.mul_left]
    congr 1
    have hmod : ((x * y).val : ℤ) ≡ (x.val : ℤ) * (y.val : ℤ) [ZMOD (m : ℤ)] := by
      rw [ZMod.val_mul]
      exact_mod_cast (Nat.mod_modEq (x.val * y.val) m)
    exact jacobiSym.mod_left' hmod
  map_nonunit' x hx := by
    have hncop : ¬ Nat.Coprime x.val m := by
      intro hcop
      apply hx
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.isUnit_iff_coprime x.val m).mpr hcop
    have hzero : jacobiSym (x.val : ℤ) m = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨NeZero.ne m, ?_⟩
      rw [Int.gcd_natCast_natCast]; exact hncop
    exact_mod_cast hzero

lemma jacobiChar_apply_nat (m : ℕ) [NeZero m] (k : ℕ) :
    jacobiChar m (k : ZMod m) = (jacobiSym (k : ℤ) m : ℂ) := by
  change (jacobiSym (((k : ZMod m).val : ℤ)) m : ℂ) = (jacobiSym (k : ℤ) m : ℂ)
  congr 1
  rw [ZMod.val_natCast]
  exact jacobiSym.mod_left' (by exact_mod_cast Nat.mod_modEq k m)

lemma jacobiChar_apply_int (m : ℕ) [NeZero m] (k : ℤ) :
    jacobiChar m (k : ZMod m) = (jacobiSym k m : ℂ) := by
  change (jacobiSym (((k : ZMod m).val : ℤ)) m : ℂ) = (jacobiSym k m : ℂ)
  congr 1
  have hmod : (((k : ZMod m).val : ℤ)) ≡ k [ZMOD (m : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact jacobiSym.mod_left' hmod

lemma jacobiChar_apply_sq_of_isUnit {m : ℕ} [NeZero m] {u : ZMod m} (hu : IsUnit u) :
    jacobiChar m u * jacobiChar m u = 1 := by
  have hu' : IsUnit (u.val : ZMod m) := by rwa [ZMod.natCast_zmod_val]
  have hcop : Nat.Coprime u.val m := (ZMod.isUnit_iff_coprime u.val m).mp hu'
  have hne : jacobiSym (u.val : ℤ) m ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff]
    rintro ⟨_, hg⟩
    rw [Int.gcd_natCast_natCast] at hg
    exact hg hcop
  change (jacobiSym (u.val : ℤ) m : ℂ) * (jacobiSym (u.val : ℤ) m : ℂ) = 1
  rcases jacobiSym.trichotomy (u.val : ℤ) m with h | h | h
  · exfalso; exact hne h
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma jacobiChar_inv (m : ℕ) [NeZero m] : (jacobiChar m)⁻¹ = jacobiChar m := by
  ext u
  have hsq : jacobiChar m (u : ZMod m) * jacobiChar m (u : ZMod m) = 1 :=
    jacobiChar_apply_sq_of_isUnit u.isUnit
  have hne : jacobiChar m (u : ZMod m) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
  have hprod : ((jacobiChar m)⁻¹ * jacobiChar m) (u : ZMod m) = 1 := by
    rw [inv_mul_cancel]; exact MulChar.one_apply u.isUnit
  rw [MulChar.mul_apply] at hprod
  exact mul_right_cancel₀ hne (hprod.trans hsq.symm)

lemma isPrimitive_jacobiChar {m : ℕ} [NeZero m] (hsq : Squarefree m) (hodd : Odd m) :
    (jacobiChar m).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  set d := (jacobiChar m).conductor
  have hd_dvd : d ∣ m := DirichletCharacter.conductor_dvd_level _
  have hfac : (jacobiChar m).FactorsThrough d := DirichletCharacter.factorsThrough_conductor _
  by_contra hne
  have hmpos : 0 < m := NeZero.pos m
  have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hmpos hd_dvd) hne
  have hq_gt : 1 < m / d := by
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hmpos
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
    nlinarith
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m / d ≠ 1)
  have hpm : p ∣ m := dvd_trans hp_dvd (Nat.div_dvd_of_dvd hd_dvd)
  have hp_odd : p ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    obtain ⟨t, ht⟩ := hpm
    omega
  set q := m / p
  have hmq : p * q = m := Nat.mul_div_cancel' hpm
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hmq; exact hmpos.ne' hmq.symm
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro h
    have hp2 : p * p ∣ m := by
      rw [← hmq]; exact mul_dvd_mul_left p h
    exact hp.not_isUnit (hsq p hp2)
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hp_ndvd_q
  have hd_dvd_q : d ∣ q := by
    obtain ⟨k, hk⟩ := hp_dvd
    refine ⟨k, ?_⟩
    have h1 : p * (d * k) = p * q := by
      calc p * (d * k) = d * (p * k) := by ring
        _ = d * (m / d) := by rw [← hk]
        _ = m := Nat.mul_div_cancel' hd_dvd
        _ = p * q := hmq.symm
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1.symm
  have : Fact p.Prime := ⟨hp⟩
  have hring_ne : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp_odd
  obtain ⟨a, ha_nsq⟩ := FiniteField.exists_nonsquare hring_ne
  have ha_ne0 : a ≠ 0 := by
    rintro rfl; exact ha_nsq ⟨0, by simp⟩
  let u_nat : ℕ := (Nat.chineseRemainder hcop a.val 1).val
  have hu_modp : u_nat ≡ a.val [MOD p] := (Nat.chineseRemainder hcop a.val 1).2.1
  have hu_modq : u_nat ≡ 1 [MOD q] := (Nat.chineseRemainder hcop a.val 1).2.2
  have hu_cop_p : Nat.Coprime u_nat p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpu
    have hpa : p ∣ a.val := (Nat.ModEq.dvd_iff hu_modp (dvd_refl p)).mp hpu
    have ha0 : (a.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a.val p).mpr hpa
    rw [ZMod.natCast_zmod_val] at ha0
    exact ha_ne0 ha0
  have hu_cop_q : Nat.Coprime u_nat q := by
    rw [Nat.Coprime, hu_modq.gcd_eq, Nat.gcd_one_left]
  have hu_cop_m : Nat.Coprime u_nat m := by
    rw [← hmq]; exact hu_cop_p.mul_right hu_cop_q
  have hu_unit : IsUnit (u_nat : ZMod m) := (ZMod.isUnit_iff_coprime u_nat m).mpr hu_cop_m
  have hker : hu_unit.unit ∈ (ZMod.unitsMap hd_dvd).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, ZMod.unitsMap_def, Units.coe_map,
      MonoidHom.coe_coe, IsUnit.unit_spec, map_natCast]
    have hu_modd : u_nat ≡ 1 [MOD d] := hu_modq.of_dvd hd_dvd_q
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hu_modd
  have hchi1 : jacobiChar m (u_nat : ZMod m) = 1 := by
    have hmem := ((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd_dvd).mp hfac) hker
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one,
      IsUnit.unit_spec] at hmem
    exact hmem
  rw [jacobiChar_apply_nat] at hchi1
  have hjs : jacobiSym (u_nat : ℤ) m = -1 := by
    rw [← hmq, jacobiSym.mul_right' _ hp.ne_zero hq_ne]
    have hjq : jacobiSym (u_nat : ℤ) q = 1 := by
      have hmqZ : (u_nat : ℤ) ≡ (1 : ℤ) [ZMOD (q : ℤ)] := by exact_mod_cast hu_modq
      rw [jacobiSym.mod_left' hmqZ, jacobiSym.one_left]
    have hjp : jacobiSym (u_nat : ℤ) p = -1 := by
      have hmpZ : (u_nat : ℤ) ≡ (a.val : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast hu_modp
      rw [jacobiSym.mod_left' hmpZ, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact ha_nsq
    rw [hjp, hjq, mul_one]
  rw [hjs] at hchi1
  norm_num at hchi1

lemma primitive_gauss_nonzero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h
  have hz : ZMod.dft (χ : ZMod N → ℂ) = 0 := by
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, h, mul_zero]
    rfl
  have hzero : (χ : ZMod N → ℂ) = 0 := ZMod.dft.injective (hz.trans (map_zero _).symm)
  have h1 := congrFun hzero 1
  simp at h1

lemma gaussSum_jacobiChar_ne_zero {m : ℕ} [NeZero m] (hsq : Squarefree m) (hodd : Odd m) :
    gaussSum (jacobiChar m) ZMod.stdAddChar ≠ 0 := by
  have hprim := isPrimitive_jacobiChar hsq hodd
  exact primitive_gauss_nonzero hprim

lemma gaussSum_jacobiChar_mulShift {m : ℕ} [NeZero m] (hsq : Squarefree m) (hodd : Odd m)
    (k : ℕ) :
    ∑ u : ZMod m, jacobiChar m u * cexp (2 * π * I * (k : ℂ) * (u.val : ℂ) / (m : ℂ)) =
      jacobiChar m (k : ZMod m) * gaussSum (jacobiChar m) ZMod.stdAddChar := by
  have hprim := isPrimitive_jacobiChar hsq hodd
  have hgs := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (k : ZMod m)
  rw [jacobiChar_inv] at hgs
  rw [← hgs]
  unfold gaussSum
  refine Finset.sum_congr rfl fun u _ => ?_
  apply congrArg (jacobiChar m u * ·)
  change cexp (2 * π * I * (k : ℂ) * (u.val : ℂ) / (m : ℂ)) =
    ZMod.stdAddChar ((k : ZMod m) * u)
  have hcast : ((k : ZMod m) * u) = (((k * u.val : ℕ) : ℤ) : ZMod m) := by
    push_cast; simp
  rw [hcast, ZMod.stdAddChar_coe]
  apply congrArg Complex.exp; push_cast; ring

/-! ### General Shimura twist of weight-2 cusp forms -/

/-- Upper-triangular shift matrix `[[1, r], [0, 1]] ∈ GL(2, ℝ)` with determinant `1`. -/
noncomputable def shiftMat (r : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), r; 0, 1] (by simp [Matrix.det_fin_two])

lemma shiftMat_det (r : ℝ) : (shiftMat r).det.val = 1 := by
  simp [shiftMat, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

lemma shiftMat_smul_coe (r : ℝ) (τ : ℍ) : ((shiftMat r • τ : ℍ) : ℂ) = (τ : ℂ) + (r : ℂ) := by
  have hdet : 0 < (shiftMat r).det.val := by rw [shiftMat_det]; norm_num
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [shiftMat, UpperHalfPlane.num, UpperHalfPlane.denom]

lemma slash_shiftMat (f : ℍ → ℂ) (r : ℝ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] shiftMat r) τ = f (shiftMat r • τ) := by
  rw [ModularForm.slash_def]
  dsimp only
  rw [sigma_of_det_pos (by rw [shiftMat_det]; norm_num)]
  simp [shiftMat, UpperHalfPlane.denom]

/-- The raw twist function `(h ⊗ χ)(τ) = G(χ)⁻¹ ∑_{u ∈ ZMod m} χ(u) h(τ + u / m)`. -/
noncomputable def twistFun {N m : ℕ} [NeZero m] (h : CuspForm (Gamma0 N) 2)
    (χ : DirichletCharacter ℂ m) : ℍ → ℂ :=
  fun τ => (gaussSum χ ZMod.stdAddChar)⁻¹ *
    ∑ u : ZMod m, χ u * ((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat ((u.val : ℝ) / (m : ℝ))) τ

private lemma twistFun_slash_eq {N m : ℕ} [NeZero m] (h : CuspForm (Gamma0 N) 2)
    (χ : DirichletCharacter ℂ m) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (τ : ℍ) :
    (twistFun h χ ∣[(2 : ℤ)] g) τ =
      (gaussSum χ ZMod.stdAddChar)⁻¹ *
        ∑ u : ZMod m, χ u *
          (((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat ((u.val : ℝ) / (m : ℝ))) ∣[(2 : ℤ)] g) τ := by
  rw [ModularForm.slash_def]
  dsimp only
  rw [sigma_of_det_pos hg]
  simp only [twistFun, ModularForm.slash_def, sigma_of_det_pos hg]
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  apply congrArg ((gaussSum χ ZMod.stdAddChar)⁻¹ * ·)
  refine Finset.sum_congr rfl fun u _ => by ring

private lemma twistFun_slash_invariant {N m : ℕ} [NeZero m] (h : CuspForm (Gamma0 N) 2)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (N * m ^ 2)) :
    twistFun h (jacobiChar m) ∣[(2 : ℤ)] γ = twistFun h (jacobiChar m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc_dvd : ((N * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    have h0 : (γ 1 0 : ZMod (N * m ^ 2)) = 0 := Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (N * m ^ 2)).mp h0
  obtain ⟨c₀, hc₀⟩ := hc_dvd
  have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have had : (γ 0 0 : ZMod m) * (γ 1 1 : ZMod m) = 1 := by
    have h1 := congrArg (Int.cast (R := ZMod m)) hdetγ
    have hc0m : (γ 1 0 : ZMod m) = 0 := by
      rw [hc₀]; push_cast; simp [sq]
    simpa [hc0m] using h1
  let d_u : (ZMod m)ˣ :=
    ⟨(γ 1 1 : ZMod m), (γ 0 0 : ZMod m), by rw [mul_comm]; exact had, had⟩
  have hd_unit : IsUnit (γ 1 1 : ZMod m) := ⟨d_u, rfl⟩
  let d2 : (ZMod m)ˣ := d_u ^ 2
  let e : ZMod m ≃ ZMod m :=
    { toFun := fun u => (d2 : ZMod m) * u
      invFun := fun v => ((d2⁻¹ : (ZMod m)ˣ) : ZMod m) * v
      left_inv := fun u => by
        dsimp only
        rw [← mul_assoc]
        have h1 : (((d2⁻¹ : (ZMod m)ˣ) : ZMod m) * (d2 : ZMod m)) = 1 := by simp
        rw [h1, one_mul]
      right_inv := fun v => by
        dsimp only
        rw [← mul_assoc]
        have h1 : ((d2 : ZMod m) * ((d2⁻¹ : (ZMod m)ˣ) : ZMod m)) = 1 := by simp
        rw [h1, one_mul] }
  have he_inv : ∀ u : ZMod m, e u = (γ 1 1 : ZMod m) ^ 2 * u := fun u => by
    simp [e, d2, d_u]
  ext τ
  change (twistFun h (jacobiChar m) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
    twistFun h (jacobiChar m) τ
  have hγdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by
    rw [mapGL_det_val]; norm_num
  rw [twistFun_slash_eq h (jacobiChar m) hγdet]
  unfold twistFun
  apply congrArg ((gaussSum (jacobiChar m) ZMod.stdAddChar)⁻¹ * ·)
  have hterm : ∀ u : ZMod m,
      jacobiChar m u * (((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat ((u.val : ℝ) / (m : ℝ))) ∣[(2 : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
      jacobiChar m (e u) * ((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat (((e u).val : ℝ) / (m : ℝ))) τ := by
    intro u
    set v : ZMod m := e u
    have hv_mod : (((u.val : ℤ) * γ 1 1 - (v.val : ℤ) * γ 0 0 : ℤ) : ZMod m) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val, v, he_inv]
      calc (u : ZMod m) * (γ 1 1 : ZMod m) - (γ 1 1 : ZMod m) ^ 2 * u * (γ 0 0 : ZMod m)
          = (u : ZMod m) * (γ 1 1 : ZMod m) * (1 - (γ 0 0 : ZMod m) * (γ 1 1 : ZMod m)) := by ring
        _ = 0 := by rw [had, sub_self, mul_zero]
    have hm_dvd_uv : (m : ℤ) ∣ ((u.val : ℤ) * γ 1 1 - (v.val : ℤ) * γ 0 0) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hv_mod
    obtain ⟨q_uv, hq_uv⟩ := hm_dvd_uv
    let a' : ℤ := γ 0 0 + (u.val : ℤ) * (N : ℤ) * (m : ℤ) * c₀
    let b' : ℤ := γ 0 1 + q_uv - (u.val : ℤ) * (v.val : ℤ) * (N : ℤ) * c₀
    let c' : ℤ := γ 1 0
    let d' : ℤ := γ 1 1 - (v.val : ℤ) * (N : ℤ) * (m : ℤ) * c₀
    have hc₀Z : γ 1 0 = (N : ℤ) * (m : ℤ) ^ 2 * c₀ := by exact_mod_cast hc₀
    have hdet' : a' * d' - b' * c' = 1 := by
      have hmul_m : (m : ℤ) * (a' * d' - b' * c') = (m : ℤ) * 1 := by
        dsimp only [a', b', c', d']
        rw [hc₀Z]
        linear_combination (m : ℤ) * hdetγ + ((N : ℤ) * (m : ℤ) ^ 2 * c₀) * hq_uv +
          ((m : ℤ) * γ 0 1) * (by rw [hc₀Z]; ring : γ 1 0 - (N : ℤ) * (m : ℤ) ^ 2 * c₀ = 0)
      have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      exact mul_left_cancel₀ hmZ hmul_m
    let γ' : SL(2, ℤ) := ⟨!![a', b'; c', d'], by rw [Matrix.det_fin_two]; simp; exact hdet'⟩
    have hγ'_mem : γ' ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change (c' : ZMod N) = 0
      dsimp only [c']
      rw [hc₀Z]; push_cast; simp
    have hmat : shiftMat ((u.val : ℝ) / (m : ℝ)) * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ γ' * shiftMat ((v.val : ℝ) / (m : ℝ)) := by
      have hc₀R : (γ 1 0 : ℝ) = (N : ℝ) * (m : ℝ) ^ 2 * (c₀ : ℝ) := by exact_mod_cast hc₀Z
      have hqR : ((u.val : ℝ) * (γ 1 1 : ℝ) - (v.val : ℝ) * (γ 0 0 : ℝ)) = (m : ℝ) * (q_uv : ℝ) := by
        exact_mod_cast hq_uv
      have huc : (u.cast : ℝ) = (u.val : ℝ) := by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ k => rfl
      have hvc : (v.cast : ℝ) = (v.val : ℝ) := by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ k => rfl
      ext i j
      fin_cases i <;> fin_cases j
      · simp [shiftMat, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γ', a']
        simp only [huc]
        field_simp [hm0]; rw [hc₀R]; ring
      · simp [shiftMat, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γ', a', b']
        simp only [huc, hvc]
        field_simp [hm0]; linear_combination hqR
      · simp [shiftMat, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γ', c']
      · simp [shiftMat, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γ', c', d']
        simp only [hvc]
        field_simp [hm0]; rw [hc₀R]; ring
    have hslash_eq :
        (((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat ((u.val : ℝ) / (m : ℝ))) ∣[(2 : ℤ)]
          Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
        ((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat ((v.val : ℝ) / (m : ℝ))) τ := by
      rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul]
      have hh : (h : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ' = (h : ℍ → ℂ) :=
        h.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ') ⟨γ', hγ'_mem, rfl⟩
      rw [hh]
    have hchi_eq : jacobiChar m u = jacobiChar m v := by
      change jacobiChar m u = jacobiChar m (e u)
      rw [he_inv, map_mul, sq, map_mul, jacobiChar_apply_sq_of_isUnit hd_unit, one_mul]
    rw [hslash_eq, hchi_eq]
  rw [Finset.sum_congr rfl (fun u _ => hterm u)]
  exact e.sum_comp (fun v => jacobiChar m v *
    ((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat ((v.val : ℝ) / (m : ℝ))) τ)

private lemma mdifferentiable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) : MDiff (fun τ : ℍ => ∑ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (mdifferentiable_const : MDiff (fun _ : ℍ => (0 : ℂ)))
  | insert a s ha ih =>
    have hsum : (fun τ : ℍ => ∑ i ∈ insert a s, f i τ) =
        fun τ : ℍ => f a τ + ∑ i ∈ s, f i τ := by
      ext τ; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_zero {ι : Type*} {α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isZeroAt_twistFun {N m : ℕ} [NeZero N] [NeZero m] (h : CuspForm (Gamma0 N) 2)
    (χ : DirichletCharacter ℂ m) (c : OnePoint ℝ) (hc : IsCusp c 𝒮ℒ) :
    c.IsZeroAt (twistFun h χ) 2 := by
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
  intro γ _
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hγdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by
    rw [mapGL_det_val]; norm_num
  have hsmul : (twistFun h χ ∣[(2 : ℤ)] γ) = fun τ =>
      (gaussSum χ ZMod.stdAddChar)⁻¹ *
        ∑ u : ZMod m, χ u *
          ((h : ℍ → ℂ) ∣[(2 : ℤ)] (shiftMat ((u.val : ℝ) / (m : ℝ)) *
            Matrix.SpecialLinearGroup.mapGL ℝ γ)) τ := by
    ext τ
    change (twistFun h χ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = _
    rw [twistFun_slash_eq h χ hγdet]
    apply congrArg ((gaussSum χ ZMod.stdAddChar)⁻¹ * ·)
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SlashAction.slash_mul]
  rw [hsmul]
  have hterm : ∀ u : ZMod m,
      IsZeroAtImInfty ((h : ℍ → ℂ) ∣[(2 : ℤ)] (shiftMat ((u.val : ℝ) / (m : ℝ)) *
        Matrix.SpecialLinearGroup.mapGL ℝ γ)) := by
    intro u
    set A : GL (Fin 2) ℝ := shiftMat ((u.val : ℝ) / (m : ℝ)) * Matrix.SpecialLinearGroup.mapGL ℝ γ
    have hAdet : 0 < A.det.val := by
      have : A.det.val = (shiftMat ((u.val : ℝ) / (m : ℝ))).det.val *
          (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by simp [A]
      rw [this, shiftMat_det, mapGL_det_val]; norm_num
    have hA0 : A 0 0 = (1 / (m : ℝ)) * (((m : ℤ) * γ 0 0 + (u.val : ℤ) * γ 1 0 : ℤ) : ℝ) := by
      simp [A, shiftMat, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hmpos.ne']
    have hA1 : A 1 0 = (1 / (m : ℝ)) * (((m : ℤ) * γ 1 0 : ℤ) : ℝ) := by
      simp [A, shiftMat, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hmpos.ne']
    obtain ⟨M, U, hMU, hU10⟩ :=
      exists_SL2Z_mul_upperTriangular A ((m : ℤ) * γ 0 0 + (u.val : ℤ) * γ 1 0)
        ((m : ℤ) * γ 1 0) (1 / (m : ℝ)) (by positivity) hA0 hA1
    rw [hMU, SlashAction.slash_mul]
    have hM_zero : IsZeroAtImInfty ((h : ℍ → ℂ) ∣[(2 : ℤ)] M) := by
      have := CuspFormClass.zero_at_infty_slash h M
      simpa using this
    have hUdet : 0 < U.det.val := by
      have hprod : A.det.val = (Matrix.SpecialLinearGroup.mapGL ℝ M).det.val * U.det.val := by
        rw [hMU]; simp
      rw [mapGL_det_val, one_mul] at hprod
      linarith
    have hUprod : 0 < U 0 0 * U 1 1 := by
      have hdetU : U.det.val = U 0 0 * U 1 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hU10, mul_zero, sub_zero]
      linarith
    have hU00_ne : U 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hUprod; linarith
    have hU11_ne : U 1 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hUprod; linarith
    have hratio_pos : 0 < U 0 0 / U 1 1 := by
      rw [div_eq_mul_inv]
      have h1 : 0 < (U 0 0 * U 1 1) * (U 1 1)⁻¹ ^ 2 :=
        mul_pos hUprod (sq_pos_of_ne_zero (inv_ne_zero hU11_ne))
      have h2 : (U 0 0 * U 1 1) * (U 1 1)⁻¹ ^ 2 = U 0 0 * (U 1 1)⁻¹ := by field_simp [hU11_ne]
      linarith
    have hU_apply : ∀ τ : ℍ,
        (((h : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ M) ∣[(2 : ℤ)] U) τ =
          (((U.det.val : ℝ) : ℂ) * ((U 1 1 : ℝ) : ℂ) ^ (-2 : ℤ)) *
            ((h : ℍ → ℂ) ∣[(2 : ℤ)] M) (U • τ) := by
      intro τ
      rw [ModularForm.slash_def]
      dsimp only
      rw [sigma_of_det_pos hUdet]
      have hden : UpperHalfPlane.denom U τ = (U 1 1 : ℂ) := by
        simp [UpperHalfPlane.denom, hU10]
      rw [hden, abs_of_pos hUdet, show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
      have hM_eq : ((h : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ M) (U • τ) =
          ((h : ℍ → ℂ) ∣[(2 : ℤ)] M) (U • τ) := rfl
      rw [hM_eq]; ring
    have hcomp : Tendsto (fun τ : ℍ => ((h : ℍ → ℂ) ∣[(2 : ℤ)] M) (U • τ)) atImInfty (𝓝 0) := by
      refine hM_zero.comp ?_
      rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_atTop]
      intro S
      rw [Filter.eventually_comap]
      refine Filter.eventually_atTop.mpr ⟨(U 1 1 / U 0 0) * S, fun y hy τ hτ => ?_⟩
      change S ≤ (U • τ).im
      have hτ' : (U 1 1 / U 0 0) * S ≤ τ.im := by linarith
      have him : (U • τ).im = (U 0 0 / U 1 1) * τ.im := by
        rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_smul_of_det_pos hUdet]
        simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hU10, Complex.ofReal_zero, zero_mul,
          zero_add]
        have h11 : (U 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU11_ne
        rw [show ((U 0 0 : ℂ) * (τ : ℂ) + (U 0 1 : ℂ)) / (U 1 1 : ℂ) =
            ((U 0 0 / U 1 1 : ℝ) : ℂ) * (τ : ℂ) + ((U 0 1 / U 1 1 : ℝ) : ℂ) by
              push_cast; field_simp [h11]]
        simp [UpperHalfPlane.coe_im]
      rw [him]
      have hmul : (U 0 0 / U 1 1) * ((U 1 1 / U 0 0) * S) = S := by
        field_simp [hU00_ne, hU11_ne]
      calc S = (U 0 0 / U 1 1) * ((U 1 1 / U 0 0) * S) := hmul.symm
        _ ≤ (U 0 0 / U 1 1) * τ.im := mul_le_mul_of_nonneg_left hτ' hratio_pos.le
    have heq_fn : (((h : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ M) ∣[(2 : ℤ)] U) =
        fun τ => (((U.det.val : ℝ) : ℂ) * ((U 1 1 : ℝ) : ℂ) ^ (-2 : ℤ)) *
          ((h : ℍ → ℂ) ∣[(2 : ℤ)] M) (U • τ) := funext hU_apply
    change Tendsto _ atImInfty (𝓝 0)
    rw [heq_fn]
    simpa using hcomp.const_mul (((U.det.val : ℝ) : ℂ) * ((U 1 1 : ℝ) : ℂ) ^ (-2 : ℤ))
  change Tendsto _ atImInfty (𝓝 0)
  have hsum : Tendsto (fun τ : ℍ => ∑ u : ZMod m, χ u *
      ((h : ℍ → ℂ) ∣[(2 : ℤ)] (shiftMat ((u.val : ℝ) / (m : ℝ)) *
        Matrix.SpecialLinearGroup.mapGL ℝ γ)) τ) atImInfty (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ _ fun u _ => by
      simpa using (hterm u).const_mul (χ u)
  simpa using hsum.const_mul (gaussSum χ ZMod.stdAddChar)⁻¹

/-- Shimura twist `h ⊗ jacobiChar m ∈ S_2(Γ_0(N m^2))` of a weight-2 cusp form `h ∈ S_2(Γ_0(N))`. -/
noncomputable def twistCuspForm {N m : ℕ} [NeZero N] [NeZero m] (h : CuspForm (Gamma0 N) 2) :
    CuspForm (Gamma0 (N * m ^ 2)) 2 where
  toSlashInvariantForm :=
    { toFun := twistFun h (jacobiChar m)
      slash_action_eq' := fun g hg => by
        rcases hg with ⟨γ, hγ, rfl⟩
        exact twistFun_slash_invariant h γ hγ }
  holo' := by
    have hterm : ∀ u : ZMod m,
        MDiff (fun τ : ℍ => jacobiChar m u *
          ((h : ℍ → ℂ) ∣[(2 : ℤ)] shiftMat ((u.val : ℝ) / (m : ℝ))) τ) := fun u =>
      mdifferentiable_const.mul (MDifferentiable.slash h.holo' 2 (shiftMat ((u.val : ℝ) / (m : ℝ))))
    exact mdifferentiable_const.mul
      (mdifferentiable_finset_sum Finset.univ _ fun u _ => hterm u)
  zero_at_cusps' := fun {c} hc => by
    have hSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma0 (N * m ^ 2))).mp hc
    exact isZeroAt_twistFun h (jacobiChar m) c hSL

lemma twistCuspForm_apply {N m : ℕ} [NeZero N] [NeZero m] (h : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    twistCuspForm (m := m) h τ = (gaussSum (jacobiChar m) ZMod.stdAddChar)⁻¹ *
      ∑ u : ZMod m, jacobiChar m u * h (shiftMat ((u.val : ℝ) / (m : ℝ)) • τ) := by
  change twistFun h (jacobiChar m) τ = _
  unfold twistFun
  apply congrArg ((gaussSum (jacobiChar m) ZMod.stdAddChar)⁻¹ * ·)
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [slash_shiftMat]

lemma hasSum_twistCuspForm_qExpansion {N m : ℕ} [NeZero N] [NeZero m] (h : CuspForm (Gamma0 N) 2)
    (hsq : Squarefree m) (hodd : Odd m) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun k : ℕ => (c k : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ k) (h τ))
    (τ : ℍ) :
    HasSum (fun k : ℕ => (((jacobiSym (k : ℤ) m * c k : ℤ) : ℂ)) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ k)
      (twistCuspForm (m := m) h τ) := by
  have hGne : gaussSum (jacobiChar m) ZMod.stdAddChar ≠ 0 := gaussSum_jacobiChar_ne_zero hsq hodd
  have hterm : ∀ u : ZMod m,
      HasSum (fun k : ℕ =>
          (jacobiChar m u * (c k : ℂ) * cexp (2 * π * I * (k : ℂ) * (u.val : ℂ) / (m : ℂ))) •
            Function.Periodic.qParam 1 (τ : ℂ) ^ k)
        (jacobiChar m u * h (shiftMat ((u.val : ℝ) / (m : ℝ)) • τ)) := by
    intro u
    have hu := (hc (shiftMat ((u.val : ℝ) / (m : ℝ)) • τ)).mul_left (jacobiChar m u)
    refine hu.congr_fun fun k => ?_
    simp only [smul_eq_mul, Function.Periodic.qParam, shiftMat_smul_coe, ofReal_div, ofReal_natCast,
      ofReal_one, div_one, ← Complex.exp_nat_mul]
    rw [show (k : ℂ) * (2 * π * I * ((τ : ℂ) + (u.val : ℂ) / (m : ℂ))) =
        (2 * π * I * (k : ℂ) * (u.val : ℂ) / (m : ℂ)) +
          (k : ℂ) * (2 * π * I * (τ : ℂ)) by ring, Complex.exp_add]
    ring
  have hsum := (hasSum_sum (s := (Finset.univ : Finset (ZMod m)))
    (fun u _ => hterm u)).mul_left (gaussSum (jacobiChar m) ZMod.stdAddChar)⁻¹
  rw [← twistCuspForm_apply] at hsum
  refine hsum.congr_fun fun k => ?_
  simp only [smul_eq_mul, ← Finset.sum_mul]
  have hfac : (∑ u : ZMod m, jacobiChar m u * (c k : ℂ) *
        cexp (2 * π * I * (k : ℂ) * (u.val : ℂ) / (m : ℂ))) =
      (c k : ℂ) * (∑ u : ZMod m, jacobiChar m u *
        cexp (2 * π * I * (k : ℂ) * (u.val : ℂ) / (m : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hfac, gaussSum_jacobiChar_mulShift hsq hodd k, jacobiChar_apply_nat]
  have hcancel : (gaussSum (jacobiChar m) ZMod.stdAddChar)⁻¹ *
      ((c k : ℂ) * ((jacobiSym (k : ℤ) m : ℂ) * gaussSum (jacobiChar m) ZMod.stdAddChar)) =
      ((jacobiSym (k : ℤ) m * c k : ℤ) : ℂ) := by
    push_cast
    calc (gaussSum (jacobiChar m) ZMod.stdAddChar)⁻¹ *
          ((c k : ℂ) * ((jacobiSym (k : ℤ) m : ℂ) * gaussSum (jacobiChar m) ZMod.stdAddChar))
        = ((jacobiSym (k : ℤ) m : ℂ) * (c k : ℂ)) *
          ((gaussSum (jacobiChar m) ZMod.stdAddChar)⁻¹ * gaussSum (jacobiChar m) ZMod.stdAddChar) := by
            ring
      _ = (jacobiSym (k : ℤ) m : ℂ) * (c k : ℂ) := by rw [inv_mul_cancel₀ hGne, mul_one]
  rw [← mul_assoc, hcancel]

lemma qExpansion_twistCuspForm_coeff {N m : ℕ} [NeZero N] [NeZero m] (h : CuspForm (Gamma0 N) 2)
    (hsq : Squarefree m) (hodd : Odd m) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun k : ℕ => (c k : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ k) (h τ))
    (k : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistCuspForm (m := m) h)).coeff k =
      ((jacobiSym (k : ℤ) m * c k : ℤ) : ℂ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 (N * m ^ 2) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma0 (N * m ^ 2)]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  exact (ModularFormClass.qExpansion_coeff_unique one_pos h1
    (hasSum_twistCuspForm_qExpansion h hsq hodd hc) k).symm

/-- Fricke involution on a Shimura twist `h ⊗ jacobiChar m` when `Nat.Coprime N m`. -/
theorem twistCuspForm_fricke {N m : ℕ} [NeZero N] [NeZero m] (hcop : Nat.Coprime N m)
    (h : CuspForm (Gamma0 N) 2) (ε : ℂ)
    (hfr : ∀ τ : ℍ, h (UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (τ : ℂ)))) =
      ε * (N : ℂ) * (τ : ℂ) ^ 2 * h τ)
    (τ : ℍ) :
    twistCuspForm (m := m) h
        (UpperHalfPlane.ofComplex (-1 / (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ)))) =
      (jacobiSym (-(N : ℤ)) m : ℂ) * ε * (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2) *
        twistCuspForm (m := m) h τ := by
  have hN : 0 < N := NeZero.pos N
  have hm : 0 < m := NeZero.pos m
  have hM : 0 < N * m ^ 2 := Nat.mul_pos hN (pow_pos hm 2)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < ((N * m ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hM
  let WN : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(0 : ℝ), -1; (N : ℝ), 0] (by simp [Matrix.det_fin_two, hNpos.ne'])
  let WM : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(0 : ℝ), -1; ((N * m ^ 2 : ℕ) : ℝ), 0] (by simp [Matrix.det_fin_two, hN.ne', hm.ne'])
  have hWN_det : WN.det.val = (N : ℝ) := by
    simp [WN, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hWM_det : WM.det.val = ((N * m ^ 2 : ℕ) : ℝ) := by
    simp [WM, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hWN_smul : ∀ z : ℍ, WN • z = UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (z : ℂ))) := by
    intro z
    have him : 0 < (-1 / ((N : ℂ) * (z : ℂ))).im := by
      rw [show -1 / ((N : ℂ) * (z : ℂ)) = (-((N : ℂ) * (z : ℂ)))⁻¹ by rw [inv_neg]; ring,
        Complex.inv_im]
      have hnum : 0 < -(-((N : ℂ) * (z : ℂ))).im := by
        simp [UpperHalfPlane.coe_im, hNpos, z.im_pos]
      have hden : 0 < Complex.normSq (-((N : ℂ) * (z : ℂ))) :=
        Complex.normSq_pos.mpr (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') z.ne_zero))
      exact div_pos hnum hden
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hWN_det]; exact hNpos),
      UpperHalfPlane.ofComplex_apply_of_im_pos him]
    simp [WN, UpperHalfPlane.num, UpperHalfPlane.denom]
  have hWM_smul : WM • τ =
      UpperHalfPlane.ofComplex (-1 / (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ))) := by
    have him : 0 < (-1 / (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ))).im := by
      rw [show -1 / (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ)) =
          (-(((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ)))⁻¹ by rw [inv_neg]; ring, Complex.inv_im]
      have him_mul : (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ)).im = ((N * m ^ 2 : ℕ) : ℝ) * τ.im := by
        rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, UpperHalfPlane.coe_im]
      have hnum : 0 < -(-(((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ))).im := by
        rw [Complex.neg_im, neg_neg, him_mul]
        exact mul_pos hMpos τ.im_pos
      have hden : 0 < Complex.normSq (-(((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ))) :=
        Complex.normSq_pos.mpr (neg_ne_zero.mpr (mul_ne_zero
          (Nat.cast_ne_zero.mpr hM.ne') τ.ne_zero))
      exact div_pos hnum hden
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hWM_det]; exact hMpos),
      UpperHalfPlane.ofComplex_apply_of_im_pos him]
    simp [WM, UpperHalfPlane.num, UpperHalfPlane.denom]
  have hWN_slash : (h : ℍ → ℂ) ∣[(2 : ℤ)] WN = fun z => ε * h z := by
    ext z
    rw [ModularForm.slash_def]
    dsimp only
    rw [sigma_of_det_pos (by rw [hWN_det]; exact hNpos), hWN_smul, hfr z]
    have hden : UpperHalfPlane.denom WN z = (N : ℂ) * (z : ℂ) := by
      simp [WN, UpperHalfPlane.denom]
    rw [hWN_det, hden, abs_of_pos hNpos, show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hzne : (z : ℂ) ≠ 0 := z.ne_zero
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg (α := ℂ), zpow_natCast]
    push_cast
    field_simp [hNne, hzne]
  have hN_unit : IsUnit (N : ZMod m) := (ZMod.isUnit_iff_coprime N m).mpr hcop
  let N_u : (ZMod m)ˣ := hN_unit.unit
  let invMap : (ZMod m)ˣ ≃ (ZMod m)ˣ :=
    { toFun := fun u => -(N_u⁻¹ * u⁻¹)
      invFun := fun v => -(N_u⁻¹ * v⁻¹)
      left_inv := fun u => by simp [mul_assoc, mul_comm]
      right_inv := fun v => by simp [mul_assoc, mul_comm] }
  have hsum_units : ∀ (F : ZMod m → ℂ),
      (∑ u : ZMod m, jacobiChar m u * F u) =
        ∑ u : (ZMod m)ˣ, jacobiChar m (u : ZMod m) * F (u : ZMod m) := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : ZMod m => IsUnit u)]
    have hnon : (∑ u ∈ Finset.univ.filter (fun u : ZMod m => ¬ IsUnit u),
        jacobiChar m u * F u) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.mem_filter] at hu
      rw [MulChar.map_nonunit _ hu.2, zero_mul]
    rw [hnon, add_zero]
    symm
    refine Finset.sum_nbij (fun u : (ZMod m)ˣ => (u : ZMod m)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _; simp [u.isUnit]
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨hu.unit, Finset.mem_coe.mpr (Finset.mem_univ _), hu.unit_spec⟩
  have hterm : ∀ u : (ZMod m)ˣ,
      jacobiChar m (u : ZMod m) *
        h (shiftMat (((u : ZMod m).val : ℝ) / (m : ℝ)) • (WM • τ)) =
      (jacobiSym (-(N : ℤ)) m : ℂ) * ε * (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2) *
        (jacobiChar m ((invMap u : (ZMod m)ˣ) : ZMod m) *
          h (shiftMat ((((invMap u : (ZMod m)ˣ) : ZMod m).val : ℝ) / (m : ℝ)) • τ)) := by
    intro u
    set v : (ZMod m)ˣ := invMap u
    have huv_mod : (((N : ℤ) * ((u : ZMod m).val : ℤ) * ((v : ZMod m).val : ℤ) + 1 : ℤ) : ZMod m) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val, v, invMap, Equiv.coe_fn_mk, Units.val_neg, Units.val_mul]
      have hNu : (N : ZMod m) = (N_u : ZMod m) := hN_unit.unit_spec.symm
      rw [hNu]
      calc (N_u : ZMod m) * (u : ZMod m) * -((N_u⁻¹ : (ZMod m)ˣ) * (u⁻¹ : (ZMod m)ˣ)) + 1
          = -(((N_u : ZMod m) * (N_u⁻¹ : (ZMod m)ˣ)) * ((u : ZMod m) * (u⁻¹ : (ZMod m)ˣ))) + 1 := by
              ring
        _ = 0 := by simp
    have hm_dvd : (m : ℤ) ∣ ((N : ℤ) * ((u : ZMod m).val : ℤ) * ((v : ZMod m).val : ℤ) + 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp huv_mod
    obtain ⟨a, ha⟩ := hm_dvd
    let uZ : ℤ := ((u : ZMod m).val : ℤ)
    let vZ : ℤ := ((v : ZMod m).val : ℤ)
    have hdetγ : a * (m : ℤ) - uZ * ((N : ℤ) * vZ) = 1 := by
      dsimp only [uZ, vZ]; linarith
    let γu : SL(2, ℤ) := ⟨!![a, uZ; (N : ℤ) * vZ, (m : ℤ)],
      by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one]; exact hdetγ⟩
    have hγu_mem : γu ∈ Gamma0 N := by
      rw [Gamma0_mem]
      simp [γu]
    let scalarM : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![(m : ℝ), 0; 0, (m : ℝ)] (by simp [Matrix.det_fin_two, hmpos.ne'])
    have hmat : shiftMat (((u : ZMod m).val : ℝ) / (m : ℝ)) * WM =
        scalarM * (Matrix.SpecialLinearGroup.mapGL ℝ γu * WN *
          shiftMat (((v : ZMod m).val : ℝ) / (m : ℝ))) := by
      have haR : (N : ℝ) * ((u : ZMod m).val : ℝ) * ((v : ZMod m).val : ℝ) + 1 =
          (m : ℝ) * (a : ℝ) := by exact_mod_cast ha
      have huc : (((u : ZMod m).cast : ℝ)) = ((u : ZMod m).val : ℝ) := by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ k => rfl
      have hvc : (((v : ZMod m).cast : ℝ)) = ((v : ZMod m).val : ℝ) := by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ k => rfl
      ext i j
      fin_cases i <;> fin_cases j
      · simp [shiftMat, WM, WN, scalarM, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γu, uZ]
        simp only [huc]
        field_simp [hmpos.ne']
      · simp [shiftMat, WM, WN, scalarM, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γu, uZ, vZ]
        simp only [huc, hvc]
        field_simp [hmpos.ne']; linarith
      · simp [shiftMat, WM, WN, scalarM, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γu]
        ring
      · simp [shiftMat, WM, WN, scalarM, Matrix.mul_apply, Fin.sum_univ_two]
        simp [γu, vZ]
        simp only [hvc]
        field_simp [hmpos.ne']; simp
    have hscalar_slash : ∀ (F : ℍ → ℂ) (z : ℍ), (F ∣[(2 : ℤ)] scalarM) z = F z := by
      intro F z
      have hsdet : scalarM.det.val = (m : ℝ) ^ 2 := by
        simp [scalarM, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, sq]
      rw [ModularForm.slash_def]
      dsimp only
      rw [sigma_of_det_pos (by rw [hsdet]; positivity)]
      have hsmul : scalarM • z = z := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hsdet]; positivity)]
        simp only [scalarM, UpperHalfPlane.num, UpperHalfPlane.denom,
          Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_mul, add_zero,
          zero_add, Complex.ofReal_natCast]
        exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))
      have hden : UpperHalfPlane.denom scalarM z = (m : ℂ) := by
        simp [scalarM, UpperHalfPlane.denom]
      rw [hsmul, hsdet, hden, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 2),
        show (2 : ℤ) - 1 = 1 by rfl, zpow_one,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg (α := ℂ), zpow_natCast]
      push_cast
      have hmC : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne m))
      rw [mul_assoc, mul_inv_cancel₀ hmC, mul_one]
    have hLHS : ((h : ℍ → ℂ) ∣[(2 : ℤ)] (shiftMat (((u : ZMod m).val : ℝ) / (m : ℝ)) * WM)) τ =
        ((((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2)⁻¹) *
          h (shiftMat (((u : ZMod m).val : ℝ) / (m : ℝ)) • (WM • τ)) := by
      rw [SlashAction.slash_mul, ModularForm.slash_def]
      dsimp only
      rw [sigma_of_det_pos (by rw [hWM_det]; exact hMpos), slash_shiftMat, hWM_det,
        abs_of_pos hMpos, show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
      have hden : UpperHalfPlane.denom WM τ = ((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) := by
        simp [WM, UpperHalfPlane.denom]
      rw [hden, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg (α := ℂ), zpow_natCast]
      have hMC : ((N * m ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hτne : (τ : ℂ) ≠ 0 := τ.ne_zero
      push_cast
      field_simp [hMC, hτne]
    have hRHS : ((h : ℍ → ℂ) ∣[(2 : ℤ)] (scalarM * (Matrix.SpecialLinearGroup.mapGL ℝ γu * WN *
          shiftMat (((v : ZMod m).val : ℝ) / (m : ℝ))))) τ =
        ε * h (shiftMat (((v : ZMod m).val : ℝ) / (m : ℝ)) • τ) := by
      rw [SlashAction.slash_mul, SlashAction.slash_mul, SlashAction.slash_mul]
      have h1 : (h : ℍ → ℂ) ∣[(2 : ℤ)] scalarM = (h : ℍ → ℂ) := funext (hscalar_slash h)
      rw [h1]
      have h2 : (h : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γu = (h : ℍ → ℂ) :=
        h.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γu) ⟨γu, hγu_mem, rfl⟩
      rw [h2, hWN_slash, slash_shiftMat]
    have heval : h (shiftMat (((u : ZMod m).val : ℝ) / (m : ℝ)) • (WM • τ)) =
        ε * (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2) *
          h (shiftMat (((v : ZMod m).val : ℝ) / (m : ℝ)) • τ) := by
      have hMτne : ((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (pow_ne_zero 2 τ.ne_zero)
      have heq := hLHS.symm.trans ((congrFun (congrArg ((h : ℍ → ℂ) ∣[(2 : ℤ)] ·) hmat) τ).trans hRHS)
      calc h (shiftMat (((u : ZMod m).val : ℝ) / (m : ℝ)) • (WM • τ))
          = (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2) *
            (((((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2)⁻¹) *
              h (shiftMat (((u : ZMod m).val : ℝ) / (m : ℝ)) • (WM • τ))) := by
                rw [mul_inv_cancel_left₀ hMτne]
        _ = (((N * m ^ 2 : ℕ) : ℂ) * (τ : ℂ) ^ 2) *
            (ε * h (shiftMat (((v : ZMod m).val : ℝ) / (m : ℝ)) • τ)) := by rw [heq]
        _ = _ := by ring
    have hchi_rel : jacobiChar m (u : ZMod m) =
        (jacobiSym (-(N : ℤ)) m : ℂ) * jacobiChar m (v : ZMod m) := by
      rw [← jacobiChar_apply_int m (-(N : ℤ))]
      have hv_eq : (v : ZMod m) = -((N_u⁻¹ : (ZMod m)ˣ) * (u⁻¹ : (ZMod m)ˣ)) := by
        simp [v, invMap]
      have hNcast : ((-(N : ℤ) : ℤ) : ZMod m) * (v : ZMod m) = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) := by
        rw [hv_eq]
        have hNu : (N : ZMod m) = (N_u : ZMod m) := hN_unit.unit_spec.symm
        push_cast
        rw [hNu]
        calc -(N_u : ZMod m) * -((N_u⁻¹ : (ZMod m)ˣ) * (u⁻¹ : (ZMod m)ˣ))
            = ((N_u : ZMod m) * (N_u⁻¹ : (ZMod m)ˣ)) * (u⁻¹ : (ZMod m)ˣ) := by ring
          _ = (u⁻¹ : (ZMod m)ˣ) := by simp
      rw [← map_mul, hNcast]
      have huinv : jacobiChar m ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = jacobiChar m (u : ZMod m) := by
        have hmul := jacobiChar_apply_sq_of_isUnit u.isUnit
        have h1 : jacobiChar m (u : ZMod m) * jacobiChar m ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
          rw [← map_mul]; simp
        have hne : jacobiChar m (u : ZMod m) ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at h1; exact zero_ne_one h1
        exact mul_left_cancel₀ hne (h1.trans hmul.symm)
      exact huinv.symm
    rw [heval, hchi_rel]; ring
  rw [← hWM_smul, twistCuspForm_apply, twistCuspForm_apply]
  rw [hsum_units, hsum_units]
  rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum,
    invMap.sum_comp (fun v : (ZMod m)ˣ => jacobiChar m (v : ZMod m) *
      h (shiftMat (((v : ZMod m).val : ℝ) / (m : ℝ)) • τ))]
  ring

/-! ### The congruent number cusp forms `fCongruentOdd` and `fCongruentEven` -/

/-- The weight-2 cusp form `fCM ⊗ jacobiChar m ∈ S_2(Γ_0(32 m^2))` for odd squarefree `m`. -/
noncomputable def fCongruentOdd (m : ℕ) [NeZero m] : CuspForm (Gamma0 (32 * m ^ 2)) 2 :=
  twistCuspForm (N := 32) (m := m) fCM

/-- The weight-2 cusp form `fCM2 ⊗ jacobiChar m ∈ S_2(Γ_0(64 m^2))` for even `n = 2 m`. -/
noncomputable def fCongruentEven (m : ℕ) [NeZero m] : CuspForm (Gamma0 (64 * m ^ 2)) 2 :=
  twistCuspForm (N := 64) (m := m) fCM2

/-- Unified integer Fourier coefficients of the congruent number curve `E_n`. -/
def congruentCoeff (n : ℕ) (k : ℕ) : ℤ :=
  if Even n then jacobiSym (k : ℤ) (n / 2) * cmCoeff2 k else jacobiSym (k : ℤ) n * cmCoeff k

lemma qExpansion_fCongruentOdd_coeff {m : ℕ} [NeZero m] (hsq : Squarefree m) (hodd : Odd m)
    (k : ℕ) :
    (UpperHalfPlane.qExpansion 1 (fCongruentOdd m)).coeff k = (congruentCoeff m k : ℂ) := by
  have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
  simp only [fCongruentOdd, congruentCoeff, hne, ↓reduceIte]
  exact qExpansion_twistCuspForm_coeff (N := 32) (m := m) fCM hsq hodd hasSum_fCM_qExpansion k

lemma qExpansion_fCongruentEven_coeff {m : ℕ} [NeZero m] (hsq : Squarefree m) (hodd : Odd m)
    (k : ℕ) :
    (UpperHalfPlane.qExpansion 1 (fCongruentEven m)).coeff k = (congruentCoeff (2 * m) k : ℂ) := by
  have he : Even (2 * m) := ⟨m, by ring⟩
  simp only [fCongruentEven, congruentCoeff, he, ↓reduceIte, show 2 * m / 2 = m by omega]
  exact qExpansion_twistCuspForm_coeff (N := 64) (m := m) fCM2 hsq hodd hasSum_fCM2_qExpansion k

lemma congruentCoeff_one (n : ℕ) : congruentCoeff n 1 = 1 := by
  unfold congruentCoeff
  split_ifs
  · rw [cmCoeff2_eq_jacobi_two_mul_cmCoeff, cmCoeff_one]; simp
  · rw [cmCoeff_one]; simp

lemma congruentCoeff_zero (n : ℕ) : congruentCoeff n 0 = 0 := by
  unfold congruentCoeff
  split_ifs
  · rw [cmCoeff2_eq_jacobi_two_mul_cmCoeff, cmCoeff_zero]; simp
  · rw [cmCoeff_zero]; simp

lemma congruentCoeff_mul {n : ℕ} {a b : ℕ} (hab : Nat.Coprime a b) :
    congruentCoeff n (a * b) = congruentCoeff n a * congruentCoeff n b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [congruentCoeff_zero]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [congruentCoeff_zero]
  unfold congruentCoeff
  split_ifs
  · rw [cmCoeff2_eq_jacobi_two_mul_cmCoeff, cmCoeff2_eq_jacobi_two_mul_cmCoeff,
      cmCoeff2_eq_jacobi_two_mul_cmCoeff, cmCoeff_mul hab, Nat.cast_mul, jacobiSym.mul_left,
      jacobiSym.mul_right' 2 ha0 hb0]
    ring
  · rw [cmCoeff_mul hab, Nat.cast_mul, jacobiSym.mul_left]; ring

lemma congruentCoeff_two_pow_succ (n k : ℕ) : congruentCoeff n (2 ^ (k + 1)) = 0 := by
  unfold congruentCoeff
  split_ifs
  · rw [cmCoeff2_eq_jacobi_two_mul_cmCoeff, cmCoeff_two_pow_succ]; simp
  · rw [cmCoeff_two_pow_succ]; simp

lemma congruentCoeff_prime_dvd {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) (k : ℕ) : congruentCoeff n (p ^ (k + 1)) = 0 := by
  unfold congruentCoeff
  split_ifs with he
  · have hm_ne : n / 2 ≠ 0 := by
      rcases even_iff_two_dvd.mp he with ⟨m, rfl⟩
      have := hn.ne_zero; omega
    have hpm : p ∣ n / 2 := by
      rcases even_iff_two_dvd.mp he with ⟨m, rfl⟩
      rw [show 2 * m / 2 = m by omega]
      exact (hp.dvd_mul.mp hpn).resolve_left (fun h =>
        hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
    have hzero : jacobiSym ((p ^ (k + 1) : ℕ) : ℤ) (n / 2) = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hm_ne, ?_⟩
      rw [Int.gcd_natCast_natCast]
      intro hcop
      have hd : p ∣ Nat.gcd (p ^ (k + 1)) (n / 2) :=
        Nat.dvd_gcd (dvd_pow_self p (by omega)) hpm
      rw [hcop] at hd; exact hp.not_dvd_one hd
    rw [hzero, zero_mul]
  · have hzero : jacobiSym ((p ^ (k + 1) : ℕ) : ℤ) n = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hn.ne_zero, ?_⟩
      rw [Int.gcd_natCast_natCast]
      intro hcop
      have hd : p ∣ Nat.gcd (p ^ (k + 1)) n :=
        Nat.dvd_gcd (dvd_pow_self p (by omega)) hpn
      rw [hcop] at hd; exact hp.not_dvd_one hd
    rw [hzero, zero_mul]

lemma congruentCoeff_prime_eq {n p : ℕ} (hn : Squarefree n) [Fact p.Prime] :
    congruentCoeff n p = legendreSym p (n : ℤ) * cmCoeff p := by
  by_cases hp1 : p % 4 = 1
  · unfold congruentCoeff
    split_ifs with he
    · rw [cmCoeff2_eq_jacobi_two_mul_cmCoeff]
      have hm_odd : Odd (n / 2) := by
        rcases even_iff_two_dvd.mp he with ⟨m, rfl⟩
        rw [show 2 * m / 2 = m by omega]
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        rcases even_iff_two_dvd.mp h with ⟨j, rfl⟩
        have h4 : 2 * 2 ∣ 2 * (2 * j) := ⟨j, by ring⟩
        exact (by decide : ¬ IsUnit (2 : ℕ)) (hn 2 h4)
      have hqr : jacobiSym (p : ℤ) (n / 2) = jacobiSym ((n / 2 : ℕ) : ℤ) p :=
        jacobiSym.quadratic_reciprocity_one_mod_four hp1 hm_odd
      have hn_eq : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by
        rcases even_iff_two_dvd.mp he with ⟨m, rfl⟩; omega
      rw [jacobiSym.legendreSym.to_jacobiSym, hn_eq, jacobiSym.mul_left, hqr]; ring
    · have hn_odd : Odd n := Nat.not_even_iff_odd.mp he
      have hqr : jacobiSym (p : ℤ) n = jacobiSym (n : ℤ) p :=
        jacobiSym.quadratic_reciprocity_one_mod_four hp1 hn_odd
      rw [jacobiSym.legendreSym.to_jacobiSym, hqr]
  · rw [cmCoeff_eq_zero_of_mod_four_ne_one hp1, mul_zero]
    unfold congruentCoeff
    split_ifs
    · rw [cmCoeff2_eq_jacobi_two_mul_cmCoeff, cmCoeff_eq_zero_of_mod_four_ne_one hp1]; simp
    · rw [cmCoeff_eq_zero_of_mod_four_ne_one hp1]; simp

lemma congruentCoeff_prime_pow_rec {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : ¬ p ∣ n) (k : ℕ) :
    congruentCoeff n (p ^ (k + 2)) =
      congruentCoeff n p * congruentCoeff n (p ^ (k + 1)) - (p : ℤ) * congruentCoeff n (p ^ k) := by
  have hrec := cmCoeff_prime_pow_rec hp hp2 k
  have hsq_sign : ∀ (m : ℕ), ¬ p ∣ m → jacobiSym (p : ℤ) m * jacobiSym (p : ℤ) m = 1 := by
    intro m hpm
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
    have hne : jacobiSym (p : ℤ) m ≠ 0 := by
      rw [Ne, jacobiSym.eq_zero_iff]; rintro ⟨_, hg⟩
      rw [Int.gcd_natCast_natCast] at hg; exact hg hcop
    rcases jacobiSym.trichotomy (p : ℤ) m with h | h | h
    · exfalso; exact hne h
    · simp [h]
    · simp [h]
  unfold congruentCoeff
  split_ifs with he
  · have hpm : ¬ p ∣ n / 2 := fun h => hpn (dvd_trans h (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp he)))
    have h2 : jacobiSym 2 p * jacobiSym 2 p = 1 := by
      have hne : jacobiSym 2 p ≠ 0 := by
        rw [Ne, jacobiSym.eq_zero_iff]; rintro ⟨_, hg⟩
        have hcop2 : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
          intro h2p; exact hp2 ((Nat.dvd_prime hp).mp h2p |>.resolve_left (by decide)).symm)
        have hgcd : Int.gcd (2 : ℤ) p = 1 := by
          change Int.gcd ((2 : ℕ) : ℤ) p = 1
          rw [Int.gcd_natCast_natCast]; exact hcop2
        exact hg hgcd
      rcases jacobiSym.trichotomy 2 p with h | h | h
      · exfalso; exact hne h
      · simp [h]
      · simp [h]
    have hchi_sq : (jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) ^ 2 = 1 := by
      calc (jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) ^ 2
          = (jacobiSym (p : ℤ) (n / 2) * jacobiSym (p : ℤ) (n / 2)) *
            (jacobiSym 2 p * jacobiSym 2 p) := by ring
        _ = 1 := by rw [hsq_sign (n / 2) hpm, h2, mul_one]
    simp only [cmCoeff2_eq_jacobi_two_mul_cmCoeff, Nat.cast_pow, jacobiSym.pow_left,
      jacobiSym.pow_right]
    rw [hrec]
    have hpow2 : jacobiSym (p : ℤ) (n / 2) ^ (k + 2) * jacobiSym 2 p ^ (k + 2) =
        (jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) ^ k := by
      rw [← mul_pow, pow_add, hchi_sq, mul_one]
    have hpow1 : (jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) *
        (jacobiSym (p : ℤ) (n / 2) ^ (k + 1) * jacobiSym 2 p ^ (k + 1)) =
        (jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) ^ k := by
      rw [← mul_pow, ← pow_succ', show k + 1 + 1 = k + 2 by omega, pow_add, hchi_sq, mul_one]
    calc jacobiSym (p : ℤ) (n / 2) ^ (k + 2) * (jacobiSym 2 p ^ (k + 2) *
          (cmCoeff p * cmCoeff (p ^ (k + 1)) - (p : ℤ) * cmCoeff (p ^ k)))
        = (jacobiSym (p : ℤ) (n / 2) ^ (k + 2) * jacobiSym 2 p ^ (k + 2)) *
          (cmCoeff p * cmCoeff (p ^ (k + 1)) - (p : ℤ) * cmCoeff (p ^ k)) := by ring
      _ = (jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) ^ k *
          (cmCoeff p * cmCoeff (p ^ (k + 1)) - (p : ℤ) * cmCoeff (p ^ k)) := by rw [hpow2]
      _ = ((jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) *
            (jacobiSym (p : ℤ) (n / 2) ^ (k + 1) * jacobiSym 2 p ^ (k + 1))) *
            (cmCoeff p * cmCoeff (p ^ (k + 1))) -
          (p : ℤ) * ((jacobiSym (p : ℤ) (n / 2) * jacobiSym 2 p) ^ k * cmCoeff (p ^ k)) := by
            rw [hpow1]; ring
      _ = _ := by rw [mul_pow]; ring
  · simp only [Nat.cast_pow, jacobiSym.pow_left]
    rw [hrec]
    have hsq : jacobiSym (p : ℤ) n ^ 2 = 1 := by rw [sq]; exact hsq_sign n hpn
    have hpow2 : jacobiSym (p : ℤ) n ^ (k + 2) = jacobiSym (p : ℤ) n ^ k := by
      rw [pow_add, hsq, mul_one]
    have hpow1 : jacobiSym (p : ℤ) n * jacobiSym (p : ℤ) n ^ (k + 1) = jacobiSym (p : ℤ) n ^ k := by
      rw [← pow_succ', show k + 1 + 1 = k + 2 by omega, pow_add, hsq, mul_one]
    calc jacobiSym (p : ℤ) n ^ (k + 2) * (cmCoeff p * cmCoeff (p ^ (k + 1)) - (p : ℤ) * cmCoeff (p ^ k))
        = jacobiSym (p : ℤ) n ^ k * (cmCoeff p * cmCoeff (p ^ (k + 1)) - (p : ℤ) * cmCoeff (p ^ k)) := by
            rw [hpow2]
      _ = (jacobiSym (p : ℤ) n * jacobiSym (p : ℤ) n ^ (k + 1)) * (cmCoeff p * cmCoeff (p ^ (k + 1))) -
          (p : ℤ) * (jacobiSym (p : ℤ) n ^ k * cmCoeff (p ^ k)) := by rw [hpow1]; ring
      _ = _ := by ring

theorem congruentCoeff_prime_sq_le {n p : ℕ} (hp : p.Prime) :
    (congruentCoeff n p) ^ 2 ≤ 4 * (p : ℤ) := by
  have hcm := cmCoeff_prime_sq_le hp
  have hjs_le : ∀ (a : ℤ) (b : ℕ), jacobiSym a b ^ 2 ≤ 1 := fun a b => by
    rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]
  unfold congruentCoeff
  split_ifs
  · rw [cmCoeff2_eq_jacobi_two_mul_cmCoeff, mul_pow, mul_pow]
    have h1 := hjs_le (p : ℤ) (n / 2)
    have h2 := hjs_le 2 p
    have hprod : jacobiSym (p : ℤ) (n / 2) ^ 2 * jacobiSym 2 p ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (jacobiSym (p : ℤ) (n / 2)), sq_nonneg (jacobiSym 2 p)]
    calc jacobiSym (p : ℤ) (n / 2) ^ 2 * (jacobiSym 2 p ^ 2 * cmCoeff p ^ 2)
        = (jacobiSym (p : ℤ) (n / 2) ^ 2 * jacobiSym 2 p ^ 2) * cmCoeff p ^ 2 := by ring
      _ ≤ 1 * cmCoeff p ^ 2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
      _ ≤ 4 * (p : ℤ) := by linarith
  · rw [mul_pow]
    have h1 := hjs_le (p : ℤ) n
    nlinarith [sq_nonneg (cmCoeff p)]

/-! ### Vanishing of `L(F, 1)` in root-number `-1` cases (`n ≡ 5, 6, 7 mod 8`) -/

private lemma L_eq_zero_of_neg_fricke {M : ℕ} [NeZero M] (F : CuspForm (Gamma0 M) 2)
    (hfr : ∀ τ : ℍ, F (UpperHalfPlane.ofComplex (-1 / ((M : ℂ) * (τ : ℂ)))) =
      ((M : ℂ) * (τ : ℂ) ^ 2) * F τ) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) F 1 = 0 := by
  have hM : 0 < M := NeZero.pos M
  have hk : (0 : ℤ) < 2 := by norm_num
  rw [ModularForm.L]
  suffices hΛ : ModularForm.Λ hk F 1 = 0 by simp [hΛ]
  rw [CuspForm.Λ_eq_mellin]
  let g : ℝ → ℂ := fun t => F (UpperHalfPlane.ofComplex (I * (t : ℂ)))
  have hg_inv : ∀ t : ℝ, 0 < t → g (((M : ℝ) * t)⁻¹) = -((M : ℂ) * (t : ℂ) ^ 2) * g t := by
    intro t ht
    have himt : 0 < (I * (t : ℂ)).im := by simp [ht]
    have h1 := hfr (UpperHalfPlane.ofComplex (I * (t : ℂ)))
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos himt] at h1
    have harg : -1 / ((M : ℂ) * (I * (t : ℂ))) = I * ((((M : ℝ) * t)⁻¹ : ℝ) : ℂ) := by
      push_cast
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp [hMne, htne, I_ne_zero]
      rw [I_sq]
    have hcoeff : (M : ℂ) * (I * (t : ℂ)) ^ 2 = -((M : ℂ) * (t : ℂ) ^ 2) := by
      ring_nf; rw [I_sq]; ring
    rw [harg, hcoeff] at h1
    dsimp only [g]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos himt]
    exact h1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hLHS : mellin (fun t : ℝ => g (((M : ℝ) * t)⁻¹)) (-1) = (M : ℂ) * mellin g 1 := by
    have h1 := mellin_comp_mul_left (fun u : ℝ => g u⁻¹) (-1 : ℂ) hMpos
    rw [mellin_comp_inv] at h1
    simpa [smul_eq_mul] using h1
  have hRHS : mellin (fun t : ℝ => g (((M : ℝ) * t)⁻¹)) (-1) = -((M : ℂ) * mellin g 1) := by
    unfold mellin
    have heq : Set.EqOn
        (fun t : ℝ => (t : ℂ) ^ ((-1 : ℂ) - 1) • g (((M : ℝ) * t)⁻¹))
        (fun t : ℝ => (-(M : ℂ)) • ((t : ℂ) ^ ((1 : ℂ) - 1) • g t))
        (Set.Ioi 0) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      simp only [smul_eq_mul, sub_self, Complex.cpow_zero, one_mul]
      rw [hg_inv t ht]
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hpow : (t : ℂ) ^ ((-1 : ℂ) - 1) = ((t : ℂ) ^ 2)⁻¹ := by
        rw [show (-1 : ℂ) - 1 = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
          show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg (α := ℂ), zpow_natCast]
      rw [hpow]
      field_simp [htne]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_smul]
    simp [smul_eq_mul]
  have h2M : ((2 : ℂ) * (M : ℂ)) * mellin g 1 = 0 := by
    linear_combination hRHS - hLHS
  exact (mul_eq_zero.mp h2M).resolve_left (mul_ne_zero two_ne_zero hMne)

/-- For odd squarefree `m ≡ 5` or `7 (mod 8)`, `L(fCongruentOdd m, 1) = 0`. -/
theorem L_fCongruentOdd_one_eq_zero_of_mod_eight {m : ℕ} [NeZero m]
    (hmod : m % 8 = 5 ∨ m % 8 = 7) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentOdd m) 1 = 0 := by
  have hodd : Odd m := ⟨m / 2, by omega⟩
  have hcop : Nat.Coprime 32 m := by
    have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using h2.pow_left 5
  have hsign : jacobiSym (-(32 : ℕ) : ℤ) m = -1 := by
    rw [show (-(32 : ℕ) : ℤ) = (-1) * 2 * (4 : ℤ) ^ 2 by norm_num, jacobiSym.mul_left,
      jacobiSym.mul_left, jacobiSym.at_neg_one hodd, jacobiSym.at_two hodd]
    have h4 : jacobiSym ((4 : ℤ) ^ 2) m = 1 := by
      apply jacobiSym.sq_one'
      have hcop4 : Nat.Coprime 4 m := by
        have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
      change Int.gcd ((4 : ℕ) : ℤ) m = 1
      rw [Int.gcd_natCast_natCast]; exact hcop4
    rcases hmod with h5 | h7
    · have hχ4 : ZMod.χ₄ (m : ZMod 4) = 1 := by
        have hz : (m : ZMod 4) = 1 := by rw [← ZMod.natCast_mod m 4, show m % 4 = 1 by omega]; rfl
        rw [hz]; rfl
      have hχ8 : ZMod.χ₈ (m : ZMod 8) = -1 := by
        have hz : (m : ZMod 8) = 5 := by rw [← ZMod.natCast_mod m 8, h5]; rfl
        rw [hz]; rfl
      rw [h4, hχ4, hχ8]; norm_num
    · have hχ4 : ZMod.χ₄ (m : ZMod 4) = -1 := by
        have hz : (m : ZMod 4) = 3 := by rw [← ZMod.natCast_mod m 4, show m % 4 = 3 by omega]; rfl
        rw [hz]; rfl
      have hχ8 : ZMod.χ₈ (m : ZMod 8) = 1 := by
        have hz : (m : ZMod 8) = 7 := by rw [← ZMod.natCast_mod m 8, h7]; rfl
        rw [hz]; rfl
      rw [h4, hχ4, hχ8]; norm_num
  have hfr := twistCuspForm_fricke (N := 32) (m := m) hcop fCM (-1)
    (fun τ => by simpa [neg_mul] using fCM_fricke τ)
  refine L_eq_zero_of_neg_fricke (fCongruentOdd m) fun τ => ?_
  have h1 := hfr τ
  rw [hsign] at h1
  simpa [fCongruentOdd] using h1

/-- For odd `m ≡ 3 (mod 4)` (corresponding to `n = 2 m ≡ 6 (mod 8)`), `L(fCongruentEven m, 1) = 0`. -/
theorem L_fCongruentEven_one_eq_zero_of_mod_four {m : ℕ} [NeZero m]
    (hmod : m % 4 = 3) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentEven m) 1 = 0 := by
  have hodd : Odd m := ⟨m / 2, by omega⟩
  have hcop : Nat.Coprime 64 m := by
    have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa [show (64 : ℕ) = 2 ^ 6 by norm_num] using h2.pow_left 6
  have hsign : jacobiSym (-(64 : ℕ) : ℤ) m = -1 := by
    rw [show (-(64 : ℕ) : ℤ) = (-1) * (8 : ℤ) ^ 2 by norm_num, jacobiSym.mul_left,
      jacobiSym.at_neg_one hodd]
    have h8 : jacobiSym ((8 : ℤ) ^ 2) m = 1 := by
      apply jacobiSym.sq_one'
      have hcop8 : Nat.Coprime 8 m := by
        have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_left 3
      change Int.gcd ((8 : ℕ) : ℤ) m = 1
      rw [Int.gcd_natCast_natCast]; exact hcop8
    have hχ4 : ZMod.χ₄ (m : ZMod 4) = -1 := by
      have hz : (m : ZMod 4) = 3 := by rw [← ZMod.natCast_mod m 4, hmod]; rfl
      rw [hz]; rfl
    rw [h8, hχ4]; norm_num
  have hfr := twistCuspForm_fricke (N := 64) (m := m) hcop fCM2 (-1)
    (fun τ => by simpa [neg_mul] using fCM2_fricke τ)
  refine L_eq_zero_of_neg_fricke (fCongruentEven m) fun τ => ?_
  have h1 := hfr τ
  rw [hsign] at h1
  simpa [fCongruentEven] using h1

end Conjectures.MathEncyclopedia.TunnellConverseOdd
