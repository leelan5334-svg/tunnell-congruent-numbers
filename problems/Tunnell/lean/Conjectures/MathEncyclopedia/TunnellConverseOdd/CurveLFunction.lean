import Conjectures.MathEncyclopedia.TunnellConverseOdd.Bridge
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMTwist
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Convex

/-!
# Local Euler Factors and L-Function Identity for `E_n`

For every squarefree `n : ℕ` (`n ≠ 0`) and every prime `p : ℕ`, we compute the local polynomial
`((congruentCurve n).baseChange (Padic p)).localPolynomial (PadicInt p)`:
- At `p = 2` and at odd primes `p ∣ n`: `E_n` has additive reduction, so `localPolynomial = 1`.
- At odd primes `p ∤ n`: `E_n` has good reduction, and `#E_n(𝔽_p) = p + 1 - congruentCoeff n p`,
  proved via a `t ↦ -t` pairing for `p % 4 = 3` and Gauss's Jacobi sum theorem in `ℤ[i]` for
  `p % 4 = 1`.

Combining the local polynomials with `congruentCoeff_mul`, `congruentCoeff_prime_pow_rec`,
`congruentCoeff_prime_sq_le`, `EulerProduct.eulerProduct_hasProd`, `CuspForm.hasSum_L`, and
analytic continuation on `{s : ℂ | 3 / 2 < s.re}`, we prove:
- `hasProd_congruentCurve_fCongruentOdd` (for odd squarefree `m`)
- `hasProd_congruentCurve_fCongruentEven` (for even squarefree `2 * m`)
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open Complex Filter Topology Polynomial ArithmeticFunction CongruenceSubgroup
open scoped Classical

/-! ### Part 1: Point-count bijections under ring equivalences and variable changes -/

private lemma card_point_map_ringEquiv {F K : Type*} [Field F] [Field K]
    (e : F ≃+* K) (W : WeierstrassCurve.Affine F) :
    Nat.card (W.map e.toRingHom).Point = Nat.card W.Point := by
  have he : Function.Injective e.toRingHom := e.injective
  refine Nat.card_congr ?_
  refine
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) (by
            have h1 := (W.map_nonsingular he (e.symm x) (e.symm y)).mp
            exact h1 (by simpa using h))
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) ((W.map_nonsingular he x y).mpr h)
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h => simp
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h => simp }

private lemma variableChange_equation_iff {F : Type*} [Field F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve.Affine F) (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor <;> intro h
  · have hmul := congrArg (fun z => (C.u : F) ^ 6 * z) h
    have hL : (C.u : F) ^ 6 * (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y) -
        (C.u : F) ^ 6 * (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
        (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t) * x +
        (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁)) = 0 := sub_eq_zero.mpr hmul
    have halg : (((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
        W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) = 0 := by
      field_simp [hu] at hL ⊢
      linear_combination hL
    exact sub_eq_zero.mp halg
  · have hsub : (((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
        W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) = 0 := sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    field_simp [hu]
    linear_combination hsub

private lemma card_point_variableChange {F : Type*} [Field F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve.Affine F)
    (hΔ : W.Δ ≠ 0) :
    Nat.card (C • W).toAffine.Point = Nat.card W.Point := by
  have hΔ' : (C • W).toAffine.Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔ
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  refine Nat.card_congr ?_
  refine
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h =>
          .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
            ((W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
              ((variableChange_equation_iff C W x y).mp h.1))
      invFun := fun P => match P with
        | .zero => .zero
        | .some X Y h =>
          let x := (X - C.r) / (C.u : F) ^ 2
          let y := (Y - (C.u : F) ^ 2 * C.s * x - C.t) / (C.u : F) ^ 3
          .some x y (((C • W).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
            ((variableChange_equation_iff C W x y).mpr (by
              have hx : (C.u : F) ^ 2 * x + C.r = X := by
                dsimp only [x]; field_simp [hu]; ring
              have hy : (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t = Y := by
                dsimp only [y]; field_simp [hu]; ring
              rw [hx, hy]; exact h.1)))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu]; ring)
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some X Y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu]; ring) }

/-! ### Part 2: `p`-adic valuation helpers and bad/good reduction of `E_n` -/

section PadicReduction

variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev vp (p : ℕ) [Fact p.Prime] :
    Valuation ℚ_[p] (WithZero (Multiplicative ℤ)) :=
  (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]

private lemma vp_of_padicInt (a : ℤ_[p]) :
    vp p (algebraMap ℤ_[p] ℚ_[p] a) =
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation a :=
  IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap _ a

private lemma vp_p :
    vp p (p : ℚ_[p]) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  have hcast : (p : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) := by simp
  rw [hcast, vp_of_padicInt]
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
    (v := IsDiscreteValuationRing.maximalIdeal ℤ_[p]) hp0 PadicInt.maximalIdeal_eq_span_p

private lemma vp_nat_eq_one_of_not_dvd {m : ℕ} (hpm : ¬ p ∣ m) :
    vp p (m : ℚ_[p]) = 1 := by
  have hcast : (m : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (m : ℤ_[p]) := by simp
  rw [hcast]
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  change (m : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  intro ⟨r, hr⟩
  have h0 : PadicInt.residueField (IsLocalRing.residue ℤ_[p] (m : ℤ_[p])) = 0 := by
    rw [hr, map_mul, map_mul]
    have hpz : IsLocalRing.residue ℤ_[p] (p : ℤ_[p]) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    simp [hpz]
  have hmz : (m : ZMod p) = 0 := by simpa using h0
  exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hmz)

private lemma vp_nat_squarefree_dvd {m : ℕ} (hsq : Squarefree m) (hpm : p ∣ m) :
    vp p (m : ℚ_[p]) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  obtain ⟨k, rfl⟩ := hpm
  have hpk : ¬ p ∣ k := by
    intro hdk
    obtain ⟨j, rfl⟩ := hdk
    have hsq2 : p * p ∣ p * (p * j) := ⟨j, by ring⟩
    exact (Fact.out : p.Prime).not_isUnit (hsq p hsq2)
  rw [Nat.cast_mul, map_mul, vp_p, vp_nat_eq_one_of_not_dvd hpk, mul_one]

private lemma vp_unit_eq_ofAdd (u : (ℚ_[p])ˣ) :
    ∃ k : ℤ, vp p (u : ℚ_[p]) = WithZero.coe (Multiplicative.ofAdd (-k)) := by
  have hne : vp p (u : ℚ_[p]) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact u.ne_zero
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hne
  refine ⟨-(Multiplicative.toAdd g), ?_⟩
  rw [neg_neg, ofAdd_toAdd, hg]

private lemma ofAdd_le_one_iff (a : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : WithZero (Multiplicative ℤ)) ≤ 1 ↔ a ≤ 0 := by
  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) by rfl,
    WithZero.coe_le_coe]
  exact Multiplicative.ofAdd_le

private lemma ofAdd_lt_one_iff (a : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : WithZero (Multiplicative ℤ)) < 1 ↔ a < 0 := by
  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) by rfl,
    WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

private lemma ofAdd_eq_one_iff (a : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : WithZero (Multiplicative ℤ)) = 1 ↔ a = 0 := by
  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) by rfl,
    WithZero.coe_inj]
  exact Multiplicative.ofAdd.injective.eq_iff

private lemma congruentCurve_baseChange_Δ (n : ℕ) :
    ((congruentCurve n).baseChange ℚ_[p]).Δ = 64 * (n : ℚ_[p]) ^ 6 := by
  change ((congruentCurve n).map (algebraMap ℚ ℚ_[p])).Δ = 64 * (n : ℚ_[p]) ^ 6
  rw [WeierstrassCurve.map_Δ, congruentCurve_Δ]
  simp

private lemma congruentCurve_baseChange_c₄ (n : ℕ) :
    ((congruentCurve n).baseChange ℚ_[p]).c₄ = 48 * (n : ℚ_[p]) ^ 2 := by
  have hc₄ : (congruentCurve n).c₄ = 48 * (n : ℚ) ^ 2 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, congruentCurve]
    ring
  change ((congruentCurve n).map (algebraMap ℚ ℚ_[p])).c₄ = 48 * (n : ℚ_[p]) ^ 2
  rw [WeierstrassCurve.map_c₄, hc₄]
  simp

private lemma minimal_c₄_cube_eq_1728_Δ (n : ℕ) :
    let W := (congruentCurve n).baseChange ℚ_[p]
    let W' := W.minimal ℤ_[p]
    W'.c₄ ^ 3 = 1728 * W'.Δ := by
  intro W W'
  let C := (W.exists_isMinimal ℤ_[p]).choose
  change (C • W).c₄ ^ 3 = 1728 * (C • W).Δ
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    congruentCurve_baseChange_c₄, congruentCurve_baseChange_Δ]
  ring

private lemma padicInt_two_c₄_ne_neg_two (I : WeierstrassCurve ℤ_[2]) :
    vp 2 (algebraMap ℤ_[2] ℚ_[2] I.c₄) ≠
      WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
  have h2val : vp 2 (2 : ℚ_[2]) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    simpa using vp_p (p := 2)
  have hid : I.c₄ = I.a₁ ^ 4 + 8 * (I.a₁ ^ 2 * I.a₂ + 2 * I.a₂ ^ 2 - 3 * I.b₄) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  let rest : ℤ_[2] := I.a₁ ^ 2 * I.a₂ + 2 * I.a₂ ^ 2 - 3 * I.b₄
  have h8 : vp 2 (algebraMap ℤ_[2] ℚ_[2] (8 * rest)) ≤
      WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
    rw [map_mul, map_mul]
    have h8eq : (algebraMap ℤ_[2] ℚ_[2] (8 : ℤ_[2])) = (2 : ℚ_[2]) ^ 3 := by
      simp only [map_ofNat]; norm_num
    rw [h8eq, map_pow, h2val]
    have hr : vp 2 (algebraMap ℤ_[2] ℚ_[2] rest) ≤ 1 :=
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ rest
    calc (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 3 * vp 2 (algebraMap ℤ_[2] ℚ_[2] rest)
        ≤ (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hr (zero_le)
      _ = WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
          rw [mul_one, ← WithZero.coe_pow, ← ofAdd_nsmul]; rfl
  have ha1_le : vp 2 (algebraMap ℤ_[2] ℚ_[2] I.a₁) ≤ 1 :=
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ I.a₁
  by_cases ha1 : vp 2 (algebraMap ℤ_[2] ℚ_[2] I.a₁) = 1
  · have hpow : vp 2 (algebraMap ℤ_[2] ℚ_[2] (I.a₁ ^ 4)) = 1 := by
      rw [map_pow, map_pow, ha1, one_pow]
    have hlt : vp 2 (algebraMap ℤ_[2] ℚ_[2] (8 * rest)) <
        vp 2 (algebraMap ℤ_[2] ℚ_[2] (I.a₁ ^ 4)) := by
      rw [hpow]
      exact lt_of_le_of_lt h8 ((ofAdd_lt_one_iff (-3)).mpr (by omega))
    have heq : vp 2 (algebraMap ℤ_[2] ℚ_[2] I.c₄) = 1 := by
      rw [hid, map_add, Valuation.map_add_eq_of_lt_left _ hlt, hpow]
    rw [heq]
    intro h
    have := (ofAdd_eq_one_iff (-2)).mp h.symm
    omega
  · have ha1_lt : vp 2 (algebraMap ℤ_[2] ℚ_[2] I.a₁) < 1 := lt_of_le_of_ne ha1_le ha1
    have ha1_le_neg1 : vp 2 (algebraMap ℤ_[2] ℚ_[2] I.a₁) ≤
        WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
      rcases eq_or_ne (vp 2 (algebraMap ℤ_[2] ℚ_[2] I.a₁)) 0 with h0 | hne
      · rw [h0]; exact zero_le
      · obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hne
        rw [← hg] at ha1_lt ⊢
        rw [← ofAdd_toAdd g] at ha1_lt ⊢
        have hltz : Multiplicative.toAdd g < 0 := (ofAdd_lt_one_iff _).mp ha1_lt
        rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
        omega
    have hpow : vp 2 (algebraMap ℤ_[2] ℚ_[2] (I.a₁ ^ 4)) ≤
        WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
      rw [map_pow, map_pow]
      calc vp 2 (algebraMap ℤ_[2] ℚ_[2] I.a₁) ^ 4
          ≤ (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 4 := pow_le_pow_left' ha1_le_neg1 4
        _ = WithZero.coe (Multiplicative.ofAdd (-4 : ℤ)) := by
            rw [← WithZero.coe_pow, ← ofAdd_nsmul]; rfl
        _ ≤ WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
            rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; omega
    have hle3 : vp 2 (algebraMap ℤ_[2] ℚ_[2] I.c₄) ≤
        WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
      rw [hid, map_add]
      exact (vp 2).map_add_le_max' _ _ |>.trans (max_le hpow h8)
    intro h
    rw [h, WithZero.coe_le_coe, Multiplicative.ofAdd_le] at hle3
    omega

private lemma congruentCurve_additive_at_two {n : ℕ} (hsq : Squarefree n) :
    (((congruentCurve n).baseChange ℚ_[2]).minimal ℤ_[2]).HasAdditiveReduction ℤ_[2] := by
  let W := (congruentCurve n).baseChange ℚ_[2]
  let C := (W.exists_isMinimal ℤ_[2]).choose
  let W' := W.minimal ℤ_[2]
  have hW'_def : W' = C • W := rfl
  obtain ⟨k, hk⟩ := vp_unit_eq_ofAdd (p := 2) C.u
  have hinv_u : vp 2 ((C.u⁻¹ : (ℚ_[2])ˣ) : ℚ_[2]) = WithZero.coe (Multiplicative.ofAdd k) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hk, ← WithZero.coe_inv, ← ofAdd_neg, neg_neg]
  have h2val : vp 2 (2 : ℚ_[2]) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    simpa using vp_p (p := 2)
  have h3val : vp 2 (3 : ℚ_[2]) = 1 := by
    simpa using vp_nat_eq_one_of_not_dvd (p := 2) (m := 3) (by decide)
  have h64 : vp 2 (64 : ℚ_[2]) = WithZero.coe (Multiplicative.ofAdd (-6 : ℤ)) := by
    rw [show (64 : ℚ_[2]) = (2 : ℚ_[2]) ^ 6 by norm_num, map_pow, h2val,
      ← WithZero.coe_pow, ← ofAdd_nsmul]; rfl
  have hΔ_le : vp 2 W'.Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq ℤ_[2] W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hΔ_lt : vp 2 W'.Δ < 1 := by
    by_cases h2n : 2 ∣ n
    · have hvn : vp 2 (n : ℚ_[2]) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
        vp_nat_squarefree_dvd (p := 2) hsq h2n
      have hvΔ : vp 2 W'.Δ = WithZero.coe (Multiplicative.ofAdd (12 * k - 12)) := by
        rw [hW'_def, WeierstrassCurve.variableChange_Δ, congruentCurve_baseChange_Δ,
          map_mul, map_mul, map_pow, map_pow, hinv_u, h64, hvn,
          ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_mul,
          ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add, ← ofAdd_add]
        apply congrArg WithZero.coe; apply congrArg Multiplicative.ofAdd
        simp only [nsmul_eq_mul]; norm_num; ring
      have h48 : vp 2 (48 : ℚ_[2]) = WithZero.coe (Multiplicative.ofAdd (-4 : ℤ)) := by
        rw [show (48 : ℚ_[2]) = (2 : ℚ_[2]) ^ 4 * (3 : ℚ_[2]) by norm_num, map_mul, map_pow,
          h2val, h3val, mul_one, ← WithZero.coe_pow, ← ofAdd_nsmul]; rfl
      have hvc4 : vp 2 W'.c₄ = WithZero.coe (Multiplicative.ofAdd (4 * k - 6)) := by
        rw [hW'_def, WeierstrassCurve.variableChange_c₄, congruentCurve_baseChange_c₄,
          map_mul, map_mul, map_pow, map_pow, hinv_u, h48, hvn,
          ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_mul,
          ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add, ← ofAdd_add]
        apply congrArg WithZero.coe; apply congrArg Multiplicative.ofAdd
        simp only [nsmul_eq_mul]; norm_num; ring
      rw [hvΔ] at hΔ_le ⊢
      have hk_le : 12 * k - 12 ≤ 0 := (ofAdd_le_one_iff _).mp hΔ_le
      have hk_ne : k ≠ 1 := by
        intro hk1
        rw [hk1] at hvc4
        have hbad := padicInt_two_c₄_ne_neg_two (W'.integralModel ℤ_[2])
        rw [WeierstrassCurve.integralModel_c₄_eq] at hbad
        exact hbad (by simpa using hvc4)
      exact (ofAdd_lt_one_iff _).mpr (by omega)
    · have hvn : vp 2 (n : ℚ_[2]) = 1 := vp_nat_eq_one_of_not_dvd (p := 2) h2n
      have hvΔ : vp 2 W'.Δ = WithZero.coe (Multiplicative.ofAdd (12 * k - 6)) := by
        rw [hW'_def, WeierstrassCurve.variableChange_Δ, congruentCurve_baseChange_Δ,
          map_mul, map_mul, map_pow, map_pow, hinv_u, h64, hvn, one_pow, mul_one,
          ← WithZero.coe_pow, ← WithZero.coe_mul, ← ofAdd_nsmul, ← ofAdd_add]
        apply congrArg WithZero.coe; apply congrArg Multiplicative.ofAdd
        simp only [nsmul_eq_mul]; norm_num; ring
      rw [hvΔ] at hΔ_le ⊢
      have hk_le : 12 * k - 6 ≤ 0 := (ofAdd_le_one_iff _).mp hΔ_le
      exact (ofAdd_lt_one_iff _).mpr (by omega)
  have hc₄_lt : vp 2 W'.c₄ < 1 := by
    have h1728 : vp 2 (1728 : ℚ_[2]) ≤ 1 := by
      have : (1728 : ℚ_[2]) = algebraMap ℤ_[2] ℚ_[2] (1728 : ℤ_[2]) :=
        (map_ofNat (algebraMap ℤ_[2] ℚ_[2]) 1728).symm
      rw [this]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    have hcube : vp 2 W'.c₄ ^ 3 < 1 := by
      rw [← map_pow, minimal_c₄_cube_eq_1728_Δ (p := 2) n, map_mul]
      calc vp 2 (1728 : ℚ_[2]) * vp 2 W'.Δ
          ≤ 1 * vp 2 W'.Δ := mul_le_mul_of_nonneg_right h1728 (zero_le)
        _ = vp 2 W'.Δ := one_mul _
        _ < 1 := hΔ_lt
    by_contra hge
    have hge1 : 1 ≤ vp 2 W'.c₄ := not_lt.mp hge
    have hge3 : 1 ≤ vp 2 W'.c₄ ^ 3 := by simpa using pow_le_pow_left' hge1 3
    exact not_lt.mpr hge3 hcube
  exact ⟨hΔ_lt, hc₄_lt⟩

private lemma congruentCurve_additive_at_odd_dvd {n : ℕ} (hsq : Squarefree n)
    (hp2 : p ≠ 2) (hpn : p ∣ n) :
    (((congruentCurve n).baseChange ℚ_[p]).minimal ℤ_[p]).HasAdditiveReduction ℤ_[p] := by
  let W := (congruentCurve n).baseChange ℚ_[p]
  let C := (W.exists_isMinimal ℤ_[p]).choose
  let W' := W.minimal ℤ_[p]
  have hW'_def : W' = C • W := rfl
  obtain ⟨k, hk⟩ := vp_unit_eq_ofAdd (p := p) C.u
  have hinv_u : vp p ((C.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) = WithZero.coe (Multiplicative.ofAdd k) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hk, ← WithZero.coe_inv, ← ofAdd_neg, neg_neg]
  have hp_not_dvd_2 : ¬ p ∣ 2 := fun h =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  have h2val : vp p (2 : ℚ_[p]) = 1 := by simpa using vp_nat_eq_one_of_not_dvd hp_not_dvd_2
  have h64 : vp p (64 : ℚ_[p]) = 1 := by
    rw [show (64 : ℚ_[p]) = (2 : ℚ_[p]) ^ 6 by norm_num, map_pow, h2val, one_pow]
  have hvn : vp p (n : ℚ_[p]) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    vp_nat_squarefree_dvd hsq hpn
  have hvΔ : vp p W'.Δ = WithZero.coe (Multiplicative.ofAdd (12 * k - 6)) := by
    rw [hW'_def, WeierstrassCurve.variableChange_Δ, congruentCurve_baseChange_Δ,
      map_mul, map_mul, map_pow, map_pow, hinv_u, h64, one_mul, hvn,
      ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul,
      ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    apply congrArg WithZero.coe; apply congrArg Multiplicative.ofAdd
    simp only [nsmul_eq_mul]; norm_num; ring
  have hΔ_le : vp p W'.Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq ℤ_[p] W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  rw [hvΔ] at hΔ_le
  have hk_le : 12 * k - 6 ≤ 0 := (ofAdd_le_one_iff _).mp hΔ_le
  have hk_nonpos : k ≤ 0 := by omega
  have hΔ_lt : vp p W'.Δ < 1 := by
    rw [hvΔ]; exact (ofAdd_lt_one_iff _).mpr (by omega)
  have h48_le : vp p (48 : ℚ_[p]) ≤ 1 := by
    have : (48 : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (48 : ℤ_[p]) :=
      (map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 48).symm
    rw [this]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hc₄_lt : vp p W'.c₄ < 1 := by
    rw [hW'_def, WeierstrassCurve.variableChange_c₄, congruentCurve_baseChange_c₄,
      map_mul, map_mul, map_pow, map_pow, hinv_u, hvn]
    calc (WithZero.coe (Multiplicative.ofAdd k)) ^ 4 *
          (vp p (48 : ℚ_[p]) * (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2)
        ≤ (WithZero.coe (Multiplicative.ofAdd k)) ^ 4 *
          (1 * (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2) := by
            gcongr
      _ = WithZero.coe (Multiplicative.ofAdd (4 * k - 2)) := by
          rw [one_mul, ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul,
            ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
          apply congrArg WithZero.coe; apply congrArg Multiplicative.ofAdd
          simp only [nsmul_eq_mul]; norm_num; ring
      _ < 1 := (ofAdd_lt_one_iff _).mpr (by omega)
  exact ⟨hΔ_lt, hc₄_lt⟩

private lemma localPolynomial_eq_one_of_additive {W : WeierstrassCurve ℚ_[p]}
    (hadd : (W.minimal ℤ_[p]).HasAdditiveReduction ℤ_[p]) :
    W.localPolynomial ℤ_[p] = 1 := by
  unfold WeierstrassCurve.localPolynomial
  have h1 : ¬ (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p] := hadd.not_hasGoodReduction
  have h2 : ¬ (W.minimal ℤ_[p]).HasMultiplicativeReduction ℤ_[p] :=
    hadd.not_hasMultiplicativeReduction
  have h3 : ¬ (W.minimal ℤ_[p]).HasSplitMultiplicativeReduction ℤ_[p] :=
    fun h => h2 h.toHasMultiplicativeReduction
  simp only [h1, h2, h3, ↓reduceIte]

/-- The congruent number curve reduced modulo `p`, `y^2 = x^3 - n^2 x` over `ZMod p`. -/
def congruentCurveZMod (p n : ℕ) : WeierstrassCurve.Affine (ZMod p) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -((n : ZMod p) ^ 2)
  a₆ := 0

private lemma congruentCurve_good_at_odd_not_dvd {n : ℕ} (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    let W := (congruentCurve n).baseChange ℚ_[p]
    (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p] ∧
      Nat.card ((W.minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point =
        Nat.card (congruentCurveZMod p n).Point := by
  intro W
  let W_int : WeierstrassCurve ℤ_[p] :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((n : ℤ_[p]) ^ 2), a₆ := 0 }
  have hW_int_eq : W = W_int.baseChange ℚ_[p] := by
    ext <;> simp [W, W_int, congruentCurve, WeierstrassCurve.baseChange]
  have : W.IsIntegral ℤ_[p] := ⟨⟨W_int, hW_int_eq⟩⟩
  have hp_not_dvd_2 : ¬ p ∣ 2 := fun h =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  have h2val : vp p (2 : ℚ_[p]) = 1 := by simpa using vp_nat_eq_one_of_not_dvd hp_not_dvd_2
  have hvΔ_W : vp p W.Δ = 1 := by
    rw [congruentCurve_baseChange_Δ, map_mul, map_pow,
      show (64 : ℚ_[p]) = (2 : ℚ_[p]) ^ 6 by norm_num, map_pow,
      h2val, vp_nat_eq_one_of_not_dvd hpn, one_pow, mul_one]
  let C := (W.exists_isMinimal ℤ_[p]).choose
  let W' := W.minimal ℤ_[p]
  have hW'_def : W' = C • W := rfl
  have hmin_ge : vp p W.Δ ≤ vp p W'.Δ := by
    have hCinv : WeierstrassCurve.IsIntegral ℤ_[p] (C⁻¹ • W') := by
      rw [hW'_def, ← mul_smul, inv_mul_cancel, one_smul]
      exact this
    have hmax := (inferInstance : W'.IsMinimal ℤ_[p]).val_Δ_maximal.2 hCinv
    have hle_aux : WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C⁻¹ • W') ≤
        WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W') := by
      rcases le_total (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C⁻¹ • W'))
          (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W')) with
        hle | hge
      · exact hle
      · exact hmax hge
    change (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C⁻¹ • W')).1 ≤
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W')).1
      at hle_aux
    rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W'] at hle_aux
    rw [hW'_def, ← mul_smul, inv_mul_cancel, one_smul,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W] at hle_aux
    exact hle_aux
  have hΔ'_le : vp p W'.Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq ℤ_[p] W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hΔ'_eq : vp p W'.Δ = 1 := le_antisymm hΔ'_le (hvΔ_W ▸ hmin_ge)
  have hgood : W'.HasGoodReduction ℤ_[p] := ⟨hΔ'_eq⟩
  refine ⟨hgood, ?_⟩
  have hvu : vp p (C.u : ℚ_[p]) = 1 := by
    obtain ⟨k, hk⟩ := vp_unit_eq_ofAdd (p := p) C.u
    have hinv_u : vp p ((C.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) = WithZero.coe (Multiplicative.ofAdd k) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hk, ← WithZero.coe_inv, ← ofAdd_neg, neg_neg]
    have h12 : vp p W'.Δ = WithZero.coe (Multiplicative.ofAdd (12 * k)) := by
      rw [hW'_def, WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hinv_u, hvΔ_W, mul_one,
        ← WithZero.coe_pow, ← ofAdd_nsmul]; rfl
    rw [hΔ'_eq] at h12
    have hk0 : 12 * k = 0 := (ofAdd_eq_one_iff _).mp h12.symm
    have : k = 0 := by omega
    rw [hk, this, neg_zero]; rfl
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hvu.le
  have hvu_inv : vp p ((C.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hvu, inv_one]
  obtain ⟨vR, hvR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hvu_inv.le
  have huv : uR * vR = 1 := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul, map_one, huR, hvR, Units.val_inv_eq_inv_val, mul_inv_cancel₀ C.u.ne_zero]
  let uUnit : (ℤ_[p])ˣ := ⟨uR, vR, huv, mul_comm uR vR ▸ huv⟩
  obtain ⟨CR, hCR⟩ := WeierstrassCurve.variableChange_integral_of_u_integral
    (R := ℤ_[p]) (K := ℚ_[p]) (W := W) (W' := W') (CK := C) hW'_def.symm (u := uUnit) huR
  have hCR_eq : CR • W_int = W'.integralModel ℤ_[p] := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    change (CR • W_int).map (algebraMap ℤ_[p] ℚ_[p]) = (W'.integralModel ℤ_[p]).baseChange ℚ_[p]
    rw [WeierstrassCurve.baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange]
    have hCR_bc : CR.map (algebraMap ℤ_[p] ℚ_[p]) = C := hCR
    have hW_map : W_int.map (algebraMap ℤ_[p] ℚ_[p]) = W := hW_int_eq.symm
    rw [hCR_bc, hW_map, ← hW'_def]
  let redHom : ℤ_[p] →+* ZMod p :=
    PadicInt.residueField.toRingHom.comp (IsLocalRing.residue ℤ_[p])
  have hmap_W' : (W'.reduction ℤ_[p]).map PadicInt.residueField.toRingHom =
      (CR.map redHom) • (W_int.map redHom) := by
    rw [WeierstrassCurve.reduction, WeierstrassCurve.map_map, ← hCR_eq,
      ← WeierstrassCurve.map_variableChange]
  have hmap_Wint : W_int.map redHom = congruentCurveZMod p n := by
    ext <;> simp [W_int, congruentCurveZMod, redHom]
  have hΔ_mod : (congruentCurveZMod p n).Δ ≠ 0 := by
    have hΔz : (congruentCurveZMod p n).Δ = 64 * (n : ZMod p) ^ 6 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, congruentCurveZMod]
      ring
    rw [hΔz]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      exact hp_not_dvd_2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    have hn : (n : ZMod p) ≠ 0 := fun h0 => hpn ((ZMod.natCast_eq_zero_iff n p).mp h0)
    have h64 : (64 : ZMod p) = (2 : ZMod p) ^ 6 := by norm_num
    rw [h64]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 hn)
  calc Nat.card (W'.reduction ℤ_[p]).toAffine.Point
      = Nat.card ((W'.reduction ℤ_[p]).map PadicInt.residueField.toRingHom).toAffine.Point :=
        (card_point_map_ringEquiv PadicInt.residueField (W'.reduction ℤ_[p]).toAffine).symm
    _ = Nat.card ((CR.map redHom) • (congruentCurveZMod p n)).toAffine.Point := by
        rw [hmap_W', hmap_Wint]
    _ = Nat.card (congruentCurveZMod p n).Point :=
        card_point_variableChange (CR.map redHom) (congruentCurveZMod p n) hΔ_mod

end PadicReduction

/-! ### Part 3: Point count `#E_n(𝔽_p)` and Gauss's theorem in `ℤ[i]` -/

section PointCount

variable {p : ℕ} [Fact p.Prime]

private lemma card_sq_eq (hp2 : p ≠ 2) (a : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = a)).card : ℤ) =
      1 + quadraticChar (ZMod p) a := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)
  by_cases ha : a = 0
  · subst ha
    have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton, quadraticChar_zero]; norm_num
  · by_cases hsq : IsSquare a
    · obtain ⟨r, hr⟩ := hsq
      have hr2 : r ^ 2 = a := by rw [sq, ← hr]
      have hr0 : r ≠ 0 := fun h0 => ha (by rw [← hr2, h0, zero_pow (by decide)])
      have hne_neg : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2r).elim h2ne hr0
      have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = a) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hne_neg, (quadraticChar_one_iff_isSquare ha).mpr ⟨r, hr⟩]
      norm_num
    · have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = a) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hfilt, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      norm_num

private lemma trace_congruentCurveZMod_eq (hp2 : p ≠ 2) {n : ℕ} (hpn : ¬ p ∣ n) :
    ((p : ℤ) + 1 - (Nat.card (congruentCurveZMod p n).Point : ℤ)) =
      legendreSym p (n : ℤ) * (- ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t)) := by
  let E := congruentCurveZMod p n
  have hp_not_dvd_2 : ¬ p ∣ 2 := fun h =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  have hd0 : (n : ZMod p) ≠ 0 := fun h0 => hpn ((ZMod.natCast_eq_zero_iff n p).mp h0)
  have hΔ : E.Δ ≠ 0 := by
    have hΔz : E.Δ = 64 * (n : ZMod p) ^ 6 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, E, congruentCurveZMod]
      ring
    rw [hΔz, show (64 : ZMod p) = (2 : ZMod p) ^ 6 by norm_num]
    have h2 : (2 : ZMod p) ≠ 0 := fun h0 =>
      hp_not_dvd_2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 hd0)
  have heq_iff : ∀ x y : ZMod p, E.Equation x y ↔ y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E, congruentCurveZMod]
    constructor <;> intro h <;> linear_combination h
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 - (n : ZMod p) ^ 2 * q.1)
  have hcard_pt : Nat.card E.Point = 1 + S.card := by
    have hequiv : E.Point ≃ Option { q : ZMod p × ZMod p // q ∈ S } :=
      { toFun := fun P => match P with
          | .zero => none
          | .some x y h => some ⟨(x, y), by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (heq_iff x y).mp h.1⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨(x, y), h⟩ => .some x y ((E.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
              ((heq_iff x y).mpr (by simpa [S] using h)))
        left_inv := fun P => by cases P <;> rfl
        right_inv := fun o => by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl }
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, add_comm]
  have hS_card : (S.card : ℤ) =
      ∑ x : ZMod p, (1 + quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x)) := by
    have hbi : S = Finset.univ.biUnion (fun x : ZMod p =>
        (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x)).image
          (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp [S]
    rw [hbi, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by simpa using h)]
      exact card_sq_eq hp2 _
    · intro x₁ _ x₂ _ hne
      exact Finset.disjoint_left.mpr fun q hq1 hq2 => by
        simp only [Finset.mem_image] at hq1 hq2
        obtain ⟨_, _, rfl⟩ := hq1
        obtain ⟨_, _, hq⟩ := hq2
        exact hne (congrArg Prod.fst hq).symm
  have hsum_eq : ∑ x : ZMod p, (1 + quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x)) =
      (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
  have hsub : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x) =
      legendreSym p (n : ℤ) * ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (n : ZMod p) hd0)
      (fun x : ZMod p => quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x))]
    simp only [Equiv.mulLeft₀_apply]
    have hterm : ∀ t : ZMod p,
        quadraticChar (ZMod p) (((n : ZMod p) * t) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * t)) =
          legendreSym p (n : ℤ) * quadraticChar (ZMod p) (t ^ 3 - t) := by
      intro t
      have hfac : ((n : ZMod p) * t) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * t) =
          (n : ZMod p) * (n : ZMod p) ^ 2 * (t ^ 3 - t) := by ring
      rw [hfac, map_mul, map_mul, map_pow, quadraticChar_sq_one hd0, mul_one]
      simp [legendreSym]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum]
  rw [hcard_pt]
  push_cast
  rw [hS_card, hsum_eq, hsub]
  ring

private lemma sum_cubic_three_mod_four (hp3 : p % 4 = 3) :
    - ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) = cmCoeff p := by
  rw [cmCoeff_eq_zero_of_mod_four_ne_one (by omega)]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card]
    have h4 : (p : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod p 4, hp3]; rfl
    rw [h4]; decide
  have hsym : ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) =
      - ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) := by
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.neg (ZMod p))
        (fun t : ZMod p => quadraticChar (ZMod p) (t ^ 3 - t))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.neg_apply]
    have : (-t) ^ 3 - (-t) = (-1) * (t ^ 3 - t) := by ring
    rw [this, map_mul, hneg1]; ring
  omega

/-- Gauss's theorem (1814): for a prime `p ≡ 1 (mod 4)`,
`- ∑ t : ZMod p, χ₂(t^3 - t) = cmCoeff p = 2 * π.re` where `π = -J(χ₄, χ₂) ∈ ℤ[i]` is primary. -/
private lemma sum_cubic_one_mod_four (hp1 : p % 4 = 1) :
    - ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) = cmCoeff p := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card]
    have h4 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, hp1]; rfl
    rw [h4]; decide
  -- Construct a multiplicative character `χ : MulChar (ZMod p) GaussianInt` of order 4.
  let I_G : GaussianInt := ⟨0, 1⟩
  have hI_sq : I_G ^ 2 = (-1 : GaussianInt) := by ext <;> simp [I_G, sq]
  have hI_four : I_G ^ 4 = (1 : GaussianInt) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI_sq]; ring
  let I_Gu : GaussianIntˣ := ⟨I_G, -I_G, by ext <;> decide, by ext <;> decide⟩
  have hIu_val : (I_Gu : GaussianInt) = I_G := rfl
  have hIu_four : I_Gu ^ 4 = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one, hIu_val, hI_four])
  let p1 : ℕ := p - 1
  have hp1_pos : 0 < p1 := by have := hp.two_le; omega
  have : NeZero p1 := ⟨hp1_pos.ne'⟩
  have h4_dvd : 4 ∣ p1 := by omega
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
  have hord : orderOf g = p1 := by
    have := orderOf_eq_card_of_forall_mem_zpowers hg
    rwa [Nat.card_eq_fintype_card, ZMod.card_units] at this
  have hg_pow_p1 : g ^ p1 = 1 := hord ▸ pow_orderOf_eq_one g
  have hIu_pow_p1 : I_Gu ^ p1 = 1 := by
    obtain ⟨q, hq⟩ := h4_dvd
    rw [hq, pow_mul, hIu_four, one_pow]
  have hpow_mod : ∀ {G : Type} [Monoid G] (x : G), x ^ p1 = 1 →
      ∀ a b : ℕ, x ^ ((a + b) % p1) = x ^ a * x ^ b := by
    intro G _ x hx a b
    rw [← pow_add]
    have hdiv := Nat.div_add_mod (a + b) p1
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hx, one_pow, one_mul]
  let f : Multiplicative (ZMod p1) →* (ZMod p)ˣ :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        exact hpow_mod g hg_pow_p1 _ _ }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hmod : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD orderOf g] :=
      (pow_eq_pow_iff_modEq).mp hxy
    rw [hord] at hmod
    have hv : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
      exact hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective p1 hv)
  have hf_bij : Function.Bijective f := by
    have hcard : Fintype.card (Multiplicative (ZMod p1)) = Fintype.card (ZMod p)ˣ := by
      rw [Fintype.card_multiplicative, ZMod.card, ZMod.card_units]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  let e : Multiplicative (ZMod p1) ≃* (ZMod p)ˣ := MulEquiv.ofBijective f hf_bij
  let hI : Multiplicative (ZMod p1) →* GaussianIntˣ :=
    { toFun := fun x => I_Gu ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        exact hpow_mod I_Gu hIu_pow_p1 _ _ }
  let χ : MulChar (ZMod p) GaussianInt := MulChar.ofUnitHom (hI.comp e.symm.toMonoidHom)
  let χ₂ : MulChar (ZMod p) GaussianInt :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom GaussianInt)
  have hχ_unit : ∀ k : ZMod p1, χ ((g ^ k.val : (ZMod p)ˣ) : ZMod p) = I_G ^ k.val := by
    intro k
    have hek : e (Multiplicative.ofAdd k) = g ^ k.val := rfl
    rw [← hek]
    dsimp only [χ]
    rw [MulChar.ofUnitHom_coe]
    simp [hI, hIu_val]
  have hg_quad : quadraticChar (ZMod p) (g : ZMod p) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h0 => g.ne_zero (by rw [hy, h0, mul_zero])
    let yu : (ZMod p)ˣ := Units.mk0 y hy0
    have hgu : g = yu ^ 2 := by ext; simp [yu, sq, hy]
    have hpow : g ^ (p1 / 2) = 1 := by
      rw [hgu, ← pow_mul, show 2 * (p1 / 2) = p1 by omega]
      exact (ZMod.units_pow_card_sub_one_eq_one p yu)
    have hdvd : orderOf g ∣ p1 / 2 := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hχ_sq : ∀ x : ZMod p, χ x ^ 2 = χ₂ x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [MulChar.map_zero]
    · let u : (ZMod p)ˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ : ∃ k : ZMod p1, g ^ k.val = u :=
        ⟨Multiplicative.toAdd (e.symm u), e.apply_symm_apply u⟩
      have hx_eq : x = ((g ^ k.val : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
      rw [hx_eq, hχ_unit k, ← pow_mul, mul_comm, pow_mul, hI_sq]
      change (-1 : GaussianInt) ^ k.val = ((quadraticChar (ZMod p) ((g ^ k.val : (ZMod p)ˣ) : ZMod p) : ℤ) : GaussianInt)
      rw [Units.val_pow_eq_pow_val, map_pow, hg_quad]
      push_cast; rfl
  have hχ_vals : ∀ x : ZMod p, x ≠ 0 →
      χ x = 1 ∨ χ x = -1 ∨ χ x = I_G ∨ χ x = -I_G := by
    intro x hx
    let u : (ZMod p)ˣ := Units.mk0 x hx
    obtain ⟨k, hk⟩ : ∃ k : ZMod p1, g ^ k.val = u :=
      ⟨Multiplicative.toAdd (e.symm u), e.apply_symm_apply u⟩
    have hx_eq : x = ((g ^ k.val : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
    rw [hx_eq, hχ_unit k]
    have hdiv := Nat.div_add_mod k.val 4
    rw [← hdiv, pow_add, pow_mul, hI_four, one_pow, one_mul]
    have hlt : k.val % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases (k.val % 4)
    · left; simp
    · right; right; left; simp
    · right; left; exact hI_sq
    · right; right; right; rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hI_sq]; ring
  have hχ_star_mul : ∀ x : ZMod p, x ≠ 0 → χ x * star (χ x) = 1 := by
    intro x hx
    rcases hχ_vals x hx with h | h | h | h <;> rw [h] <;> ext <;> simp [I_G]
  let χs : MulChar (ZMod p) GaussianInt := χ.ringHomComp (starRingEnd GaussianInt)
  have hχ_ne_one : χ ≠ 1 := by
    intro h
    have h1 : χ (g : ZMod p) = 1 := by
      rw [h, MulChar.one_apply g.isUnit]
    have hg1 : g ^ (1 : ZMod p1).val = g := by
      have : (1 : ZMod p1).val = 1 := by
        rw [ZMod.val_one'']; omega
      rw [this, pow_one]
    have h2 : χ (g : ZMod p) = I_G := by
      have hv : (1 : ZMod p1).val = 1 := ZMod.val_one'' (by omega)
      have := hχ_unit 1
      rw [hg1, hv, pow_one] at this
      exact this
    rw [h2] at h1
    have := congrArg Zsqrtd.im h1
    simp [I_G] at this
  have hχ₂_ne_one : χ₂ ≠ 1 := by
    intro h
    have h1 : χ₂ (g : ZMod p) = 1 := by rw [h, MulChar.one_apply g.isUnit]
    change ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : GaussianInt) = 1 at h1
    rw [hg_quad] at h1
    have := congrArg Zsqrtd.re h1
    simp at this
  -- Relate `∑ t, χ₂(t^3 - t)` to `J(χ, χ₂) + star (J(χ, χ₂))` in `GaussianInt`.
  let J : GaussianInt := jacobiSum χ χ₂
  have hfib : ∀ u : ZMod p,
      (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ^ 2 = u), χ₂ t) = χ u + χs u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      have hfilt : Finset.univ.filter (fun t : ZMod p => t ^ 2 = 0) = {0} := by ext t; simp
      rw [hfilt, Finset.sum_singleton]
      simp [MulChar.map_zero]
    · by_cases hsq : IsSquare u
      · obtain ⟨t₀, ht₀⟩ := hsq
        have ht2 : t₀ ^ 2 = u := by rw [sq, ← ht₀]
        have ht0 : t₀ ≠ 0 := fun h0 => hu (by rw [← ht2, h0, zero_pow (by decide)])
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
        have hne_neg : t₀ ≠ -t₀ := fun heq =>
          (mul_eq_zero.mp (by linear_combination heq : (2 : ZMod p) * t₀ = 0)).elim h2ne ht0
        have hfilt : Finset.univ.filter (fun t : ZMod p => t ^ 2 = u) = {t₀, -t₀} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [← ht2, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hfilt, Finset.sum_pair hne_neg]
        have hneg_t : χ₂ (-t₀) = χ₂ t₀ := by
          have hq : quadraticChar (ZMod p) (-t₀) = quadraticChar (ZMod p) t₀ := by
            rw [show (-t₀ : ZMod p) = (-1) * t₀ by ring, map_mul, hneg1, one_mul]
          change ((quadraticChar (ZMod p) (-t₀) : ℤ) : GaussianInt) =
            ((quadraticChar (ZMod p) t₀ : ℤ) : GaussianInt)
          rw [hq]
        have hχu : χ u = χ₂ t₀ := by rw [← ht2, map_pow, hχ_sq]
        have hχsu : χs u = χ₂ t₀ := by
          change star (χ u) = χ₂ t₀
          rw [hχu]; simp [χ₂]
        rw [hneg_t, hχu, hχsu]
      · have hfilt : Finset.univ.filter (fun t : ZMod p => t ^ 2 = u) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro ht; exact hsq ⟨t, by rw [← ht, sq]⟩
        rw [hfilt, Finset.sum_empty]
        have hsq_neg : χ u ^ 2 = -1 := by
          rw [hχ_sq]
          change ((quadraticChar (ZMod p) u : ℤ) : GaussianInt) = -1
          rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; simp
        rcases hχ_vals u hu with h | h | h | h
        · rw [h] at hsq_neg; have := congrArg Zsqrtd.re hsq_neg; simp at this
        · rw [h] at hsq_neg; have := congrArg Zsqrtd.re hsq_neg; simp at this
        · change 0 = χ u + star (χ u); rw [h]; ext <;> simp [I_G]
        · change 0 = χ u + star (χ u); rw [h]; ext <;> simp [I_G]
  have hsum_G : (∑ t : ZMod p, χ₂ (t ^ 3 - t)) = J + star J := by
    have hsplit : (∑ t : ZMod p, χ₂ (t ^ 3 - t)) =
        ∑ u : ZMod p, ∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ^ 2 = u), χ₂ (t ^ 3 - t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ZMod p => t ^ 2) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    rw [hsplit]
    have hinner : ∀ u : ZMod p,
        (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ^ 2 = u), χ₂ (t ^ 3 - t)) =
          (χ u + χs u) * χ₂ (1 - u) := by
      intro u
      have hterm : ∀ t ∈ Finset.univ.filter (fun t : ZMod p => t ^ 2 = u),
          χ₂ (t ^ 3 - t) = χ₂ t * χ₂ (1 - u) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        have hfac : t ^ 3 - t = (-1) * t * (1 - u) := by rw [← ht.2]; ring
        rw [hfac, map_mul, map_mul]
        have hnegG : χ₂ (-1) = 1 := by
          change ((quadraticChar (ZMod p) (-1) : ℤ) : GaussianInt) = 1
          rw [hneg1]; simp
        rw [hnegG, one_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hfib u]
    rw [Finset.sum_congr rfl (fun u _ => hinner u)]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    change ∑ x : ZMod p, star (χ x) * χ₂ (1 - x) = star (∑ x : ZMod p, χ x * χ₂ (1 - x))
    rw [star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul, mul_comm]
    congr 1
  -- Let `π = -J`. Then `- ∑ t, χ₂(t^3 - t) = 2 * π.re`.
  let π : GaussianInt := -J
  have hsum_re : - ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) = 2 * π.re := by
    have hcast : (((∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) : ℤ) : GaussianInt)) =
        ∑ t : ZMod p, χ₂ (t ^ 3 - t) := by
      push_cast; rfl
    rw [hsum_G] at hcast
    have hre := congrArg Zsqrtd.re hcast
    simp only [Zsqrtd.re_intCast, Zsqrtd.re_add, Zsqrtd.re_star] at hre
    have hπre : π.re = -J.re := Zsqrtd.re_neg J
    omega
  -- Prove `π.norm = p` via `jacobiSum_mul_jacobiSum_inv` in `ℂ`.
  let φ : GaussianInt →+* ℂ := Zsqrtd.lift ⟨Complex.I, by simp⟩
  have hφ_re : ∀ z : GaussianInt, (φ z).re = (z.re : ℝ) := fun z => by
    simp [φ, Zsqrtd.lift_apply_apply]
  have hφ_im : ∀ z : GaussianInt, (φ z).im = (z.im : ℝ) := fun z => by
    simp [φ, Zsqrtd.lift_apply_apply]
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Zsqrtd.ext
    · have := congrArg Complex.re hab; rw [hφ_re, hφ_re] at this; exact_mod_cast this
    · have := congrArg Complex.im hab; rw [hφ_im, hφ_im] at this; exact_mod_cast this
  let χC : MulChar (ZMod p) ℂ := χ.ringHomComp φ
  let χ₂C : MulChar (ZMod p) ℂ := χ₂.ringHomComp φ
  have hχC_inv : χC⁻¹ = χs.ringHomComp φ := by
    ext u
    have h1 : χC (u : ZMod p) * (χs.ringHomComp φ) (u : ZMod p) = 1 := by
      change φ (χ (u : ZMod p)) * φ (star (χ (u : ZMod p))) = 1
      rw [← map_mul, hχ_star_mul (u : ZMod p) u.ne_zero, map_one]
    have hne : χC (u : ZMod p) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    rw [MulChar.inv_apply']
    have h2 : χC (u : ZMod p) * χC (u : ZMod p)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ u.ne_zero, map_one]
    exact mul_left_cancel₀ hne (h2.trans h1.symm)
  have hχ₂C_inv : χ₂C⁻¹ = χ₂C := by
    ext u
    have h1 : χ₂C (u : ZMod p) * χ₂C (u : ZMod p) = 1 := by
      change φ (χ₂ (u : ZMod p)) * φ (χ₂ (u : ZMod p)) = 1
      rw [← map_mul]
      have : χ₂ (u : ZMod p) * χ₂ (u : ZMod p) = 1 := by
        change ((quadraticChar (ZMod p) (u : ZMod p) : ℤ) : GaussianInt) *
          ((quadraticChar (ZMod p) (u : ZMod p) : ℤ) : GaussianInt) = 1
        rw [← Int.cast_mul, ← sq, quadraticChar_sq_one u.ne_zero]; simp
      rw [this, map_one]
    have hne : χ₂C (u : ZMod p) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    rw [MulChar.inv_apply']
    have h2 : χ₂C (u : ZMod p) * χ₂C (u : ZMod p)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ u.ne_zero, map_one]
    exact mul_left_cancel₀ hne (h2.trans h1.symm)
  have hχC_ne : χC ≠ 1 := (MulChar.ringHomComp_ne_one_iff hφ_inj).mpr hχ_ne_one
  have hχ₂C_ne : χ₂C ≠ 1 := (MulChar.ringHomComp_ne_one_iff hφ_inj).mpr hχ₂_ne_one
  have hχCχ₂C_ne : χC * χ₂C ≠ 1 := by
    intro h
    have h1 : (χC * χ₂C) (g : ZMod p) = 1 := by rw [h, MulChar.one_apply g.isUnit]
    have hg1 : g ^ (1 : ZMod p1).val = g := by
      rw [ZMod.val_one'' (by omega), pow_one]
    have hχg : χ (g : ZMod p) = I_G := by
      have hv : (1 : ZMod p1).val = 1 := ZMod.val_one'' (by omega)
      have := hχ_unit 1; rw [hg1, hv, pow_one] at this; exact this
    have hval : (χC * χ₂C) (g : ZMod p) = -Complex.I := by
      change φ (χ (g : ZMod p)) * φ (χ₂ (g : ZMod p)) = -Complex.I
      rw [hχg]
      have h2g : χ₂ (g : ZMod p) = -1 := by
        change ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : GaussianInt) = -1
        rw [hg_quad]; simp
      rw [h2g, map_neg, map_one]
      simp [φ, I_G, Zsqrtd.lift_apply_apply]
    rw [hval] at h1
    have := congrArg Complex.im h1
    simp at this
  have hchar_ne : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp.ne_zero.symm
  have hJmul_C := jacobiSum_mul_jacobiSum_inv hchar_ne hχC_ne hχ₂C_ne hχCχ₂C_ne
  rw [hχC_inv, hχ₂C_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card] at hJmul_C
  have hJs_eq : jacobiSum χs χ₂ = star J := by
    change ∑ x : ZMod p, star (χ x) * χ₂ (1 - x) = star (∑ x : ZMod p, χ x * χ₂ (1 - x))
    rw [star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul, mul_comm]
    congr 1
  rw [hJs_eq, ← map_mul] at hJmul_C
  have hJmul : J * star J = (p : GaussianInt) := by
    apply hφ_inj
    rw [hJmul_C, map_natCast]
  have hπ_norm : π.norm = (p : ℤ) := by
    have h1 : (π.norm : GaussianInt) = (p : GaussianInt) := by
      rw [Zsqrtd.norm_eq_mul_conj]
      change (-J) * star (-J) = (p : GaussianInt)
      rw [star_neg, neg_mul_neg, hJmul]
    have hre := congrArg Zsqrtd.re h1
    simpa using hre
  -- Prove `Prime π` from `π.norm = p`.
  have hπ_prime : Prime π := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 : π.norm = 1 := by
        have := (Zsqrtd.norm_eq_one_iff (x := π)).mpr hu
        have := GaussianInt.norm_nonneg π; omega
      have := hp.one_lt; omega
    · intro a b hab
      have hnm : a.norm.natAbs * b.norm.natAbs = p := by
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg a), abs_of_nonneg (GaussianInt.norm_nonneg b),
          ← Zsqrtd.norm_mul, ← hab, hπ_norm]
      rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hnm.symm⟩ with ha1 | hap
      · left
        rw [← Zsqrtd.norm_eq_one_iff]
        have := GaussianInt.norm_nonneg a; omega
      · right
        have hb1 : b.norm.natAbs = 1 := by nlinarith [hp.pos]
        rw [← Zsqrtd.norm_eq_one_iff]
        have := GaussianInt.norm_nonneg b; omega
  -- Prove `IsPrimary π` via `(2 + 2i) ∣ (π - 1)`.
  have hπ_prim : IsPrimary π := by
    have hJ_exp : J = (∑ x : ZMod p, (χ x - 1) * (χ₂ (1 - x) - 1)) - (p : GaussianInt) := by
      have hterm : ∀ x : ZMod p,
          χ x * χ₂ (1 - x) = (χ x - 1) * (χ₂ (1 - x) - 1) + χ x + χ₂ (1 - x) - 1 :=
        fun x => by ring
      have hs1 : ∑ x : ZMod p, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ_ne_one
      have hs2 : ∑ x : ZMod p, χ₂ (1 - x) = 0 := by
        change ∑ x : ZMod p, χ₂ (Equiv.subLeft (1 : ZMod p) x) = 0
        rw [Equiv.sum_comp]
        exact MulChar.sum_eq_zero_of_ne_one hχ₂_ne_one
      change ∑ x : ZMod p, χ x * χ₂ (1 - x) = _
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2, add_zero,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hdvd_sum : (⟨2, 2⟩ : GaussianInt) ∣ ∑ x : ZMod p, (χ x - 1) * (χ₂ (1 - x) - 1) := by
      refine Finset.dvd_sum fun x _ => ?_
      by_cases hx0 : x = 0
      · subst hx0; simp [χ, χ₂]
      by_cases hx1 : x = 1
      · subst hx1; simp [χ, χ₂]
      have hd1 : (⟨1, 1⟩ : GaussianInt) ∣ (χ x - 1) := by
        rcases hχ_vals x hx0 with h | h | h | h <;> rw [h]
        · exact ⟨0, by ring⟩
        · exact ⟨⟨-1, 1⟩, by ext <;> decide⟩
        · exact ⟨⟨0, 1⟩, by ext <;> decide⟩
        · exact ⟨-1, by ext <;> decide⟩
      have hd2 : (2 : GaussianInt) ∣ (χ₂ (1 - x) - 1) := by
        have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
        by_cases hsq1 : IsSquare (1 - x)
        · have : χ₂ (1 - x) = 1 := by
            change ((quadraticChar (ZMod p) (1 - x) : ℤ) : GaussianInt) = 1
            rw [(quadraticChar_one_iff_isSquare h1x).mpr hsq1]; simp
          rw [this, sub_self]; exact dvd_zero _
        · have : χ₂ (1 - x) = -1 := by
            change ((quadraticChar (ZMod p) (1 - x) : ℤ) : GaussianInt) = -1
            rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq1]; simp
          rw [this]; exact ⟨-1, by ring⟩
      obtain ⟨c₁, hc₁⟩ := hd1
      obtain ⟨c₂, hc₂⟩ := hd2
      refine ⟨c₁ * c₂, ?_⟩
      rw [hc₁, hc₂]
      have h22 : (⟨2, 2⟩ : GaussianInt) = ⟨1, 1⟩ * 2 := by ext <;> decide
      rw [h22]; ring
    have hdvd_p1 : (⟨2, 2⟩ : GaussianInt) ∣ ((p : GaussianInt) - 1) := by
      obtain ⟨q, hq⟩ := h4_dvd
      have h4eq : (4 : GaussianInt) = ⟨2, 2⟩ * ⟨1, -1⟩ := by ext <;> decide
      refine ⟨⟨1, -1⟩ * (q : GaussianInt), ?_⟩
      have hp_eq : (p : GaussianInt) - 1 = 4 * (q : GaussianInt) := by
        have : (p : ℤ) - 1 = 4 * (q : ℤ) := by omega
        exact_mod_cast this
      rw [hp_eq, h4eq]; ring
    have hdvd_π : (⟨2, 2⟩ : GaussianInt) ∣ (π - 1) := by
      have hπ_sub : π - 1 = ((p : GaussianInt) - 1) - ∑ x : ZMod p, (χ x - 1) * (χ₂ (1 - x) - 1) := by
        change -J - 1 = _
        rw [hJ_exp]; ring
      rw [hπ_sub]
      exact dvd_sub hdvd_p1 hdvd_sum
    obtain ⟨z, hz⟩ := hdvd_π
    have hre : π.re = 1 + 2 * (z.re - z.im) := by
      have := congrArg Zsqrtd.re hz
      simp only [Zsqrtd.re_sub, Zsqrtd.re_one, Zsqrtd.re_mul] at this
      omega
    have him : π.im = 2 * (z.re + z.im) := by
      have := congrArg Zsqrtd.im hz
      simp only [Zsqrtd.im_sub, Zsqrtd.im_one, Zsqrtd.im_mul] at this
      omega
    exact ⟨by omega, by omega, by omega⟩
  rw [hsum_re, cmCoeff_prime_one_mod_four hp hπ_prim hπ_norm hπ_prime]

private lemma trace_congruentCurveZMod_eq_congruentCoeff {n : ℕ} (hsq : Squarefree n)
    (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    ((p : ℤ) + 1 - (Nat.card (congruentCurveZMod p n).Point : ℤ)) = congruentCoeff n p := by
  rw [trace_congruentCurveZMod_eq hp2 hpn, congruentCoeff_prime_eq hsq]
  congr 1
  have hp : p.Prime := Fact.out
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by have := hp.eq_two_or_odd; omega) with hp1 | hp3
  · exact sum_cubic_one_mod_four hp1
  · exact sum_cubic_three_mod_four hp3

end PointCount

/-! ### Part 4: Exact local polynomial formula for `E_n` at every prime `p` -/

theorem congruentCurve_localPolynomial_bad {n p : ℕ} (hsq : Squarefree n) [Fact p.Prime]
    (hbad : p = 2 ∨ p ∣ n) :
    ((congruentCurve n).baseChange ℚ_[p]).localPolynomial ℤ_[p] = 1 := by
  rcases hbad with rfl | hpn
  · exact localPolynomial_eq_one_of_additive (congruentCurve_additive_at_two hsq)
  · by_cases hp2 : p = 2
    · subst hp2
      exact localPolynomial_eq_one_of_additive (congruentCurve_additive_at_two hsq)
    · exact localPolynomial_eq_one_of_additive (congruentCurve_additive_at_odd_dvd hsq hp2 hpn)

theorem congruentCurve_localPolynomial_good {n p : ℕ} (hsq : Squarefree n) [Fact p.Prime]
    (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    ((congruentCurve n).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      1 - Polynomial.C (congruentCoeff n p) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  obtain ⟨hgood, hcard⟩ := congruentCurve_good_at_odd_not_dvd (p := p) (n := n) hp2 hpn
  have hres : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)
  unfold WeierstrassCurve.localPolynomial
  simp only [hgood, ↓reduceIte, hres, hcard]
  rw [trace_congruentCurveZMod_eq_congruentCoeff hsq hp2 hpn]

/-! ### Part 5: Euler product for `congruentCoeff n` on `3 / 2 < s.re` -/

/-- The local Euler factor of an elliptic curve over `ℚ`, matching `Conjectures.Bsd.LfunctionRational`. -/
noncomputable def congruentLocalFactor (E : WeierstrassCurve.Affine ℚ) (s : ℂ) (p : Nat.Primes) :
    ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

private lemma congruentCoeff_root_form {n : ℕ} (hsq : Squarefree n) (p : Nat.Primes) :
    ∃ α β : ℂ, ‖α‖ ≤ Real.sqrt (p : ℕ) ∧ ‖β‖ ≤ Real.sqrt (p : ℕ) ∧
      (∀ z : ℂ,
        (letI : Fact (p : ℕ).Prime := ⟨p.property⟩
         (((congruentCurve n).baseChange (Padic (p : ℕ))).localPolynomial
            (PadicInt (p : ℕ))).eval₂ (Int.castRingHom ℂ) z) =
          (1 - α * z) * (1 - β * z)) ∧
      (∀ k : ℕ, (congruentCoeff n ((p : ℕ) ^ k) : ℂ) =
        ∑ d ∈ Finset.antidiagonal k, α ^ d.1 * β ^ d.2) := by
  let _ : Fact (p : ℕ).Prime := ⟨p.property⟩
  by_cases hbad : (p : ℕ) = 2 ∨ (p : ℕ) ∣ n
  · refine ⟨0, 0, by simp, by simp, ?_, ?_⟩
    · intro z
      rw [congruentCurve_localPolynomial_bad hsq hbad]
      simp
    · intro k
      cases k with
      | zero =>
        simp [congruentCoeff_one]
      | succ k =>
        have hcz : congruentCoeff n ((p : ℕ) ^ (k + 1)) = 0 := by
          rcases hbad with hp2 | hpn
          · rw [hp2]; exact congruentCoeff_two_pow_succ n k
          · by_cases h2 : (p : ℕ) = 2
            · rw [h2]; exact congruentCoeff_two_pow_succ n k
            · exact congruentCoeff_prime_dvd hsq p.property h2 hpn k
        rw [hcz, Int.cast_zero]
        symm
        refine Finset.sum_eq_zero fun d hd => ?_
        have hsum := Finset.mem_antidiagonal.mp hd
        rcases eq_or_ne d.1 0 with h1 | h1
        · have h2 : d.2 ≠ 0 := by omega
          rw [zero_pow h2, mul_zero]
        · rw [zero_pow h1, zero_mul]
  · push Not at hbad
    obtain ⟨hp2, hpn⟩ := hbad
    let a : ℤ := congruentCoeff n p
    have ha_sq : (a : ℝ) ^ 2 ≤ 4 * ((p : ℕ) : ℝ) := by
      exact_mod_cast congruentCoeff_prime_sq_le (n := n) p.property
    let Δr : ℝ := 4 * ((p : ℕ) : ℝ) - (a : ℝ) ^ 2
    have hΔr : 0 ≤ Δr := by dsimp only [Δr]; linarith
    let α : ℂ := ((a : ℝ) + Complex.I * Real.sqrt Δr) / 2
    let β : ℂ := ((a : ℝ) - Complex.I * Real.sqrt Δr) / 2
    have hsum_ab : α + β = (a : ℂ) := by
      dsimp only [α, β]; push_cast; ring
    have hmul_ab : α * β = ((p : ℕ) : ℂ) := by
      dsimp only [α, β]
      have hsq : (Real.sqrt Δr : ℂ) ^ 2 = (Δr : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hΔr]
      calc ((a : ℂ) + Complex.I * (Real.sqrt Δr : ℂ)) / 2 *
            (((a : ℂ) - Complex.I * (Real.sqrt Δr : ℂ)) / 2)
          = ((a : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt Δr : ℂ) ^ 2) / 4 := by ring
        _ = ((a : ℂ) ^ 2 + (Δr : ℂ)) / 4 := by rw [Complex.I_sq, hsq]; ring
        _ = ((p : ℕ) : ℂ) := by dsimp only [Δr]; push_cast; ring
    have hnorm_α : ‖α‖ = Real.sqrt (p : ℕ) := by
      rw [Complex.norm_def]
      congr 1
      rw [Complex.normSq_apply]
      have hre : α.re = (a : ℝ) / 2 := by simp [α]
      have him : α.im = Real.sqrt Δr / 2 := by simp [α]
      rw [hre, him]
      have hsq : Real.sqrt Δr * Real.sqrt Δr = Δr := Real.mul_self_sqrt hΔr
      dsimp only [Δr] at hsq ⊢
      nlinarith
    have hnorm_β : ‖β‖ = Real.sqrt (p : ℕ) := by
      rw [Complex.norm_def]
      congr 1
      rw [Complex.normSq_apply]
      have hre : β.re = (a : ℝ) / 2 := by simp [β]
      have him : β.im = -(Real.sqrt Δr) / 2 := by simp [β]
      rw [hre, him]
      have hsq : Real.sqrt Δr * Real.sqrt Δr = Δr := Real.mul_self_sqrt hΔr
      dsimp only [Δr] at hsq ⊢
      nlinarith
    refine ⟨α, β, hnorm_α.le, hnorm_β.le, ?_, ?_⟩
    · intro z
      rw [congruentCurve_localPolynomial_good hsq hp2 hpn]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow]
      simp only [eq_intCast]
      calc 1 - (a : ℂ) * z + ((p : ℕ) : ℂ) * z ^ 2
          = 1 - (α + β) * z + (α * β) * z ^ 2 := by rw [hsum_ab, hmul_ab]
        _ = (1 - α * z) * (1 - β * z) := by ring
    · intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simp [congruentCoeff_one]
        | 1 =>
          rw [pow_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => α ^ i * β ^ j) 1]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, pow_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self]
          change (a : ℂ) = β + α
          rw [add_comm, hsum_ab]
        | k + 2 =>
          rw [congruentCoeff_prime_pow_rec p.property hp2 hpn k]
          push_cast
          rw [ih (k + 1) (by omega), ih k (by omega)]
          change (a : ℂ) * _ - ((p : ℕ) : ℂ) * _ = _
          rw [← hsum_ab, ← hmul_ab]
          have hanti : ∀ m : ℕ, (∑ d ∈ Finset.antidiagonal m, α ^ d.1 * β ^ d.2) =
              ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
            intro m
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => α ^ i * β ^ j) m]
          rw [hanti (k + 2), hanti (k + 1), hanti k, add_mul, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          have h1 : (∑ j ∈ Finset.range (k + 2), α * (α ^ j * β ^ (k + 1 - j))) =
              ∑ j ∈ Finset.range (k + 2), α ^ (j + 1) * β ^ (k + 2 - (j + 1)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.succ_sub_succ, pow_succ']; ring
          have h2 : (∑ j ∈ Finset.range (k + 2), β * (α ^ j * β ^ (k + 1 - j))) =
              β ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), α * β * (α ^ j * β ^ (k - j)) := by
            rw [Finset.sum_range_succ' (fun j => β * (α ^ j * β ^ (k + 1 - j))) (k + 1), add_comm]
            simp only [pow_zero, one_mul, Nat.sub_zero]
            congr 1
            · rw [← pow_succ']
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [show k + 1 - (j + 1) = k - j by omega, pow_succ']; ring
          rw [h1, h2, Finset.sum_range_succ' (fun j => α ^ j * β ^ (k + 2 - j)) (k + 2)]
          simp only [pow_zero, one_mul, Nat.sub_zero]
          ring

private lemma congruentCoeff_norm_le {n : ℕ} (hsq : Squarefree n) (k : ℕ) :
    ‖(congruentCoeff n k : ℂ)‖ ≤ (ArithmeticFunction.sigma 0 k : ℝ) * Real.sqrt k := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => simp [congruentCoeff_zero]
  | prime_pow p m hp =>
    obtain ⟨α, β, hα, hβ, _, hc⟩ := congruentCoeff_root_form hsq ⟨p, hp⟩
    specialize hc m
    change (congruentCoeff n (p ^ m) : ℂ) = _ at hc
    rw [hc, ArithmeticFunction.sigma_zero_apply, Nat.divisors_prime_pow hp, Finset.card_map,
      Finset.card_range]
    let r : ℝ := Real.sqrt p
    have hr : Real.sqrt ((p ^ m : ℕ) : ℝ) = r ^ m := by
      rw [Nat.cast_pow]
      have he : (r ^ m) ^ 2 = (p : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact congrArg (· ^ m) (Real.sq_sqrt (Nat.cast_nonneg p))
      rw [← he, Real.sqrt_sq (by positivity)]
    rw [hr]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ Finset.antidiagonal m, ‖α ^ d.1 * β ^ d.2‖
        ≤ ∑ _d ∈ Finset.antidiagonal m, r ^ m := by
          refine Finset.sum_le_sum fun d hd => ?_
          have e := Finset.mem_antidiagonal.mp hd
          rw [norm_mul, norm_pow, norm_pow, ← e, pow_add]
          gcongr
      _ = ((m + 1 : ℕ) : ℝ) * r ^ m := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  | coprime a b _ _ hcop ha hb =>
    rw [congruentCoeff_mul hcop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Nat.cast_mul, Nat.cast_mul, Int.cast_mul, norm_mul, Real.sqrt_mul (by positivity)]
    rw [mul_mul_mul_comm (ArithmeticFunction.sigma 0 a : ℝ)]
    exact mul_le_mul ha hb (norm_nonneg _) (by positivity)

private lemma congruentCoeff_LSeriesSummable {n : ℕ} (hsq : Squarefree n) {s : ℂ}
    (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun k => (congruentCoeff n k : ℂ)) s := by
  let z : ℂ := ((s.re - 1 / 2 : ℝ) : ℂ)
  have hz : 1 < z.re := by simp only [z, Complex.ofReal_re]; linarith
  have hzeta : LSeriesSummable (fun i => (↑(ArithmeticFunction.zeta) : ArithmeticFunction ℂ) i) z :=
    LSeriesSummable_zeta_iff.mpr hz
  have hsum : LSeriesSummable (fun i => (↑(ArithmeticFunction.sigma 0) : ArithmeticFunction ℂ) i) z := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta,
      ArithmeticFunction.natCoe_mul]
    exact ArithmeticFunction.LSeriesSummable_mul hzeta hzeta
  refine Summable.of_norm_bounded (g := fun k => ‖LSeries.term (fun i =>
    (↑(ArithmeticFunction.sigma 0) : ArithmeticFunction ℂ) i) z k‖) hsum.norm ?_
  intro k
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hk
  · exact le_rfl
  · have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    change ‖(congruentCoeff n k : ℂ)‖ / (k : ℝ) ^ s.re ≤
      ‖((ArithmeticFunction.sigma 0 k : ℕ) : ℂ)‖ / (k : ℝ) ^ z.re
    rw [Complex.norm_natCast, show z.re = s.re - 1 / 2 by simp [z],
      Real.rpow_sub hkpos, ← Real.sqrt_eq_rpow, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (congruentCoeff_norm_le hsq k) (by positivity)

private lemma congruentCoeff_hasProd_LSeries {n : ℕ} (hsq : Squarefree n) {s : ℂ}
    (hs : 3 / 2 < s.re) :
    HasProd (congruentLocalFactor (congruentCurve n) s)
      (LSeries (fun k => (congruentCoeff n k : ℂ)) s) := by
  let f : ℕ → ℂ := LSeries.term (fun k => (congruentCoeff n k : ℂ)) s
  have hf_eq : ∀ k : ℕ, f k = (congruentCoeff n k : ℂ) * (k : ℂ) ^ (-s) := by
    intro k
    by_cases hk : k = 0
    · simp [f, hk, congruentCoeff_zero]
    · rw [show f k = LSeries.term (fun k => (congruentCoeff n k : ℂ)) s k from rfl,
        LSeries.term_of_ne_zero hk, Complex.cpow_neg, div_eq_mul_inv]
  have hlocal : ∀ p : Nat.Primes,
      congruentLocalFactor (congruentCurve n) s p = ∑' k : ℕ, f ((p : ℕ) ^ k) := by
    intro p
    obtain ⟨α, β, hα, hβ, he, hc⟩ := congruentCoeff_root_form hsq p
    let z : ℂ := ((p : ℕ) : ℂ) ^ (-s)
    have hsmall : ∀ γ : ℂ, ‖γ‖ ≤ Real.sqrt (p : ℕ) → ‖γ * z‖ < 1 := by
      intro γ hγ
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
      have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
      rw [norm_mul, show ‖z‖ = ((p : ℕ) : ℝ) ^ (-s.re) by
        dsimp only [z]; rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hγ (by positivity)) ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0]
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hα' := hsmall α hα
    have hβ' := hsmall β hβ
    have hlhs : congruentLocalFactor (congruentCurve n) s p = ((1 - α * z) * (1 - β * z))⁻¹ := by
      dsimp only [congruentLocalFactor]
      exact congrArg Inv.inv (he z)
    rw [hlhs, mul_inv, ← tsum_geometric_of_norm_lt_one hα', ← tsum_geometric_of_norm_lt_one hβ',
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (summable_geometric_of_norm_lt_one hα').norm (summable_geometric_of_norm_lt_one hβ').norm]
    refine tsum_congr fun k => ?_
    rw [hf_eq, hc, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have e := Finset.mem_antidiagonal.mp hd
    rw [← e, pow_add, mul_pow, mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  rw [show congruentLocalFactor (congruentCurve n) s =
      fun p : Nat.Primes => ∑' k : ℕ, f ((p : ℕ) ^ k) from funext hlocal]
  have hone : f 1 = 1 := by rw [hf_eq, congruentCoeff_one]; simp
  have hmul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    have hpow : ((a : ℂ) * (b : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) := by
      simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) (-s)
    rw [hf_eq, hf_eq, hf_eq, congruentCoeff_mul hab, Int.cast_mul, Nat.cast_mul, hpow,
      mul_mul_mul_comm]
  exact EulerProduct.eulerProduct_hasProd (f := f) hone hmul
    (congruentCoeff_LSeriesSummable hsq hs).norm (LSeries.term_zero _ _)

/-! ### Part 6: Identifying `L(F, s)` with the Euler product on `3 / 2 < s.re` -/

private lemma strictWidthInfty_gamma0 (M : ℕ) :
    Subgroup.strictWidthInfty (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) = 1 := by
  refine Subgroup.strictWidthInfty_eq_one_of_T_mem ?_
  rw [Gamma0_mem]
  simp [ModularGroup.T]

private lemma L_eq_LSeries_of_qExpansion {M : ℕ} [NeZero M] {n : ℕ} (hsq : Squarefree n)
    (F : CuspForm (Gamma0 M) 2)
    (hq : ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff k = (congruentCoeff n k : ℂ)) :
    ∀ s : ℂ, 3 / 2 < s.re →
      LSeries (fun k => (congruentCoeff n k : ℂ)) s =
        ModularForm.L (by norm_num : (0 : ℤ) < 2) F s := by
  let U : Set ℂ := {s : ℂ | (3 / 2 : ℝ) < s.re}
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
  have habsc : LSeries.abscissaOfAbsConv (fun k => (congruentCoeff n k : ℂ)) ≤ (3 / 2 : ℝ) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    exact congruentCoeff_LSeriesSummable hsq (by simpa using hx)
  have hA1 : AnalyticOnNhd ℂ (LSeries (fun k => (congruentCoeff n k : ℂ))) U := by
    refine (LSeries_analyticOnNhd _).mono fun s hs => ?_
    exact lt_of_le_of_lt habsc (by exact_mod_cast hs)
  have hA2 : AnalyticOnNhd ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 2) F) U :=
    fun s _ => (CuspForm.differentiable_L (by norm_num : (0 : ℤ) < 2) F).analyticAt s
  have h3_mem : (3 : ℂ) ∈ U := by change (3 / 2 : ℝ) < (3 : ℂ).re; norm_num
  have hagree : ∀ s : ℂ, 2 < s.re →
      LSeries (fun k => (congruentCoeff n k : ℂ)) s =
        ModularForm.L (by norm_num : (0 : ℤ) < 2) F s := by
    intro s hs
    have hL := CuspForm.hasSum_L (hk := (by norm_num : (0 : ℤ) < 2)) F (s := s) (by
      norm_num; linarith)
    rw [strictWidthInfty_gamma0 M] at hL
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hL
    have hfun : (fun k : ℕ => (UpperHalfPlane.qExpansion 1 F).coeff k / (k : ℂ) ^ s) =
        LSeries.term (fun k => (congruentCoeff n k : ℂ)) s := by
      ext k
      rw [hq k]
      by_cases hk : k = 0
      · subst hk; simp [congruentCoeff_zero]
      · rw [LSeries.term_of_ne_zero hk]
    rw [hfun] at hL
    exact hL.tsum_eq
  have hev : LSeries (fun k => (congruentCoeff n k : ℂ)) =ᶠ[𝓝 (3 : ℂ)]
      ModularForm.L (by norm_num : (0 : ℤ) < 2) F := by
    have h2 : ∀ᶠ s : ℂ in 𝓝 (3 : ℂ), (2 : ℝ) < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    exact h2.mono fun s hs => hagree s hs
  have heqOn := hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hU_preconn h3_mem hev
  exact fun s hs => heqOn hs

/-- The L-function of `E_m` (for odd squarefree `m`) is the entire modular L-function
`ModularForm.L two_pos (fCongruentOdd m)`. -/
theorem hasProd_congruentCurve_fCongruentOdd {m : ℕ} [NeZero m]
    (hsq : Squarefree m) (hodd : Odd m) :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentOdd m)) ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (congruentLocalFactor (congruentCurve m) s)
        (ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentOdd m) s) := by
  refine ⟨CuspForm.differentiable_L _ _, fun s hs => ?_⟩
  rw [← L_eq_LSeries_of_qExpansion hsq (fCongruentOdd m)
    (qExpansion_fCongruentOdd_coeff hsq hodd) s hs]
  exact congruentCoeff_hasProd_LSeries hsq hs

/-- The L-function of `E_{2m}` (for odd squarefree `m`, i.e. even squarefree `n = 2m`) is the
entire modular L-function `ModularForm.L two_pos (fCongruentEven m)`. -/
theorem hasProd_congruentCurve_fCongruentEven {m : ℕ} [NeZero m]
    (hsq : Squarefree m) (hodd : Odd m) :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentEven m)) ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (congruentLocalFactor (congruentCurve (2 * m)) s)
        (ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentEven m) s) := by
  have hsq2m : Squarefree (2 * m) := by
    have hcop : Nat.Coprime 2 m :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2m
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2m))
    exact (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.prime.squarefree, hsq⟩
  refine ⟨CuspForm.differentiable_L _ _, fun s hs => ?_⟩
  rw [← L_eq_LSeries_of_qExpansion hsq2m (fCongruentEven m)
    (qExpansion_fCongruentEven_coeff hsq hodd) s hs]
  exact congruentCoeff_hasProd_LSeries hsq2m hs

end Conjectures.MathEncyclopedia.TunnellConverseOdd
