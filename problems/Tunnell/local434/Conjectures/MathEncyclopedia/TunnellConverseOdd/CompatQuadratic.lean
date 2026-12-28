/-
Compatibility backport for Lean 4.34.1, assembled from Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Copyright (c) 2025 Kenny Lau. All rights reserved.
Copyright (c) 2025 Antoine Chambert-Loir. All rights reserved.
Authors: Xavier Roblot, Yunzhou Xie, Kenny Lau, Jiayang Hong, Antoine Chambert-Loir.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
The imported modules and sections have been consolidated and adapted.
-/
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

namespace Int
variable {D : ℤ}
/-- If a fundamental discriminant is `m ^ 2` times an integer congruent to `0` or `1` modulo `4`,
then `m = 1`. -/
theorem IsFundamentalDiscr.eq_one_of_eq_sq_mul (h : IsFundamentalDiscr D) {m : ℕ} {e : ℤ}
    (he : D = m ^ 2 * e) (he' : e % 4 = 0 ∨ e % 4 = 1) : m = 1 := by
  obtain ⟨k, hk⟩ := m.minFac_dvd
  by_contra! hm
  refine (isFundamentalDiscr_iff_forall_prime.mp h).2 _ (Nat.minFac_prime hm) ⟨k ^ 2 * e, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_pow, ← Nat.cast_mul, ← hk, he]
  · rw [Int.mul_emod, Int.sq_emod_four]
    grind

end Int

namespace QuadraticAlgebra
variable {R : Type*} {a b : R}
section
variable [Zero R]
@[simp]
theorem mk_zero_eq_C (r : R) : (⟨r, 0⟩ : QuadraticAlgebra R a b) = .C r := rfl

end
section
variable [CommRing R]
/-- Conjugation as an `R`-algebra automorphism of `QuadraticAlgebra R a b`. -/
def starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b where
  __ := starRingAut
  commutes' _ := by ext <;> simp

@[simp]
theorem starAlgEquiv_apply (z : QuadraticAlgebra R a b) : starAlgEquiv z = star z := rfl

@[simp]
theorem starAlgEquiv_symm_apply (z : QuadraticAlgebra R a b) : starAlgEquiv.symm z = star z := rfl
@[simp]
theorem norm_smul {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (s : S) (z : QuadraticAlgebra R a b) :
    norm (s • z) = s ^ 2 • norm z := by
  simp [norm_def, mul_smul_comm, smul_sub, pow_two, mul_smul, smul_mul_assoc]

end
section mapRingHom

variable {R S T : Type*}

section CommSemiring

variable [CommSemiring R] [CommSemiring S] (f : R →+* S) (a b : R)

/-- The ring homomorphism between quadratic algebras induced by a ring homomorphism `f : R →+* S`,
sending `ω` to `ω`. -/
@[simps!]
def mapRingHom : QuadraticAlgebra R a b →+* QuadraticAlgebra S (f a) (f b) where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp]
theorem mapRingHom_omega : mapRingHom f a b ω = ω := by
  ext <;> simp

theorem mapRingHom_injective (hf : Function.Injective f) :
    Function.Injective (mapRingHom f a b) := fun _ _ h ↦ by
  ext
  · exact hf (congr_arg re h)
  · exact hf (congr_arg im h)

theorem mapRingHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapRingHom f a b) := fun z ↦ by
  obtain ⟨x, hx⟩ := hf z.re
  obtain ⟨y, hy⟩ := hf z.im
  exact ⟨⟨x, y⟩, by ext <;> simp [hx, hy]⟩

@[simp]
theorem mapRingHom_id : mapRingHom (.id R) a b = .id (QuadraticAlgebra R a b) := rfl

theorem mapRingHom_comp [CommSemiring T] (g : S →+* T) :
    (mapRingHom g (f a) (f b)).comp (mapRingHom f a b) = mapRingHom (g.comp f) a b := rfl

end CommSemiring

section CommRing

variable [CommRing R] [CommRing S] (f : R →+* S) (a b : R) (x : QuadraticAlgebra R a b)

@[simp]
theorem norm_mapRingHom : norm (mapRingHom f a b x) = f (norm x) := by
  simp [norm_def]

@[simp]
theorem trace_mapRingHom : trace (mapRingHom f a b x) = f (trace x) := by
  simp [trace_def, map_ofNat]

@[simp]
theorem mapRingHom_star : mapRingHom f a b (star x) = star (mapRingHom f a b x) := by
  ext <;> simp

end CommRing

end mapRingHom

section baseChange

variable {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (a b : R)

/-- The `R`-algebra homomorphism between quadratic algebras induced by the base change `R → S`,
sending `ω` to `ω`. -/
def baseChange :
    QuadraticAlgebra R a b →ₐ[R] QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b) :=
  { mapRingHom (algebraMap R S) a b with
    commutes' _ := by ext <;> simp [Algebra.algebraMap_eq_smul_one] }

@[simp]
theorem coe_baseChange :
    baseChange S a b = mapRingHom (algebraMap R S) a b := rfl

/-- The `QuadraticAlgebra R a b`-algebra structure on the base change of `QuadraticAlgebra R a b`
along `R → S`. This is not an instance, since for `R = S` it clashes with `Algebra.id`. -/
@[instance_reducible]
def algebra : Algebra (QuadraticAlgebra R a b)
    (QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b)) :=
  (mapRingHom (algebraMap R S) a b).toAlgebra

theorem baseChange_injective [FaithfulSMul R S] :
    Function.Injective (baseChange S a b) :=
  mapRingHom_injective _ a b (FaithfulSMul.algebraMap_injective R S)

end baseChange
/-- The discriminant `discr a b` of integers is congruent to `0` or `1` modulo `4`. -/
theorem discr_emod_four_eq_zero_or_one (a b : ℤ) : discr a b % 4 = 0 ∨ discr a b % 4 = 1 := by
  grind [discr_def, Int.sq_emod_four]
/-- Four times the norm of `z` is `trace z ^ 2 - discr a b * z.im ^ 2`. -/
theorem four_mul_norm_eq [CommRing R] {a b : R} (z : QuadraticAlgebra R a b) :
    4 * norm z = trace z ^ 2 - discr a b * z.im ^ 2 := by
  rw [trace_def, norm_def, discr_def]; ring

/-- Four times the norm of `t • 1 + ω` is `(2 * t + b) ^ 2 - discr a b`. -/
theorem four_mul_norm_smul_one_add_omega [CommRing R] {a b : R} (t : R) :
    4 * norm (t • 1 + ω : QuadraticAlgebra R a b) = (2 * t + b) ^ 2 - discr a b := by
  simp [four_mul_norm_eq, trace_def]

/-- The discriminant commutes with a base change `R → S`. -/
@[simp]
theorem discr_algebraMap {S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] (a b : R) :
    discr (algebraMap R S a) (algebraMap R S b) = algebraMap R S (discr a b) := by
  simp [discr_def, map_ofNat]

/-- The discriminant commutes with the coercion from `ℤ`. -/
theorem discr_intCast [CommRing R] (a b : ℤ) : discr (a : R) (b : R) = discr a b := by
  simp [discr_def]

end QuadraticAlgebra
namespace QuadraticAlgebra

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {a b : K}
  {z : QuadraticAlgebra K a b}

@[simp]
theorem isIntegral_star_iff :
    IsIntegral R (star z) ↔ IsIntegral R z :=
  isIntegral_algEquiv (starAlgEquiv.restrictScalars R) (x := z)

open Polynomial in
/-- An element whose trace and norm lie in `R` is integral over `R`. -/
theorem isIntegral_of_trace_mem_range_of_norm_mem_range (ht : trace z ∈ Set.range (algebraMap R K))
    (hn : norm z ∈ Set.range (algebraMap R K)) :
    IsIntegral R z := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨n, hn⟩ := hn
  refine ⟨X ^ 2 - C t * X + C n, by monicity!, ?_⟩
  simp [IsScalarTower.algebraMap_apply R K (QuadraticAlgebra K a b), ht, hn,
    ← Algebra.smul_def, sq_sub_trace_smul_add_norm_eq_zero]

/-- When `a` and `b` lie in `R`, the generator `ω` is integral over `R`. -/
theorem isIntegral_omega (ha : a ∈ Set.range (algebraMap R K))
    (hb : b ∈ Set.range (algebraMap R K)) :
    IsIntegral R (ω : QuadraticAlgebra K a b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact isIntegral_of_trace_mem_range_of_norm_mem_range ⟨b, by simp⟩ ⟨-a, by simp [norm_def]⟩

variable [IsIntegrallyClosedIn R K]

/-- The trace of an element integral over `R` lies in `R`. -/
theorem trace_mem_range_of_isIntegral (hz : IsIntegral R z) :
    trace z ∈ Set.range (algebraMap R K) :=
  IsIntegrallyClosedIn.isIntegral_iff.mp <|
    (algebraMap_trace_eq_add_star z ▸ hz.add (isIntegral_star_iff.mpr hz)).tower_bot
      algebraMap_injective

/-- The norm of an element integral over `R` lies in `R`. -/
theorem norm_mem_range_of_isIntegral (hz : IsIntegral R z) :
    norm z ∈ Set.range (algebraMap R K) :=
  IsIntegrallyClosedIn.isIntegral_iff.mp <|
    (algebraMap_norm_eq_mul_star z ▸ hz.mul (isIntegral_star_iff.mpr hz)).tower_bot
      algebraMap_injective

/-- If `a` and `b` lie in `R`, `z` is integral over `R` and `z.im` lies in `R`, then `z.re` also
lies in `R`. -/
theorem re_mem_range_of_im_mem_range (ha : a ∈ Set.range (algebraMap R K))
    (hb : b ∈ Set.range (algebraMap R K)) (h : IsIntegral R z)
    (him : z.im ∈ Set.range (algebraMap R K)) : z.re ∈ Set.range (algebraMap R K) := by
  obtain ⟨m, hm⟩ := him
  have : IsIntegral R (z - m • ω) := h.sub ((isIntegral_omega ha hb).smul _)
  rwa [← re_smul_add_im_smul z, ← hm, algebraMap_smul, add_sub_cancel_right,
    ← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.coe_toAlgHom' R K,
    isIntegral_algHom_iff _ algebraMap_injective, IsIntegrallyClosedIn.isIntegral_iff] at this

/-- An element of `QuadraticAlgebra K a b` is integral over `R` iff its trace and its norm lie
in `R`. -/
theorem isIntegral_iff :
    IsIntegral R z ↔
      trace z ∈ Set.range (algebraMap R K) ∧ norm z ∈ Set.range (algebraMap R K) :=
  ⟨fun h ↦ ⟨trace_mem_range_of_isIntegral h, norm_mem_range_of_isIntegral h⟩,
    fun h ↦ isIntegral_of_trace_mem_range_of_norm_mem_range h.1 h.2⟩

end QuadraticAlgebra
namespace QuadraticAlgebra

open Algebra

namespace Int

variable {a b : ℤ}

noncomputable instance : Algebra (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) :=
  QuadraticAlgebra.algebra ℚ a b

instance : IsScalarTower ℤ (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) :=
  .of_algHom (baseChange ℚ a b)

@[simp]
theorem re_algebraMap (x : QuadraticAlgebra ℤ a b) :
    (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x).re = x.re := rfl

@[simp]
theorem im_algebraMap (x : QuadraticAlgebra ℤ a b) :
    (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x).im = x.im := rfl

@[simp]
theorem algebraMap_omega : algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) ω = ω :=
  mapRingHom_omega _ a b

@[simp]
theorem norm_algebraMap_eq (x : QuadraticAlgebra ℤ a b) :
    norm (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x) = norm x :=
  norm_mapRingHom (algebraMap ℤ ℚ) a b x

@[simp]
theorem trace_algebraMap_eq (x : QuadraticAlgebra ℤ a b) :
    trace (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x) = trace x :=
  trace_mapRingHom (algebraMap ℤ ℚ) a b x

instance : FaithfulSMul (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr <| baseChange_injective ℚ _ _

open scoped nonZeroDivisors

theorem exists_nat_smul_mem (z : QuadraticAlgebra ℚ a b) :
    ∃ n : ℕ, 0 < n ∧
      n • z ∈ Set.range (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b)) := by
  obtain ⟨n, hn, x, y, hx, hy⟩ : ∃ n : ℕ, 0 < n ∧ ∃ x y : ℤ, n * z.re = x ∧ n * z.im = y :=
    ⟨z.re.den * z.im.den, by positivity, z.im.den * z.re.num, z.re.den * z.im.num,
      by push_cast; grind [← Rat.mul_den_eq_num]⟩
  refine ⟨n, hn, x • 1 + y • ω, ?_⟩
  ext <;> simp [hx, hy]

-- TODO: generalize this instance: if `S` is the localization of `R` at `M`, then
-- `QuadraticAlgebra S a b` is the localization of `QuadraticAlgebra R a b` at the image of `M`.
/-- `QuadraticAlgebra ℚ a b` is the localization of the order `QuadraticAlgebra ℤ a b` at the
nonzero integers. -/
noncomputable instance :
    IsLocalization (algebraMapSubmonoid (QuadraticAlgebra ℤ a b) ℤ⁰)
      (QuadraticAlgebra ℚ a b) := by
  refine ⟨fun ⟨y, ⟨x, hx, hy⟩⟩ ↦ ?_, fun x ↦ ?_, fun h ↦ ⟨1, by simpa using h⟩⟩
  · dsimp only
    rw [← hy, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ ℚ]
    exact IsUnit.map _ <| by simpa [isUnit_iff_ne_zero] using hx
  · obtain ⟨n, hn, ⟨w, hw⟩⟩ := exists_nat_smul_mem x
    exact ⟨⟨w, n, ⟨n, by simpa using hn.ne', rfl⟩⟩, by simp [hw, mul_comm]⟩

instance : IsFractionRing (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) := by
  refine IsLocalization.of_le (algebraMapSubmonoid (QuadraticAlgebra ℤ a b) ℤ⁰) _ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact norm_mem_nonZeroDivisors_iff.mp <| by simpa using hx
  · intro x hx
    rwa [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, norm_algebraMap_eq, Int.cast_ne_zero,
      ← mem_nonZeroDivisors_iff_ne_zero, norm_mem_nonZeroDivisors_iff]

theorem isDomain_iff :
    IsDomain (QuadraticAlgebra ℤ a b) ↔ ¬ IsSquare (discr a b) := by
  have h : IsDomain (QuadraticAlgebra ℤ a b) ↔ IsField (QuadraticAlgebra ℚ a b) := by
    refine ⟨fun _ ↦ (IsFractionRing.toField (QuadraticAlgebra ℤ a b)).toIsField _, fun h ↦ ?_⟩
    let := h.toField
    exact IsDomain.of_faithfulSMul _ (QuadraticAlgebra ℚ a b)
  simp [h, isField_iff_not_isSquare_discr, discr_intCast]

instance [Fact (¬ IsSquare (discr a b))] : IsDomain (QuadraticAlgebra ℤ a b) :=
  isDomain_iff.mpr Fact.out

/-! ### Maximality of the order -/

/-- The image of `QuadraticAlgebra ℤ a b` in `QuadraticAlgebra ℚ a b`. -/
local notation "𝒪" => Set.range (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b))

/-- If `d ∣ 2 * t + b` and `4 * d ^ 2 ∣ (2 * t + b) ^ 2 - discr a b`, then `(t + ω) / d` is integral
over `ℤ`. -/
theorem isIntegral_inv_smul_of_dvd {d t : ℤ} (ht₁ : d ∣ 2 * t + b)
    (ht₂ : 4 * d ^ 2 ∣ (2 * t + b) ^ 2 - discr a b) :
    IsIntegral ℤ ((d : ℚ)⁻¹ • (t • 1 + ω : QuadraticAlgebra ℚ a b)) := by
  by_cases hd : (d : ℚ) = 0
  · simpa [hd] using isIntegral_zero
  obtain ⟨u, hu⟩ := ht₁
  obtain ⟨v, hv⟩ := ht₂
  refine isIntegral_iff.mpr ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
  · rw [map_smul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hd, eq_comm, map_add, trace_omega,
      zsmul_eq_mul, mul_one, trace_intCast, algebraMap_int_eq, eq_intCast]
    exact mod_cast hu
  · rw [norm_smul, smul_eq_mul, inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hd),
      ← mul_right_inj' four_ne_zero, ← Int.cast_smul_eq_zsmul ℚ, four_mul_norm_smul_one_add_omega,
      discr_intCast, eq_comm, ← mul_assoc, algebraMap_int_eq, eq_intCast]
    exact mod_cast hv

/-- An integral element `z` of `QuadraticAlgebra ℚ a b` lies in `QuadraticAlgebra ℤ a b` iff its
imaginary part is an integer. -/
theorem mem_range_iff_im_mem_range {z : QuadraticAlgebra ℚ a b} (hz : IsIntegral ℤ z) :
    z ∈ 𝒪 ↔ z.im ∈ Set.range (algebraMap ℤ ℚ) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.im, by simp [← hx]⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := re_mem_range_of_im_mem_range ⟨a, rfl⟩ ⟨b, rfl⟩ hz ⟨v, hv⟩
  exact ⟨⟨u, v⟩, by ext <;> simp_all⟩

/-- If `z` is an integral element of `QuadraticAlgebra ℚ a b`, then the denominator of `z.im` times
`z` lies in `QuadraticAlgebra ℤ a b`. -/
theorem im_den_smul_mem {z : QuadraticAlgebra ℚ a b} (hz : IsIntegral ℤ z) :
    (z.im.den : ℤ) • z ∈ 𝒪 :=
  (mem_range_iff_im_mem_range (hz.zsmul _)).mpr (by simp)

private theorem exists_isIntegral_notMem_of_sq_mul_aux {d e : ℤ} (he : discr a b = d ^ 2 * e)
    (he' : 4 ∣ e ^ 2 - e) :
    ∃ t : ℤ, d ∣ 2 * t + b ∧ 4 * d ^ 2 ∣ (2 * t + b) ^ 2 - discr a b := by
  have h : (d * e - b) % 2 = (d ^ 2 * e - discr a b) % 2 := by
    have hm (x : ℤ) : x ^ 2 % 2 = x % 2 := by
      rw [sq, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one x with he|he <;> rw [he] <;> norm_num
    simp [discr_def, Int.sub_emod, Int.mul_emod, Int.add_emod, hm]
  rw [he, Int.sub_self, Int.zero_emod, ← Int.dvd_iff_emod_eq_zero] at h
  obtain ⟨t, ht⟩ := h
  rw [Int.sub_eq_iff_eq_add, eq_comm] at ht
  refine ⟨t, ⟨e, ht⟩, ?_⟩
  obtain ⟨f, hf⟩ := he'
  exact ⟨f, by rw [he, ht, mul_pow, ← mul_sub, hf, mul_left_comm, mul_assoc]⟩

/-- If `discr a b = d ^ 2 * e` with `e` congruent to `0` or `1` modulo `4` and `1 < |d|`, then
there is an integral element `z` of `QuadraticAlgebra ℚ a b` such that `d • z` lies in
`QuadraticAlgebra ℤ a b` but `z` does not. -/
theorem exists_isIntegral_notMem_of_sq_mul {d e : ℤ} (hd : 1 < d.natAbs)
    (he : discr a b = d ^ 2 * e) (he' : e % 4 = 0 ∨ e % 4 = 1) :
    ∃ z : QuadraticAlgebra ℚ a b, IsIntegral ℤ z ∧ d • z ∈ 𝒪 ∧ z ∉ 𝒪 := by
  replace he' : 4 ∣ e ^ 2 - e := by
    rw [← Int.modEq_iff_dvd, Int.ModEq, Int.sq_emod_four]
    cases he' <;> lia
  obtain ⟨t, ht₁, ht₂⟩ := exists_isIntegral_notMem_of_sq_mul_aux he he'
  have hz := isIntegral_inv_smul_of_dvd ht₁ ht₂
  have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by lia)
  refine ⟨(d : ℚ)⁻¹ • (t • 1 + ω : QuadraticAlgebra ℚ a b), hz, ⟨t • 1 + ω, ?_⟩, ?_⟩
  · rw [← Int.cast_smul_eq_zsmul ℚ d, smul_smul, mul_inv_cancel₀ hd', one_smul, map_add,
      map_zsmul, map_one, algebraMap_omega]
  · rintro ⟨y, hy⟩
    have : (y.im : ℚ) * d = 1 := by simpa [← mul_eq_one_iff_eq_inv₀ hd'] using congr_arg im hy
    rw [← Int.cast_mul, Int.cast_eq_one, Int.mul_eq_one_iff_eq_one_or_neg_one] at this
    lia

/-- If `z` is integral and `d • z` is the image of an element `x` of `QuadraticAlgebra ℤ a b`, then
`discr a b * x.im ^ 2` is `d ^ 2` times `t ^ 2 - 4 * n` (here `t` and `n` are the trace and the
norm of `z`). -/
theorem exists_mul_im_sq_eq {z : QuadraticAlgebra ℚ a b} {x : QuadraticAlgebra ℤ a b}
    {d : ℤ} (hz : IsIntegral ℤ z)
    (hx : algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x = d • z) :
    ∃ t n : ℤ, discr a b * x.im ^ 2 = d ^ 2 * (t ^ 2 - 4 * n) := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := isIntegral_iff.mp hz
  refine ⟨t, n, ?_⟩
  replace hx : algebraMap ℤ ℚ x.im = d • z.im := by
    simpa using congr_arg im hx
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  simp_rw [map_mul, map_sub, map_pow, ht, map_mul, hn, map_ofNat, four_mul_norm_eq, sub_sub_cancel,
    discr_intCast, hx, algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
  ring

/-- Let `z` be an integral element such that `d • z` is the image of an element `x` of
`QuadraticAlgebra ℤ a b`, with `d` coprime to `x.im`. Then `discr a b` is `d ^ 2` times an
integer congruent to `0` or `1` modulo `4`. -/
theorem exists_sq_mul_of_isCoprime {z : QuadraticAlgebra ℚ a b} {x : QuadraticAlgebra ℤ a b}
    {d : ℤ} (hz : IsIntegral ℤ z) (hd : IsCoprime d x.im)
    (hx : algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x = d • z) :
    ∃ e : ℤ, discr a b = d ^ 2 * e ∧ (e % 4 = 0 ∨ e % 4 = 1) := by
  obtain ⟨t, n, h⟩ := exists_mul_im_sq_eq hz hx
  obtain ⟨e, he⟩ : d ^ 2 ∣ discr a b := hd.pow.dvd_of_dvd_mul_right ⟨_, h⟩
  refine ⟨e, he, ?_⟩
  obtain hd' | hd' := d.even_or_odd
  · have him : Odd x.im :=
      Int.isCoprime_two_left.mp <| IsCoprime.of_isCoprime_of_dvd_left hd hd'.two_dvd
    have hd₀ : d ≠ 0 := by
      rintro rfl
      simp_all
    rw [he, mul_assoc, mul_right_inj' (Int.pow_ne_zero hd₀)] at h
    replace h := congr_arg (· % 4) h
    rw [Int.mul_emod, Int.sq_emod_four, Int.odd_iff.mp him, mul_one, Int.sub_mul_emod_self_left,
      Int.emod_emod, Int.sq_emod_four] at h
    lia
  · replace he := congr_arg (· % 4) he
    rw [Int.mul_emod, Int.sq_emod_four, Int.odd_iff.mp hd', one_mul, Int.emod_emod] at he
    exact he ▸ discr_emod_four_eq_zero_or_one a b

/-- If `z` is an integral element of `QuadraticAlgebra ℚ a b`, then `discr a b` is the square of
the denominator of `z.im` times an integer congruent to `0` or `1` modulo `4`. -/
theorem exists_im_den_sq_mul {z : QuadraticAlgebra ℚ a b} (hz : IsIntegral ℤ z) :
    ∃ e : ℤ, discr a b = (z.im.den : ℤ) ^ 2 * e ∧ (e % 4 = 0 ∨ e % 4 = 1) := by
  obtain ⟨x, hx⟩ := im_den_smul_mem hz
  refine exists_sq_mul_of_isCoprime hz ?_ hx
  rw [show x.im = z.im.num by simpa using congr_arg im hx]
  exact (Rat.isCoprime_num_den z.im).symm

/-- The order `QuadraticAlgebra ℤ a b` is the integral closure of `ℤ` in `QuadraticAlgebra ℚ a b`
iff `discr a b` is a fundamental discriminant. -/
protected theorem isIntegralClosure_iff :
    IsIntegralClosure (QuadraticAlgebra ℤ a b) ℤ (QuadraticAlgebra ℚ a b) ↔
      Int.IsFundamentalDiscr (discr a b) := by
  have criterion : IsIntegralClosure (QuadraticAlgebra ℤ a b) ℤ (QuadraticAlgebra ℚ a b) ↔
      ∀ x : QuadraticAlgebra ℚ a b, IsIntegral ℤ x ↔
        ∃ y : QuadraticAlgebra ℤ a b, algebraMap _ _ y = x :=
    ⟨fun _ _ ↦ IsIntegralClosure.isIntegral_iff,
      fun h ↦ ⟨FaithfulSMul.algebraMap_injective _ _, fun {x} ↦ h x⟩⟩
  rw [criterion]
  refine ⟨fun h ↦ Int.isFundamentalDiscr_iff_forall_prime.mpr
    ⟨discr_emod_four_eq_zero_or_one a b, fun p hp ⟨e, he, he'⟩ ↦ ?_⟩, fun h z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · obtain ⟨z, hz, -, hz'⟩ := exists_isIntegral_notMem_of_sq_mul (d := p) hp.one_lt he he'
    exact hz' ((h z).mp hz)
  · obtain ⟨e, he, he'⟩ := exists_im_den_sq_mul hz
    simpa [h.eq_one_of_eq_sq_mul he he'] using im_den_smul_mem hz
  · rintro ⟨w, rfl⟩
    exact (Algebra.IsIntegral.isIntegral w).algebraMap

/-- The order `QuadraticAlgebra ℤ a b` is integrally closed iff `discr a b` is a fundamental
discriminant. -/
protected theorem isIntegrallyClosed_iff :
    IsIntegrallyClosed (QuadraticAlgebra ℤ a b) ↔ Int.IsFundamentalDiscr (discr a b) := by
  rw [← Int.isIntegralClosure_iff,
    isIntegrallyClosed_iff_isIntegrallyClosedIn (QuadraticAlgebra ℚ a b)]
  exact ⟨fun _ ↦ .of_isIntegrallyClosedIn, fun _ ↦ .of_isIntegralClosure ℤ⟩

instance [h : Fact (Int.IsFundamentalDiscr (discr a b))] :
    IsIntegrallyClosed (QuadraticAlgebra ℤ a b) :=
  Int.isIntegrallyClosed_iff.mpr h.out

/-- When `discr a b` is a fundamental discriminant, `QuadraticAlgebra ℤ a b` is isomorphic, as a
`ℤ`-algebra, to the integral closure of `ℤ` in `QuadraticAlgebra ℚ a b`. -/
noncomputable def algEquivIntegralClosure (h : Int.IsFundamentalDiscr (discr a b)) :
    QuadraticAlgebra ℤ a b ≃ₐ[ℤ] integralClosure ℤ (QuadraticAlgebra ℚ a b) :=
  haveI := Int.isIntegralClosure_iff.mpr h
  IsIntegralClosure.equiv ℤ (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b)
    (integralClosure ℤ (QuadraticAlgebra ℚ a b))

@[simp]
theorem coe_algEquivIntegralClosure_apply (h : Int.IsFundamentalDiscr (discr a b))
    (x : QuadraticAlgebra ℤ a b) :
    (algEquivIntegralClosure h x : QuadraticAlgebra ℚ a b) =
      algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x :=
  haveI := Int.isIntegralClosure_iff.mpr h
  IsIntegralClosure.algebraMap_equiv ℤ _ (QuadraticAlgebra ℚ a b)
    (integralClosure ℤ (QuadraticAlgebra ℚ a b)) x

theorem coe_algEquivIntegralClosure_omega (h : Int.IsFundamentalDiscr (discr a b)) :
    (algEquivIntegralClosure h ω : QuadraticAlgebra ℚ a b) = ω := by
  simp

@[simp]
theorem algebraMap_algEquivIntegralClosure_symm_apply (h : Int.IsFundamentalDiscr (discr a b))
    (y : integralClosure ℤ (QuadraticAlgebra ℚ a b)) :
    algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b)
      ((algEquivIntegralClosure h).symm y) = y := by
  rw [← coe_algEquivIntegralClosure_apply h, AlgEquiv.apply_symm_apply]

end Int

end QuadraticAlgebra

section
open QuadraticAlgebra

variable {R : Type*} [CommRing R] (a b : R)

open Polynomial in
/-- The discriminant of the polynomial `X ^ 2 - C b * X - C a` is the discriminant `discr a b` of
the quadratic algebra `QuadraticAlgebra R a b`. -/
theorem QuadraticAlgebra.polynomial_discr_eq_discr :
    (X ^ 2 - C b * X - C a).discr = discr a b := by
  nontriviality R
  rw [discr_of_degree_eq_two (by compute_degree!)]
  simp [discr_def]

variable {a b}

/-- The matrix of left multiplication by `z` in the basis `{1, ω}`. -/
theorem Algebra.leftMulMatrix_quadraticAlgebra (z : QuadraticAlgebra R a b) :
    Algebra.leftMulMatrix (basis a b) z = !![z.re, a * z.im; z.im, z.re + b * z.im] := by
  ext i j
  fin_cases i <;>
  fin_cases j <;>
  simp [Algebra.leftMulMatrix_eq_repr_mul]

/-- The algebra trace of `QuadraticAlgebra R a b` is the elementary trace. -/
@[simp]
theorem Algebra.trace_quadraticAlgebra_apply (z : QuadraticAlgebra R a b) :
    Algebra.trace R (QuadraticAlgebra R a b) z = QuadraticAlgebra.trace z := by
  rw [Algebra.trace_eq_matrix_trace (basis a b), Algebra.leftMulMatrix_quadraticAlgebra,
    Matrix.trace_fin_two_of, trace_def]
  ring

/-- The algebra norm of `QuadraticAlgebra R a b` is the elementary norm. -/
@[simp]
theorem Algebra.norm_quadraticAlgebra_apply (z : QuadraticAlgebra R a b) :
    Algebra.norm R z = QuadraticAlgebra.norm z :=
  det_toLinearMap_eq_norm z

/-- The `Algebra.discr` of the standard basis `{1, ω}` is the elementary discriminant. -/
@[simp]
theorem Algebra.discr_quadraticAlgebra :
    Algebra.discr R (basis a b) = QuadraticAlgebra.discr a b := by
  rw [Algebra.discr_def, Matrix.det_fin_two, QuadraticAlgebra.discr_def]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Algebra.trace_quadraticAlgebra_apply, basis_apply_zero, basis_apply_one, one_mul, mul_one,
    omega_mul_omega_eq_mk, QuadraticAlgebra.trace_def, re_one, im_one, re_omega, im_omega]
  ring

end
