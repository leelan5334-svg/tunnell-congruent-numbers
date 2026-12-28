import Conjectures.MathEncyclopedia.TunnellConverseOdd.CompatQuadratic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-!
# Imaginary Quadratic Rings of Integers, Kronecker Symbols, and Ideal Norm Counts

For a squarefree positive integer `n` with `n % 8 ∈ {1, 2, 3}`, this file sets up the maximal
order `QuadRing n = QuadraticAlgebra ℤ (quadA n) (quadB n)` inside `QuadField n` of fundamental
discriminant `-quadDisc n`:
- `n % 8 = 3`: `ℤ[(1 + √(-n))/2]`, `quadDisc n = n`, `oddPart n = n`.
- `n % 8 = 1`: `ℤ[√(-n)]`, `quadDisc n = 4 * n`, `oddPart n = n`.
- `n % 8 = 2`: `ℤ[√(-n)]`, `quadDisc n = 4 * n`, `oddPart n = n / 2`.

We prove:
1. `IsDedekindDomain (QuadRing n)`, `Fintype (ClassGroup (QuadRing n))`, and exact unit count
   `Fintype.card (QuadRing n)ˣ = quadUnitsCard n` (`6` for `n = 3`, `4` for `n = 1`, `2` else).
2. The Kronecker symbol `kron d m` and its multiplicativity and reciprocity properties.
3. Explicit classification of prime ideals above every rational prime `p` (including `p = 2`),
   conjugation `I * starIdeal I = Ideal.span {absNorm I}`, and `ramOddIdeal n`.
4. Exact ideal norm counting: `#{I : Ideal (QuadRing n) | Ideal.absNorm I = m} = rDivisor D 1 m`.
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open scoped nonZeroDivisors

/-! ### Section 1: Parameters, Ring of Integers, Dedekind Domain, Class Group, Units -/

/-- Valid parameter predicate for Tunnell cases: squarefree `n` with `n % 8 ∈ {1, 2, 3}`. -/
def IsTunnellN (n : ℕ) : Prop :=
  Squarefree n ∧ (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3)

lemma IsTunnellN.pos {n : ℕ} (hn : IsTunnellN n) : 0 < n := by
  rcases hn.2 with h | h | h <;> omega

lemma IsTunnellN.ne_zero {n : ℕ} (hn : IsTunnellN n) : n ≠ 0 := hn.pos.ne'

/-- Constant coefficient `a` in `ω² = a + b ω` for the maximal order of `ℚ(√(-n))`. -/
def quadA (n : ℕ) : ℤ := if n % 8 = 3 then -(((n : ℤ) + 1) / 4) else -(n : ℤ)

/-- Linear coefficient `b` in `ω² = a + b ω` for the maximal order of `ℚ(√(-n))`. -/
def quadB (n : ℕ) : ℤ := if n % 8 = 3 then 1 else 0

/-- Positive fundamental discriminant magnitude `D` (`-D` is the discriminant of `ℚ(√(-n))`). -/
def quadDisc (n : ℕ) : ℕ := if n % 8 = 3 then n else 4 * n

/-- Odd part `d_odd` of `n` (`n` if `n` is odd, `n / 2` if `n` is even). -/
def oddPart (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else n

/-- Unit group size `w(-D)` of the imaginary quadratic ring `QuadRing n`. -/
def quadUnitsCard (n : ℕ) : ℕ := if n = 3 then 6 else if n = 1 then 4 else 2

/-- Maximal order `𝒪_K` of `ℚ(√(-n))`. -/
abbrev QuadRing (n : ℕ) : Type := QuadraticAlgebra ℤ (quadA n) (quadB n)

/-- Imaginary quadratic field `K = ℚ(√(-n))`. -/
abbrev QuadField (n : ℕ) : Type := QuadraticAlgebra ℚ (quadA n : ℚ) (quadB n : ℚ)

instance instInfiniteQuadRing (n : ℕ) : Infinite (QuadRing n) :=
  Infinite.of_injective (fun k : ℤ => (k : QuadRing n))
    (fun _ _ h => by simpa using congrArg QuadraticAlgebra.re h)

lemma oddPart_pos {n : ℕ} (hn : IsTunnellN n) : 0 < oddPart n := by
  unfold oddPart
  rcases hn.2 with h | h | h <;> split_ifs <;> omega

lemma oddPart_odd {n : ℕ} (hn : IsTunnellN n) : Odd (oddPart n) := by
  rw [Nat.odd_iff]
  unfold oddPart
  rcases hn.2 with h | h | h <;> split_ifs <;> omega

lemma oddPart_dvd_n {n : ℕ} (hn : IsTunnellN n) : oddPart n ∣ n := by
  unfold oddPart
  rcases hn.2 with h | h | h
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]; exact ⟨2, by omega⟩
  · rw [ite_eq_right (by omega)]

lemma oddPart_squarefree {n : ℕ} (hn : IsTunnellN n) : Squarefree (oddPart n) :=
  hn.1.squarefree_of_dvd (oddPart_dvd_n hn)

lemma quadDisc_pos {n : ℕ} (hn : IsTunnellN n) : 0 < quadDisc n := by
  have := hn.pos; unfold quadDisc; split_ifs <;> omega

lemma quadDisc_ge_three {n : ℕ} (hn : IsTunnellN n) : 3 ≤ quadDisc n := by
  unfold quadDisc; rcases hn.2 with h | h | h <;> split_ifs <;> omega

lemma discr_quadRing {n : ℕ} (hn : IsTunnellN n) :
    QuadraticAlgebra.discr (quadA n) (quadB n) = -(quadDisc n : ℤ) := by
  unfold QuadraticAlgebra.discr quadA quadB quadDisc
  rcases hn.2 with h | h | h
  · simp [show n % 8 ≠ 3 by omega]
  · simp [show n % 8 ≠ 3 by omega]
  · simp [h]; omega

lemma discr_quadField {n : ℕ} (hn : IsTunnellN n) :
    QuadraticAlgebra.discr (quadA n : ℚ) (quadB n : ℚ) = -(quadDisc n : ℚ) := by
  have hZ := discr_quadRing hn
  unfold QuadraticAlgebra.discr at hZ ⊢
  exact_mod_cast hZ

lemma isFundamentalDiscr_quadRing {n : ℕ} (hn : IsTunnellN n) :
    Int.IsFundamentalDiscr (QuadraticAlgebra.discr (quadA n) (quadB n)) := by
  rw [discr_quadRing hn, Int.isFundamentalDiscr_iff_squarefree]
  have hsqZ : Squarefree (n : ℤ) := Int.squarefree_natCast.mpr hn.1
  have hsqNeg : Squarefree (-(n : ℤ)) := fun x hx => hsqZ x (dvd_neg.mp hx)
  rcases hn.2 with h1 | h2 | h3
  · right
    have hD : quadDisc n = 4 * n := by simp [quadDisc, show n % 8 ≠ 3 by omega]
    rw [hD]
    have hdiv : -((4 * n : ℕ) : ℤ) / 4 = -(n : ℤ) := by push_cast; omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hdiv]; exact hsqNeg
    · rw [hdiv]; omega
  · right
    have hD : quadDisc n = 4 * n := by simp [quadDisc, show n % 8 ≠ 3 by omega]
    rw [hD]
    have hdiv : -((4 * n : ℕ) : ℤ) / 4 = -(n : ℤ) := by push_cast; omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hdiv]; exact hsqNeg
    · rw [hdiv]; omega
  · left
    have hD : quadDisc n = n := by simp [quadDisc, h3]
    rw [hD]
    exact ⟨by omega, hsqNeg⟩

lemma not_isSquare_discr_quadRing {n : ℕ} (hn : IsTunnellN n) :
    ¬ IsSquare (QuadraticAlgebra.discr (quadA n) (quadB n)) := by
  rw [discr_quadRing hn]
  rintro ⟨r, hr⟩
  have hpos : (0 : ℤ) < (quadDisc n : ℤ) := Int.natCast_pos.mpr (quadDisc_pos hn)
  nlinarith [sq_nonneg r]

lemma not_isSquare_discr_quadField {n : ℕ} (hn : IsTunnellN n) :
    ¬ IsSquare (QuadraticAlgebra.discr (quadA n : ℚ) (quadB n : ℚ)) := by
  rw [discr_quadField hn]
  rintro ⟨r, hr⟩
  have hpos : (0 : ℚ) < (quadDisc n : ℚ) := Nat.cast_pos.mpr (quadDisc_pos hn)
  nlinarith [sq_nonneg r]

lemma quadRing_norm_eq {n : ℕ} (x : QuadRing n) :
    x.norm = x.re ^ 2 + quadB n * x.re * x.im - quadA n * x.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

section QuadRingInstances

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

instance instFactNotSquareQuadRing :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (quadA n) (quadB n))) :=
  ⟨not_isSquare_discr_quadRing hnFact.out⟩

instance instFactNotSquareQuadField :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (quadA n : ℚ) (quadB n : ℚ))) :=
  ⟨not_isSquare_discr_quadField hnFact.out⟩

instance instFactFundDiscrQuadRing :
    Fact (Int.IsFundamentalDiscr (QuadraticAlgebra.discr (quadA n) (quadB n))) :=
  ⟨isFundamentalDiscr_quadRing hnFact.out⟩

instance instIsIntegralClosureQuadRing :
    IsIntegralClosure (QuadRing n) ℤ (QuadField n) :=
  QuadraticAlgebra.Int.isIntegralClosure_iff.mpr (isFundamentalDiscr_quadRing hnFact.out)

instance instIsDedekindDomainQuadRing : IsDedekindDomain (QuadRing n) :=
  IsIntegralClosure.isDedekindDomain ℤ ℚ (QuadField n) (QuadRing n)

instance instHasFiniteQuotientsQuadRing : Ring.HasFiniteQuotients (QuadRing n) :=
  Ring.HasFiniteQuotients.of_module_finite ℤ (QuadRing n)

noncomputable instance instFintypeClassGroupQuadRing : Fintype (ClassGroup (QuadRing n)) :=
  ClassGroup.fintypeOfAdmissibleOfFinite ℚ (QuadField n) AbsoluteValue.absIsAdmissible

lemma quadRing_four_mul_norm (x : QuadRing n) :
    4 * x.norm = (2 * x.re + quadB n * x.im) ^ 2 + (quadDisc n : ℤ) * x.im ^ 2 := by
  have hd := discr_quadRing hnFact.out
  unfold QuadraticAlgebra.discr at hd
  rw [quadRing_norm_eq]
  linear_combination -(x.im ^ 2 * hd)

lemma quadRing_norm_nonneg (x : QuadRing n) : 0 ≤ x.norm := by
  have h4 := quadRing_four_mul_norm x
  have hD : (0 : ℤ) ≤ (quadDisc n : ℤ) := Int.natCast_nonneg _
  nlinarith [sq_nonneg (2 * x.re + quadB n * x.im), sq_nonneg x.im]

lemma quadRing_norm_eq_zero_iff (x : QuadRing n) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := quadRing_four_mul_norm x
    rw [h, mul_zero] at h4
    have hD : (0 : ℤ) < (quadDisc n : ℤ) := Int.natCast_pos.mpr (quadDisc_pos hnFact.out)
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re + quadB n * x.im), sq_nonneg x.im]
    have hre : x.re = 0 := by rw [him] at h4; nlinarith
    ext <;> simp [hre, him]
  · rintro rfl; exact QuadraticAlgebra.norm_zero

lemma quadRing_isUnit_iff (x : QuadRing n) : IsUnit x ↔ x.norm = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : u.val.norm * u.inv.norm = 1 := by
      rw [← map_mul, u.val_inv, map_one]
    exact Int.eq_one_of_mul_eq_one_right (quadRing_norm_nonneg u.val) hmul
  · intro h
    have hms : x * star x = 1 := by
      ext
      · change (x * star x).re = 1
        have := quadRing_norm_eq x
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
        linarith
      · change (x * star x).im = 0
        simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
        ring
    have hsm : star x * x = 1 := by rw [mul_comm]; exact hms
    exact ⟨⟨x, star x, hms, hsm⟩, rfl⟩

lemma absNorm_span_singleton_quadRing (x : QuadRing n) :
    Ideal.absNorm (Ideal.span ({x} : Set (QuadRing n))) = x.norm.natAbs := by
  rw [Ideal.absNorm_span_singleton]
  exact congrArg Int.natAbs (Algebra.norm_quadraticAlgebra_apply
    (a := quadA n) (b := quadB n) x)

lemma quad_absNorm_eq_card (J : Ideal (QuadRing n)) :
    Ideal.absNorm J = Nat.card (QuadRing n ⧸ J) := rfl

lemma absNorm_span_natCast_quadRing (m : ℕ) :
    Ideal.absNorm (Ideal.span ({(m : QuadRing n)} : Set (QuadRing n))) = m ^ 2 := by
  rw [absNorm_span_singleton_quadRing, QuadraticAlgebra.norm_natCast]
  exact_mod_cast Int.natAbs_natCast (m ^ 2)

private lemma quadRing_unit_bounds (x : QuadRing n) (hx : x.norm = 1) :
    (-2 ≤ x.re ∧ x.re ≤ 2) ∧ (-1 ≤ x.im ∧ x.im ≤ 1) := by
  have h4 := quadRing_four_mul_norm x
  rw [hx] at h4
  have hD : (3 : ℤ) ≤ (quadDisc n : ℤ) := by exact_mod_cast quadDisc_ge_three hnFact.out
  have hsq_im : x.im ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (2 * x.re + quadB n * x.im)]
  have him : -1 ≤ x.im ∧ x.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hsq_lin : (2 * x.re + quadB n * x.im) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg x.im]
  have hlin : -2 ≤ 2 * x.re + quadB n * x.im ∧ 2 * x.re + quadB n * x.im ≤ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have hb : quadB n = 0 ∨ quadB n = 1 := by unfold quadB; split_ifs <;> simp
  have hre : -2 ≤ x.re ∧ x.re ≤ 2 := by
    rcases hb with h | h <;> exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨hre, him⟩

/-- Exact finite characterization of units in `QuadRing n`. -/
noncomputable instance instFintypeUnitsQuadRing : Fintype (QuadRing n)ˣ := by
  let S : Finset (QuadRing n) :=
    (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).image fun p => ⟨p.1, p.2⟩
  refine Fintype.ofInjective (fun u : (QuadRing n)ˣ => (⟨u.val, ?_⟩ : S)) (fun u v h => ?_)
  · simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    have hb := quadRing_unit_bounds u.val ((quadRing_isUnit_iff u.val).mp u.isUnit)
    exact ⟨u.val.re, u.val.im, ⟨hb.1, ⟨by omega, by omega⟩⟩, rfl⟩
  · exact Units.ext (congrArg Subtype.val h)

/-- Exact unit count `|(QuadRing n)ˣ| = quadUnitsCard n` (`6` for `n=3`, `4` for `n=1`, `2` else). -/
theorem card_units_quadRing : Fintype.card (QuadRing n)ˣ = quadUnitsCard n := by
  let S := (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
    fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : QuadRing n).norm = 1
  have hbij : Fintype.card (QuadRing n)ˣ = S.card := by
    rw [← Fintype.card_coe]
    symm
    refine Fintype.card_of_bijective (f := fun p : S =>
        ((quadRing_isUnit_iff ⟨p.1.1, p.1.2⟩).mpr (Finset.mem_filter.mp p.2).2).unit) ⟨?_, ?_⟩
    · intro p q h
      have hval : (⟨p.1.1, p.1.2⟩ : QuadRing n) = ⟨q.1.1, q.1.2⟩ := by
        simpa using congrArg Units.val h
      apply Subtype.ext
      exact Prod.ext (congrArg QuadraticAlgebra.re hval) (congrArg QuadraticAlgebra.im hval)
    · intro u
      have hu : u.val.norm = 1 := (quadRing_isUnit_iff u.val).mp u.isUnit
      have hb := quadRing_unit_bounds u.val hu
      refine ⟨⟨(u.val.re, u.val.im), ?_⟩, Units.ext (by simp)⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hb.1, ⟨by omega, by omega⟩⟩, hu⟩
  rw [hbij]
  by_cases hn3 : n = 3
  · subst hn3
    have : S.card = 6 := by decide
    simpa [quadUnitsCard] using this
  · by_cases hn1 : n = 1
    · subst hn1
      have : S.card = 4 := by decide
      simpa [quadUnitsCard] using this
    · have hD5 : (5 : ℤ) ≤ (quadDisc n : ℤ) := by
        have hD : 5 ≤ quadDisc n := by
          unfold quadDisc; rcases hnFact.out.2 with h | h | h <;> split_ifs <;> omega
        exact_mod_cast hD
      have hset : S = {(-1, 0), (1, 0)} := by
        ext ⟨r, s⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hnorm⟩
          have h4 := quadRing_four_mul_norm (⟨r, s⟩ : QuadRing n)
          rw [hnorm] at h4
          have hs0 : s = 0 := by nlinarith [sq_nonneg (2 * r + quadB n * s), sq_nonneg s]
          subst hs0
          have hr2 : r ^ 2 = 1 := by
            have h4' : 4 = (2 * r) ^ 2 := by simpa using h4
            nlinarith
          have : r = -1 ∨ r = 1 := by
            have : (r - 1) * (r + 1) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h <;> omega
          rcases this with rfl | rfl <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
          · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
      rw [hset, Finset.card_pair (by decide)]
      simp [quadUnitsCard, hn3, hn1]

lemma eq_of_le_of_absNorm_eq {I J : Ideal (QuadRing n)} (hle : I ≤ J)
    (hne : J ≠ ⊥) (hnorm : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  have hdvd : J ∣ I := Ideal.dvd_iff_le.mpr hle
  obtain ⟨K, hK⟩ := hdvd
  have hKnorm : Ideal.absNorm K = 1 := by
    rw [hK, map_mul] at hnorm
    have hJpos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)
    exact Nat.eq_of_mul_eq_mul_left hJpos (by omega)
  have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hKnorm
  rw [hK, hKtop, Ideal.mul_top]

end QuadRingInstances

/-! ### Section 2: Kronecker Symbol and Divisor Sums -/

/-- Kronecker symbol `(d / 2)` at the prime `2`. -/
def kronTwo (d : ℤ) : ℤ :=
  if d % 2 = 0 then 0 else if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1

/-- Kronecker symbol `(d / m)` for `d : ℤ` and `m : ℕ` (`0` at `m = 0`). -/
def kron (d : ℤ) (m : ℕ) : ℤ :=
  if m = 0 then 0
  else kronTwo d ^ (m.factorization 2) * jacobiSym d (m / 2 ^ (m.factorization 2))

/-- Signed fundamental discriminant `(-1)^((e-1)/2) * e` for odd `e`. -/
def signedOdd (e : ℕ) : ℤ := if e % 4 = 1 then (e : ℤ) else -(e : ℤ)

/-- Twisted divisor sum `R_{d₁, d₂}(m) = ∑_{k ∣ m} (d₁/k)(d₂/(m/k))` for `d₁ * d₂ = -D`. -/
def rDivisor (D : ℕ) (d1 : ℤ) (m : ℕ) : ℤ :=
  ∑ k ∈ m.divisors, kron d1 k * kron (-(D : ℤ) / d1) (m / k)

@[simp] lemma kron_zero (d : ℤ) : kron d 0 = 0 := by simp [kron]

@[simp] lemma kron_one (d : ℤ) : kron d 1 = 1 := by simp [kron]

lemma kron_two (d : ℤ) : kron d 2 = kronTwo d := by
  simp [kron, Nat.Prime.factorization_self Nat.prime_two]

lemma kron_of_odd (d : ℤ) {m : ℕ} (hm : Odd m) : kron d m = jacobiSym d m := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have hf : m.factorization 2 = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    right; left
    rcases hm with ⟨k, rfl⟩; omega
  simp [kron, hm0, hf]

lemma kron_prime_odd (d : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    kron d p = jacobiSym d p :=
  kron_of_odd d (hp.odd_of_ne_two hp2)

lemma kron_mul (d : ℤ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    kron d (a * b) = kron d a * kron d b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [kron, ha, hb, hab, ↓reduceIte]
  set va := a.factorization 2
  set vb := b.factorization 2
  have hfab : (a * b).factorization 2 = va + vb := by
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  rw [hfab, pow_add]
  obtain ⟨a', ha'⟩ := Nat.ordProj_dvd a 2
  obtain ⟨b', hb'⟩ := Nat.ordProj_dvd b 2
  change a = 2 ^ va * a' at ha'
  change b = 2 ^ vb * b' at hb'
  have h1 : a / 2 ^ va = a' := by rw [ha', Nat.mul_div_cancel_left _ (by positivity)]
  have h2 : b / 2 ^ vb = b' := by rw [hb', Nat.mul_div_cancel_left _ (by positivity)]
  have h3 : a * b / 2 ^ (va + vb) = a' * b' := by
    have : a * b = 2 ^ (va + vb) * (a' * b') := by rw [pow_add, ha', hb']; ring
    rw [this, Nat.mul_div_cancel_left _ (by positivity)]
  have ha'0 : a' ≠ 0 := by intro h; rw [h, mul_zero] at ha'; exact ha ha'
  have hb'0 : b' ≠ 0 := by intro h; rw [h, mul_zero] at hb'; exact hb hb'
  rw [h1, h2, h3, jacobiSym.mul_right' d ha'0 hb'0]
  ring

lemma kron_pow (d : ℤ) {a : ℕ} (ha : a ≠ 0) (k : ℕ) : kron d (a ^ k) = kron d a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, kron_mul d (pow_ne_zero k ha) ha, ih]

lemma kronTwo_mul (d₁ d₂ : ℤ) : kronTwo (d₁ * d₂) = kronTwo d₁ * kronTwo d₂ := by
  unfold kronTwo
  have h1 : d₁ % 8 = 0 ∨ d₁ % 8 = 1 ∨ d₁ % 8 = 2 ∨ d₁ % 8 = 3 ∨
      d₁ % 8 = 4 ∨ d₁ % 8 = 5 ∨ d₁ % 8 = 6 ∨ d₁ % 8 = 7 := by omega
  have h2 : d₂ % 8 = 0 ∨ d₂ % 8 = 1 ∨ d₂ % 8 = 2 ∨ d₂ % 8 = 3 ∨
      d₂ % 8 = 4 ∨ d₂ % 8 = 5 ∨ d₂ % 8 = 6 ∨ d₂ % 8 = 7 := by omega
  have hm2 : (d₁ * d₂) % 2 = ((d₁ % 8) * (d₂ % 8)) % 2 := by
    rw [Int.mul_emod, show d₁ % 2 = (d₁ % 8) % 2 by omega, show d₂ % 2 = (d₂ % 8) % 2 by omega,
      ← Int.mul_emod]
  have hm8 : (d₁ * d₂) % 8 = ((d₁ % 8) * (d₂ % 8)) % 8 := Int.mul_emod d₁ d₂ 8
  rw [hm2, hm8, show d₁ % 2 = (d₁ % 8) % 2 by omega, show d₂ % 2 = (d₂ % 8) % 2 by omega]
  rcases h1 with c1 | c1 | c1 | c1 | c1 | c1 | c1 | c1 <;>
    rcases h2 with c2 | c2 | c2 | c2 | c2 | c2 | c2 | c2 <;>
    simp [c1, c2]

lemma kron_mul_left (d₁ d₂ : ℤ) {m : ℕ} (hm : m ≠ 0) :
    kron (d₁ * d₂) m = kron d₁ m * kron d₂ m := by
  simp only [kron, hm, ↓reduceIte, kronTwo_mul, mul_pow, jacobiSym.mul_left]
  ring

@[simp] lemma kron_one_left {m : ℕ} (hm : m ≠ 0) : kron 1 m = 1 := by
  simp [kron, hm, kronTwo]

lemma kron_signedOdd_prime_eq_jacobiSym {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℕ} (hm : m ≠ 0) : kron (signedOdd p) m = jacobiSym (m : ℤ) p := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm
  | one => simp
  | prime_pow q k hq hk =>
    rw [kron_pow _ hq.ne_zero, Nat.cast_pow, jacobiSym.pow_left]
    congr 1
    by_cases hq2 : q = 2
    · subst hq2
      rw [kron_two, Nat.cast_ofNat, jacobiSym.at_two hp_odd]
      unfold kronTwo signedOdd
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
        have := Nat.odd_iff.mp hp_odd; omega
      rcases hp8 with h | h | h | h
      · have hpz : (p : ZMod 8) = 1 := by rw [← ZMod.natCast_mod, h]; rfl
        have h1 : (p : ℤ) % 8 = 1 := by omega
        rw [hpz]; simp [show p % 4 = 1 by omega, show (p : ℤ) % 2 = 1 by omega, h1]
      · have hpz : (p : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, h]; rfl
        have h3 : (-(p : ℤ)) % 8 = 5 := by omega
        rw [hpz]; simp [show p % 4 ≠ 1 by omega, show (-(p : ℤ)) % 2 = 1 by omega, h3]
      · have hpz : (p : ZMod 8) = 5 := by rw [← ZMod.natCast_mod, h]; rfl
        have h5 : (p : ℤ) % 8 = 5 := by omega
        rw [hpz]; simp [show p % 4 = 1 by omega, show (p : ℤ) % 2 = 1 by omega, h5]
      · have hpz : (p : ZMod 8) = 7 := by rw [← ZMod.natCast_mod, h]; rfl
        have h7 : (-(p : ℤ)) % 8 = 1 := by omega
        rw [hpz]; simp [show p % 4 ≠ 1 by omega, show (-(p : ℤ)) % 2 = 1 by omega, h7]
    · rw [kron_prime_odd _ hq hq2]
      have hq_odd : Odd q := hq.odd_of_ne_two hq2
      rcases hp_mod4 with hp1 | hp3
      · simp only [signedOdd, hp1, ↓reduceIte]
        exact jacobiSym.quadratic_reciprocity_one_mod_four hp1 hq_odd
      · simp only [signedOdd, show p % 4 ≠ 1 by omega, ↓reduceIte]
        rw [show -(p : ℤ) = (-1) * (p : ℤ) by ring, jacobiSym.mul_left,
          jacobiSym.at_neg_one hq_odd]
        have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by have := Nat.odd_iff.mp hq_odd; omega
        rcases hq4 with hq1 | hq3
        · have hqz : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hq1]; rfl
          rw [hqz, jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hq1]
          simp [ZMod.χ₄]
        · have hqz : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hq3]; rfl
          rw [hqz, jacobiSym.quadratic_reciprocity_three_mod_four hp3 hq3]
          simp [ZMod.χ₄]
  | coprime a b ha hb hcop iha ihb =>
    rw [kron_mul _ (by omega) (by omega), Nat.cast_mul, jacobiSym.mul_left,
      iha (by omega), ihb (by omega)]

lemma signedOdd_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    signedOdd (a * b) = signedOdd a * signedOdd b := by
  unfold signedOdd
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by have := Nat.odd_iff.mp ha; omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by have := Nat.odd_iff.mp hb; omega
  have hm4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  rcases ha4 with h1 | h1 <;> rcases hb4 with h2 | h2 <;>
    simp [h1, h2, hm4]

lemma signedOdd_pow {p : ℕ} (hp : Odd p) (k : ℕ) :
    signedOdd (p ^ k) = signedOdd p ^ k := by
  induction k with
  | zero => simp [signedOdd]
  | succ k ih =>
    rw [pow_succ, pow_succ, signedOdd_mul (hp.pow) hp, ih]

lemma kron_signedOdd_eq_jacobiSym {e : ℕ} (he : Odd e) {m : ℕ} (hm : m ≠ 0) :
    kron (signedOdd e) m = jacobiSym (m : ℤ) e := by
  have he_pos : 0 < e := by rcases he with ⟨k, rfl⟩; omega
  induction e using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [signedOdd, hm]
  | prime_pow p k hp hk =>
    have hp_odd : Odd p := by
      rw [Nat.odd_iff]
      by_contra h2
      have hpe : 2 ∣ p := by omega
      have h2k : 2 ∣ p ^ k := dvd_pow hpe hk.ne'
      have := Nat.odd_iff.mp he
      omega
    have hp2 : p ≠ 2 := by have := Nat.odd_iff.mp hp_odd; omega
    rw [signedOdd_pow hp_odd k, jacobiSym.pow_right]
    clear he he_pos hk
    induction k with
    | zero => simp [hm]
    | succ k' ih =>
      rw [pow_succ, pow_succ, kron_mul_left _ _ hm, ih,
        kron_signedOdd_prime_eq_jacobiSym hp hp2 hm]
  | coprime a b ha hb hcop iha ihb =>
    have ha_odd : Odd a := (Nat.odd_mul.mp he).1
    have hb_odd : Odd b := (Nat.odd_mul.mp he).2
    rw [signedOdd_mul ha_odd hb_odd, kron_mul_left _ _ hm,
      jacobiSym.mul_right' (m : ℤ) (by omega) (by omega),
      iha ha_odd (by omega), ihb hb_odd (by omega)]

/-! ### Section 3: Prime Splitting and Conjugation of Ideals in `QuadRing n` -/

section PrimeSplitting

/-- Conjugation on ideals of `QuadRing n` induced by `QuadraticAlgebra.starAlgEquiv`. -/
def starIdeal {n : ℕ} (I : Ideal (QuadRing n)) : Ideal (QuadRing n) :=
  Ideal.map (QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := quadA n) (b := quadB n) :
    QuadRing n →+* QuadRing n) I

lemma starIdeal_mul {n : ℕ} (I J : Ideal (QuadRing n)) :
    starIdeal (I * J) = starIdeal I * starIdeal J :=
  Ideal.map_mul _ I J

lemma starIdeal_top {n : ℕ} : starIdeal (⊤ : Ideal (QuadRing n)) = ⊤ :=
  Ideal.map_top _

lemma starIdeal_starIdeal {n : ℕ} (I : Ideal (QuadRing n)) : starIdeal (starIdeal I) = I := by
  unfold starIdeal
  rw [Ideal.map_map]
  have hcomp : ((QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := quadA n) (b := quadB n) :
      QuadRing n →+* QuadRing n).comp
      (QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := quadA n) (b := quadB n) :
      QuadRing n →+* QuadRing n)) = RingHom.id _ := by
    ext x <;> simp [QuadraticAlgebra.starAlgEquiv]
  rw [hcomp, Ideal.map_id]

lemma starIdeal_span_singleton {n : ℕ} (x : QuadRing n) :
    starIdeal (Ideal.span ({x} : Set (QuadRing n))) = Ideal.span ({star x} : Set (QuadRing n)) := by
  simp [starIdeal, Ideal.map_span]

lemma starIdeal_span_natCast {n : ℕ} (m : ℕ) :
    starIdeal (Ideal.span ({(m : QuadRing n)} : Set (QuadRing n))) =
      Ideal.span ({(m : QuadRing n)} : Set (QuadRing n)) := by
  rw [starIdeal_span_singleton]
  have hst : star (m : QuadRing n) = (m : QuadRing n) := by
    ext <;> simp
  rw [hst]

/-- Evaluation homomorphism `QuadRing n →+* ZMod p` sending `ω ↦ r` when `r² = a + b r`. -/
def evalModP {n : ℕ} (p : ℕ) (r : ZMod p)
    (hr : r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r) : QuadRing n →+* ZMod p where
  toFun x := (x.re : ZMod p) + (x.im : ZMod p) * r
  map_one' := by change ((1 : ℤ) : ZMod p) + ((0 : ℤ) : ZMod p) * r = 1; simp
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul]
    linear_combination (x.im : ZMod p) * (y.im : ZMod p) * hr.symm
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring

lemma evalModP_surjective {n : ℕ} (p : ℕ) [NeZero p] (r : ZMod p)
    (hr : r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r) :
    Function.Surjective (evalModP (n := n) p r hr) := by
  intro c
  refine ⟨⟨(c.val : ℤ), 0⟩, ?_⟩
  simp [evalModP]

/-- Ideal `(p, ω - r.val)` associated to a root `r : ZMod p` of `X² - b X - a`. -/
def idealOfRoot {n : ℕ} (p : ℕ) (r : ZMod p) : Ideal (QuadRing n) :=
  Ideal.span {(p : QuadRing n), (⟨-(r.val : ℤ), 1⟩ : QuadRing n)}

lemma ker_evalModP_eq_idealOfRoot {n : ℕ} (p : ℕ) [NeZero p] (r : ZMod p)
    (hr : r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r) :
    RingHom.ker (evalModP (n := n) p r hr) = idealOfRoot (n := n) p r := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hval : (x.re : ZMod p) + (x.im : ZMod p) * (r.val : ZMod p) = 0 := by
      simpa [evalModP, ZMod.natCast_zmod_val] using hx
    have hdvd : (p : ℤ) ∣ x.re + x.im * (r.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hval
    obtain ⟨q, hq⟩ := hdvd
    have hx_eq : x = (⟨q, 0⟩ : QuadRing n) * (p : QuadRing n) +
        (⟨x.im, 0⟩ : QuadRing n) * (⟨-(r.val : ℤ), 1⟩ : QuadRing n) := by
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast]
        linarith
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast]
        ring
    rw [hx_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [idealOfRoot, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker]; simp [evalModP]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change ((-(r.val : ℤ) : ℤ) : ZMod p) + ((1 : ℤ) : ZMod p) * r = 0
      simp

lemma idealOfRoot_isMaximal {n p : ℕ} (hp : p.Prime) (r : ZMod p)
    (hr : r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r) :
    (idealOfRoot (n := n) p r).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ker_evalModP_eq_idealOfRoot p r hr]
  exact RingHom.ker_isMaximal_of_surjective _ (evalModP_surjective p r hr)

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

lemma absNorm_idealOfRoot {p : ℕ} (hp : p.Prime) (r : ZMod p)
    (hr : r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r) :
    Ideal.absNorm (idealOfRoot (n := n) p r) = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [quad_absNorm_eq_card, ← ker_evalModP_eq_idealOfRoot p r hr]
  have e := RingHom.quotientKerEquivOfSurjective (evalModP_surjective (n := n) p r hr)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

omit hnFact in
lemma idealOfRoot_ne_of_ne {p : ℕ} (hp : p.Prime) {r₁ r₂ : ZMod p}
    (hr₁ : r₁ ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r₁)
    (hne : r₁ ≠ r₂) :
    idealOfRoot (n := n) p r₁ ≠ idealOfRoot (n := n) p r₂ := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have hmem : (⟨-(r₂.val : ℤ), 1⟩ : QuadRing n) ∈ idealOfRoot (n := n) p r₁ := by
    rw [heq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [← ker_evalModP_eq_idealOfRoot p r₁ hr₁, RingHom.mem_ker] at hmem
  have h0 : -r₂ + r₁ = 0 := by
    change ((-(r₂.val : ℤ) : ℤ) : ZMod p) + ((1 : ℤ) : ZMod p) * r₁ = 0 at hmem
    simpa using hmem
  exact hne (by linear_combination h0)

lemma idealOfRoot_mul_eq_span {p : ℕ} (hp : p.Prime) {r₁ r₂ : ZMod p}
    (hr₁ : r₁ ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r₁)
    (hr₂ : r₂ ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r₂)
    (hsum : r₁ + r₂ = (quadB n : ZMod p)) (hprod : r₁ * r₂ = -(quadA n : ZMod p)) :
    idealOfRoot (n := n) p r₁ * idealOfRoot (n := n) p r₂ =
      Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : idealOfRoot (n := n) p r₁ * idealOfRoot (n := n) p r₂ ≤
      Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) := by
    rw [idealOfRoot, idealOfRoot, Ideal.span_mul_span, Ideal.span_le]
    intro x hx
    rcases Set.mem_mul.mp hx with ⟨u, hu, v, hv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      have hre_z : ((quadA n + (r₁.val : ℤ) * (r₂.val : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast; simp [hprod]
      have him_z : ((quadB n - (r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast; simp [← hsum]
      obtain ⟨q1, hq1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre_z
      obtain ⟨q2, hq2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him_z
      refine ⟨⟨q1, q2⟩, ?_⟩
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        linarith
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        linarith
  have hne : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  refine eq_of_le_of_absNorm_eq hle hne ?_
  rw [map_mul, absNorm_idealOfRoot hp r₁ hr₁, absNorm_idealOfRoot hp r₂ hr₂,
    absNorm_span_natCast_quadRing, sq]

omit hnFact in
lemma starIdeal_idealOfRoot {p : ℕ} (hp : p.Prime) {r₁ r₂ : ZMod p}
    (hr₁ : r₁ ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r₁)
    (hr₂ : r₂ ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r₂)
    (hsum : r₁ + r₂ = (quadB n : ZMod p)) :
    starIdeal (idealOfRoot (n := n) p r₁) = idealOfRoot (n := n) p r₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : starIdeal (idealOfRoot (n := n) p r₁) ≤ idealOfRoot (n := n) p r₂ := by
    rw [starIdeal, idealOfRoot, Ideal.map_span, Ideal.span_le]
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp only [map_natCast]; exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, ← ker_evalModP_eq_idealOfRoot p r₂ hr₂, RingHom.mem_ker]
      have hst : (QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := quadA n) (b := quadB n))
          (⟨-(r₁.val : ℤ), 1⟩ : QuadRing n) = ⟨quadB n - (r₁.val : ℤ), -1⟩ := by
        ext
        · simp [QuadraticAlgebra.starAlgEquiv, QuadraticAlgebra.star_mk]; ring
        · simp [QuadraticAlgebra.starAlgEquiv, QuadraticAlgebra.star_mk]
      rw [RingHom.coe_coe, hst]
      change ((quadB n - (r₁.val : ℤ) : ℤ) : ZMod p) + ((-1 : ℤ) : ZMod p) * r₂ = 0
      push_cast
      simp [← hsum]
  have hmax : (starIdeal (idealOfRoot (n := n) p r₁)).IsMaximal := by
    have := idealOfRoot_isMaximal (n := n) hp r₁ hr₁
    exact Ideal.map_isMaximal_of_equiv QuadraticAlgebra.starAlgEquiv.toRingEquiv
  exact hmax.eq_of_le (idealOfRoot_isMaximal hp r₂ hr₂).ne_top hle

/-- Every maximal ideal of `QuadRing n` containing `p` either equals `span {p}` or `idealOfRoot p r`. -/
lemma maximal_over_prime_cases {p : ℕ} (hp : p.Prime) {P : Ideal (QuadRing n)}
    (hP : P.IsMaximal) (hpP : (p : QuadRing n) ∈ P) :
    P = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ∨
    ∃ r : ZMod p, r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r ∧
      P = idealOfRoot (n := n) p r := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr hpP
  have hdvd : Ideal.absNorm P ∣ p ^ 2 := by
    rw [← absNorm_span_natCast_quadRing (n := n) p]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hgt1 : 1 < Ideal.absNorm P := by
    have hne1 : Ideal.absNorm P ≠ 1 := fun h1 => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    have hne0 : Ideal.absNorm P ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)
    omega
  rw [Nat.dvd_prime_pow hp] at hdvd
  obtain ⟨k, hk_le, hk_eq⟩ := hdvd
  have hk_cases : k = 1 ∨ k = 2 := by
    have hk0 : k ≠ 0 := by rintro rfl; simp only [pow_zero] at hk_eq; omega
    omega
  rcases hk_cases with rfl | rfl
  · right
    rw [pow_one] at hk_eq
    have hcard : Nat.card (QuadRing n ⧸ P) = p := by
      rw [← quad_absNorm_eq_card, hk_eq]
    have hfin : Finite (QuadRing n ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
    let _ : Fintype (QuadRing n ⧸ P) := Fintype.ofFinite _
    let _ : Field (QuadRing n ⧸ P) := Ideal.Quotient.field P
    have hchar : CharP (QuadRing n ⧸ P) p := by
      obtain ⟨q, hq⟩ := CharP.exists (QuadRing n ⧸ P)
      have hqp : q ∣ p := by
        rw [← CharP.cast_eq_zero_iff (QuadRing n ⧸ P) q]
        rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
        exact hpP
      rcases CharP.char_is_prime_or_zero (QuadRing n ⧸ P) q with hqp' | rfl
      · have : q = p := (Nat.prime_dvd_prime_iff_eq hqp' hp).mp hqp
        rwa [← this]
      · exfalso; exact absurd (zero_dvd_iff.mp hqp) hp.ne_zero
    have hcard_f : Fintype.card (QuadRing n ⧸ P) = p := by
      rw [← Nat.card_eq_fintype_card, hcard]
    let e : ZMod p ≃+* QuadRing n ⧸ P :=
      RingEquiv.ofBijective (ZMod.castHom dvd_rfl (QuadRing n ⧸ P))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨RingHom.injective _, by rw [ZMod.card, hcard_f]⟩)
    let r : ZMod p := e.symm (Ideal.Quotient.mk P QuadraticAlgebra.omega)
    have hr_img : e r = Ideal.Quotient.mk P QuadraticAlgebra.omega := e.apply_symm_apply _
    have hr : r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r := by
      apply e.injective
      rw [map_pow, map_add, map_mul, map_intCast, map_intCast, hr_img,
        ← map_pow, ← map_intCast (Ideal.Quotient.mk P), ← map_intCast (Ideal.Quotient.mk P),
        ← map_mul, ← map_add]
      congr 1
      ext <;> simp [QuadraticAlgebra.omega, sq]
    refine ⟨r, hr, ?_⟩
    have hcomp : (Ideal.Quotient.mk P).comp (RingHom.id _) =
        (e : ZMod p →+* QuadRing n ⧸ P).comp (evalModP p r hr) := by
      ext x
      have hx : x = (x.re : QuadRing n) + (x.im : QuadRing n) * QuadraticAlgebra.omega := by
        ext <;> simp [QuadraticAlgebra.omega]
      conv_lhs => rw [hx]
      simp [evalModP, hr_img]
    have hle' : idealOfRoot (n := n) p r ≤ P := by
      rw [← ker_evalModP_eq_idealOfRoot p r hr]
      intro x hx
      rw [RingHom.mem_ker] at hx
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := congrArg (fun f : QuadRing n →+* QuadRing n ⧸ P => f x) hcomp
      simp only [RingHom.comp_apply, RingHom.id_apply, RingEquiv.coe_toRingHom] at this
      rw [this, hx, map_zero]
    exact ((idealOfRoot_isMaximal hp r hr).eq_of_le hP.ne_top hle').symm
  · left
    exact (eq_of_le_of_absNorm_eq hle (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)
      (by rw [absNorm_span_natCast_quadRing, hk_eq])).symm

/-- Exact classification of splitting of rational prime `p` in `QuadRing n` via `kron (-D) p`. -/
theorem prime_splitting_quadRing {p : ℕ} (hp : p.Prime) :
    (kron (-(quadDisc n : ℤ)) p = 0 ∧
      ∃ P : Ideal (QuadRing n), P.IsMaximal ∧ Ideal.absNorm P = p ∧
        P ^ 2 = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ∧ starIdeal P = P ∧
        ∀ Q : Ideal (QuadRing n), Q.IsMaximal → (p : QuadRing n) ∈ Q → Q = P) ∨
    (kron (-(quadDisc n : ℤ)) p = 1 ∧
      ∃ P₁ P₂ : Ideal (QuadRing n), P₁ ≠ P₂ ∧ P₁.IsMaximal ∧ P₂.IsMaximal ∧
        Ideal.absNorm P₁ = p ∧ Ideal.absNorm P₂ = p ∧
        P₁ * P₂ = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ∧ starIdeal P₁ = P₂ ∧
        ∀ Q : Ideal (QuadRing n), Q.IsMaximal → (p : QuadRing n) ∈ Q → Q = P₁ ∨ Q = P₂) ∨
    (kron (-(quadDisc n : ℤ)) p = -1 ∧
      (Ideal.span ({(p : QuadRing n)} : Set (QuadRing n))).IsMaximal ∧
      Ideal.absNorm (Ideal.span ({(p : QuadRing n)} : Set (QuadRing n))) = p ^ 2 ∧
      ∀ Q : Ideal (QuadRing n), Q.IsMaximal → (p : QuadRing n) ∈ Q →
        Q = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n))) := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases hnFact.out.2 with h1 | h2 | h3
    · -- n % 8 = 1: D = 4n, b = 0, a = -n (odd), r = 1 is double root mod 2
      left
      have hD : quadDisc n = 4 * n := by simp [quadDisc, show n % 8 ≠ 3 by omega]
      have hk : kron (-(quadDisc n : ℤ)) 2 = 0 := by rw [kron_two, hD]; simp [kronTwo]; omega
      have ha2 : (quadA n : ZMod 2) = 1 := by
        simp only [quadA, show n % 8 ≠ 3 by omega, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        have hn2 : (n : ZMod 2) = 1 := by
          rw [← ZMod.natCast_mod, show n % 2 = 1 by omega]; rfl
        rw [hn2]; decide
      have hb2 : (quadB n : ZMod 2) = 0 := by simp [quadB, show n % 8 ≠ 3 by omega]
      have hr : (1 : ZMod 2) ^ 2 = (quadA n : ZMod 2) + (quadB n : ZMod 2) * 1 := by
        rw [ha2, hb2]; decide
      refine ⟨hk, idealOfRoot 2 1, idealOfRoot_isMaximal Nat.prime_two 1 hr,
        absNorm_idealOfRoot Nat.prime_two 1 hr, ?_, ?_, ?_⟩
      · rw [sq]; exact idealOfRoot_mul_eq_span Nat.prime_two hr hr (by rw [hb2]; decide)
          (by rw [ha2]; decide)
      · exact starIdeal_idealOfRoot Nat.prime_two hr hr (by rw [hb2]; decide)
      · intro Q hQ h2Q
        rcases maximal_over_prime_cases Nat.prime_two hQ h2Q with rfl | ⟨r, hr', rfl⟩
        · exfalso
          have hle : Ideal.span ({((2 : ℕ) : QuadRing n)} : Set (QuadRing n)) ≤ idealOfRoot 2 1 :=
            (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _))
          have heq := hQ.eq_of_le (idealOfRoot_isMaximal Nat.prime_two 1 hr).ne_top hle
          have := congrArg Ideal.absNorm heq
          rw [absNorm_span_natCast_quadRing 2, absNorm_idealOfRoot Nat.prime_two 1 hr] at this
          norm_num at this
        · have hr1 : r = 1 := by
            rw [ha2, hb2] at hr'; fin_cases r
            · exfalso; revert hr'; decide
            · rfl
          subst hr1; rfl
    · -- n % 8 = 2: D = 4n, b = 0, a = -n (even), r = 0 is double root mod 2
      left
      have hD : quadDisc n = 4 * n := by simp [quadDisc, show n % 8 ≠ 3 by omega]
      have hk : kron (-(quadDisc n : ℤ)) 2 = 0 := by rw [kron_two, hD]; simp [kronTwo]; omega
      have ha2 : (quadA n : ZMod 2) = 0 := by
        simp only [quadA, show n % 8 ≠ 3 by omega, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        have hn2 : (n : ZMod 2) = 0 := by
          rw [← ZMod.natCast_mod, show n % 2 = 0 by omega]; rfl
        rw [hn2]; decide
      have hb2 : (quadB n : ZMod 2) = 0 := by simp [quadB, show n % 8 ≠ 3 by omega]
      have hr : (0 : ZMod 2) ^ 2 = (quadA n : ZMod 2) + (quadB n : ZMod 2) * 0 := by
        rw [ha2, hb2]; decide
      refine ⟨hk, idealOfRoot 2 0, idealOfRoot_isMaximal Nat.prime_two 0 hr,
        absNorm_idealOfRoot Nat.prime_two 0 hr, ?_, ?_, ?_⟩
      · rw [sq]; exact idealOfRoot_mul_eq_span Nat.prime_two hr hr (by rw [hb2]; decide)
          (by rw [ha2]; decide)
      · exact starIdeal_idealOfRoot Nat.prime_two hr hr (by rw [hb2]; decide)
      · intro Q hQ h2Q
        rcases maximal_over_prime_cases Nat.prime_two hQ h2Q with rfl | ⟨r, hr', rfl⟩
        · exfalso
          have hle : Ideal.span ({((2 : ℕ) : QuadRing n)} : Set (QuadRing n)) ≤ idealOfRoot 2 0 :=
            (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _))
          have heq := hQ.eq_of_le (idealOfRoot_isMaximal Nat.prime_two 0 hr).ne_top hle
          have := congrArg Ideal.absNorm heq
          rw [absNorm_span_natCast_quadRing 2, absNorm_idealOfRoot Nat.prime_two 0 hr] at this
          norm_num at this
        · have hr0 : r = 0 := by
            rw [ha2, hb2] at hr'; fin_cases r
            · rfl
            · exfalso; revert hr'; decide
          subst hr0; rfl
    · -- n % 8 = 3: D = n, b = 1, a = -(n+1)/4 (odd), no root mod 2 -> inert
      right; right
      have hD : quadDisc n = n := by simp [quadDisc, h3]
      have hk : kron (-(quadDisc n : ℤ)) 2 = -1 := by
        rw [kron_two, hD]; unfold kronTwo
        have h3Z : (-(n : ℤ)) % 8 = 5 := by omega
        have h2Z : (-(n : ℤ)) % 2 = 1 := by omega
        simp [h2Z, h3Z]
      have ha2 : (quadA n : ZMod 2) = 1 := by
        have hodd : ∃ k : ℤ, -(((n : ℤ) + 1) / 4) = 2 * k + 1 :=
          ⟨(-(((n : ℤ) + 1) / 4) - 1) / 2, by omega⟩
        obtain ⟨k, hk_eq⟩ := hodd
        simp only [quadA, h3, ↓reduceIte, hk_eq]
        push_cast
        have h2z : (2 : ZMod 2) = 0 := rfl
        rw [h2z]; ring
      have hb2 : (quadB n : ZMod 2) = 1 := by simp [quadB, h3]
      have hnoroot : ∀ r : ZMod 2, r ^ 2 ≠ (quadA n : ZMod 2) + (quadB n : ZMod 2) * r := by
        rw [ha2, hb2]; decide
      have hne_top : Ideal.span ({((2 : ℕ) : QuadRing n)} : Set (QuadRing n)) ≠ ⊤ := by
        intro h; have := congrArg Ideal.absNorm h
        rw [absNorm_span_natCast_quadRing, Ideal.absNorm_top] at this; norm_num at this
      have hmax : (Ideal.span ({((2 : ℕ) : QuadRing n)} : Set (QuadRing n))).IsMaximal := by
        obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne_top
        have h2M : ((2 : ℕ) : QuadRing n) ∈ M := hle (Ideal.subset_span rfl)
        rcases maximal_over_prime_cases Nat.prime_two hM h2M with rfl | ⟨r, hr, _⟩
        · exact hM
        · exact absurd hr (hnoroot r)
      refine ⟨hk, hmax, absNorm_span_natCast_quadRing 2, ?_⟩
      intro Q hQ h2Q
      rcases maximal_over_prime_cases Nat.prime_two hQ h2Q with h | ⟨r, hr, _⟩
      · exact h
      · exact absurd hr (hnoroot r)
  · -- Odd prime p
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h; have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by norm_num) this; have := hp.two_le; omega
    have hdiscr_mod : ((quadB n : ZMod p) ^ 2 + 4 * (quadA n : ZMod p)) =
        -(quadDisc n : ZMod p) := by
      have h := discr_quadRing hnFact.out
      unfold QuadraticAlgebra.discr at h
      have hcast := congrArg (Int.cast : ℤ → ZMod p) h
      simpa using hcast
    have hroot_iff : ∀ r : ZMod p,
        r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r ↔
        (2 * r - (quadB n : ZMod p)) ^ 2 = -(quadDisc n : ZMod p) := by
      intro r
      rw [← hdiscr_mod]
      constructor
      · intro h; linear_combination 4 * h
      · intro h
        have h4 : (4 : ZMod p) * (r ^ 2 - ((quadA n : ZMod p) + (quadB n : ZMod p) * r)) = 0 := by
          linear_combination h
        have h4ne : (4 : ZMod p) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
        exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4ne)
    rw [kron_prime_odd _ hp hp2, ← jacobiSym.legendreSym.to_jacobiSym]
    by_cases hD0 : ((-(quadDisc n : ℤ) : ℤ) : ZMod p) = 0
    · -- Ramified: legendreSym = 0
      left
      have hD0' : -(quadDisc n : ZMod p) = 0 := by simpa using hD0
      have h0 : legendreSym p (-(quadDisc n : ℤ)) = 0 := (legendreSym.eq_zero_iff p _).mpr hD0
      obtain ⟨r, hr_def⟩ : ∃ r : ZMod p, r = (quadB n : ZMod p) * (2 : ZMod p)⁻¹ := ⟨_, rfl⟩
      have h2r_sub : 2 * r - (quadB n : ZMod p) = 0 := by
        rw [hr_def, mul_left_comm, mul_inv_cancel₀ h2ne, mul_one, sub_self]
      have hr : r ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r := by
        rw [hroot_iff, hD0', h2r_sub, zero_pow two_ne_zero]
      have h2r : r + r = (quadB n : ZMod p) := by linear_combination h2r_sub
      have hrr : r * r = -(quadA n : ZMod p) := by
        linear_combination -hr + r * h2r
      refine ⟨h0, idealOfRoot p r, idealOfRoot_isMaximal hp r hr, absNorm_idealOfRoot hp r hr,
        ?_, ?_, ?_⟩
      · rw [sq]; exact idealOfRoot_mul_eq_span hp hr hr h2r hrr
      · exact starIdeal_idealOfRoot hp hr hr h2r
      · intro Q hQ hpQ
        rcases maximal_over_prime_cases hp hQ hpQ with rfl | ⟨r', hr', rfl⟩
        · exfalso
          have hle : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ≤ idealOfRoot p r :=
            (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _))
          have heq := hQ.eq_of_le (idealOfRoot_isMaximal hp r hr).ne_top hle
          have := congrArg Ideal.absNorm heq
          rw [absNorm_span_natCast_quadRing, absNorm_idealOfRoot hp r hr] at this
          have := hp.one_lt; nlinarith
        · rw [hroot_iff, hD0'] at hr'
          have h2r' : 2 * r' - (quadB n : ZMod p) = 0 := sq_eq_zero_iff.mp hr'
          have hr_eq : r' = r := by
            have : (2 : ZMod p) * (r' - r) = 0 := by linear_combination h2r' - h2r_sub
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
          subst hr_eq; rfl
    · rcases legendreSym.eq_one_or_neg_one p hD0 with h1 | hm1
      · -- Split: legendreSym = 1
        right; left
        obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff p hD0).mp h1
        have hs_sq : s ^ 2 = -(quadDisc n : ZMod p) := by
          rw [sq]; simpa using hs.symm
        have hs_ne0 : s ≠ 0 := by
          intro h; rw [h, zero_pow two_ne_zero] at hs_sq
          exact hD0 (by simpa using hs_sq.symm)
        obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ZMod p, r₁ = ((quadB n : ZMod p) + s) * (2 : ZMod p)⁻¹ :=
          ⟨_, rfl⟩
        obtain ⟨r₂, hr₂_def⟩ : ∃ r₂ : ZMod p, r₂ = ((quadB n : ZMod p) - s) * (2 : ZMod p)⁻¹ :=
          ⟨_, rfl⟩
        have h2r₁ : 2 * r₁ - (quadB n : ZMod p) = s := by
          rw [hr₁_def, mul_left_comm, mul_inv_cancel₀ h2ne, mul_one]; ring
        have h2r₂ : 2 * r₂ - (quadB n : ZMod p) = -s := by
          rw [hr₂_def, mul_left_comm, mul_inv_cancel₀ h2ne, mul_one]; ring
        have hr₁ : r₁ ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r₁ := by
          rw [hroot_iff, h2r₁, hs_sq]
        have hr₂ : r₂ ^ 2 = (quadA n : ZMod p) + (quadB n : ZMod p) * r₂ := by
          rw [hroot_iff, h2r₂, neg_sq, hs_sq]
        have hrne : r₁ ≠ r₂ := by
          intro heq
          have : 2 * r₁ - (quadB n : ZMod p) = 2 * r₂ - (quadB n : ZMod p) := by rw [heq]
          rw [h2r₁, h2r₂] at this
          have : (2 : ZMod p) * s = 0 := by linear_combination this
          exact hs_ne0 ((mul_eq_zero.mp this).resolve_left h2ne)
        have hsum : r₁ + r₂ = (quadB n : ZMod p) := by
          have : (2 : ZMod p) * (r₁ + r₂ - (quadB n : ZMod p)) = 0 := by
            linear_combination h2r₁ + h2r₂
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
        have hprod : r₁ * r₂ = -(quadA n : ZMod p) := by
          have h4 : (4 : ZMod p) * (r₁ * r₂ + (quadA n : ZMod p)) = 0 := by
            have : (2 * r₁ - (quadB n : ZMod p)) * (2 * r₂ - (quadB n : ZMod p)) = -s ^ 2 := by
              rw [h2r₁, h2r₂]; ring
            rw [hs_sq, ← hdiscr_mod] at this
            linear_combination this + 2 * (quadB n : ZMod p) * hsum
          have h4ne : (4 : ZMod p) ≠ 0 := by
            rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h4).resolve_left h4ne)
        refine ⟨h1, idealOfRoot p r₁, idealOfRoot p r₂, idealOfRoot_ne_of_ne hp hr₁ hrne,
          idealOfRoot_isMaximal hp r₁ hr₁, idealOfRoot_isMaximal hp r₂ hr₂,
          absNorm_idealOfRoot hp r₁ hr₁, absNorm_idealOfRoot hp r₂ hr₂,
          idealOfRoot_mul_eq_span hp hr₁ hr₂ hsum hprod,
          starIdeal_idealOfRoot hp hr₁ hr₂ hsum, ?_⟩
        intro Q hQ hpQ
        rcases maximal_over_prime_cases hp hQ hpQ with rfl | ⟨r', hr', rfl⟩
        · exfalso
          have hle : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ≤ idealOfRoot p r₁ :=
            (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _))
          have heq := hQ.eq_of_le (idealOfRoot_isMaximal hp r₁ hr₁).ne_top hle
          have := congrArg Ideal.absNorm heq
          rw [absNorm_span_natCast_quadRing, absNorm_idealOfRoot hp r₁ hr₁] at this
          have := hp.one_lt; nlinarith
        · rw [hroot_iff, ← hs_sq] at hr'
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr' with hpos | hneg
          · left
            have : r' = r₁ := by
              have : (2 : ZMod p) * (r' - r₁) = 0 := by linear_combination hpos - h2r₁
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
            rw [this]
          · right
            have : r' = r₂ := by
              have : (2 : ZMod p) * (r' - r₂) = 0 := by linear_combination hneg - h2r₂
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
            rw [this]
      · -- Inert: legendreSym = -1
        right; right
        have hnoroot : ∀ r : ZMod p, r ^ 2 ≠ (quadA n : ZMod p) + (quadB n : ZMod p) * r := by
          intro r hr
          rw [hroot_iff] at hr
          have hsq : IsSquare ((-(quadDisc n : ℤ) : ℤ) : ZMod p) :=
            ⟨2 * r - (quadB n : ZMod p), by rw [← sq]; simpa using hr.symm⟩
          have h1' := (legendreSym.eq_one_iff p hD0).mpr hsq
          omega
        have hne_top : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ≠ ⊤ := by
          intro h; have := congrArg Ideal.absNorm h
          rw [absNorm_span_natCast_quadRing, Ideal.absNorm_top] at this
          have := hp.one_lt; nlinarith
        have hmax : (Ideal.span ({(p : QuadRing n)} : Set (QuadRing n))).IsMaximal := by
          obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne_top
          have hpM : (p : QuadRing n) ∈ M := hle (Ideal.subset_span rfl)
          rcases maximal_over_prime_cases hp hM hpM with rfl | ⟨r, hr, _⟩
          · exact hM
          · exact absurd hr (hnoroot r)
        refine ⟨hm1, hmax, absNorm_span_natCast_quadRing p, ?_⟩
        intro Q hQ hpQ
        rcases maximal_over_prime_cases hp hQ hpQ with h | ⟨r, hr, _⟩
        · exact h
        · exact absurd hr (hnoroot r)

/-- For every nonzero ideal `I` of `QuadRing n`, `I * starIdeal I = Ideal.span {absNorm I}`. -/
theorem mul_starIdeal (I : Ideal (QuadRing n)) (hI : I ≠ ⊥) :
    I * starIdeal I = Ideal.span ({(Ideal.absNorm I : QuadRing n)} : Set (QuadRing n)) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ u hu =>
    have htop : u = ⊤ := Ideal.isUnit_iff.mp hu
    rw [htop, starIdeal_top, Ideal.mul_top, Ideal.absNorm_top, Nat.cast_one, Ideal.span_singleton_one]
  | h₃ J P hJ hP ih =>
    have hP_ne : P ≠ ⊥ := hP.ne_zero
    have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hP
    have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne
    have hJ_ne : J ≠ ⊥ := hJ
    obtain ⟨p, k, _, hpP, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hP_star : P * starIdeal P =
        Ideal.span ({(Ideal.absNorm P : QuadRing n)} : Set (QuadRing n)) := by
      rcases prime_splitting_quadRing (n := n) hp with
        ⟨_, P₀, _, hnorm0, hsq0, hst0, huniq⟩ |
        ⟨_, P₁, P₂, _, _, _, hnorm1, hnorm2, hmul, hst1, huniq⟩ |
        ⟨_, _, hnormp, huniq⟩
      · have heq := huniq P hP_max hpP
        subst heq; rw [hst0, ← sq, hsq0, hnorm0]
      · have hst2 : starIdeal P₂ = P₁ := by rw [← hst1, starIdeal_starIdeal]
        rcases huniq P hP_max hpP with rfl | rfl
        · rw [hst1, hmul, hnorm1]
        · rw [hst2, mul_comm, hmul, hnorm2]
      · have heq := huniq P hP_max hpP
        subst heq
        rw [starIdeal_span_natCast, Ideal.span_singleton_mul_span_singleton, hnormp,
          Nat.cast_pow, sq]
    rw [starIdeal_mul, show (P * J) * (starIdeal P * starIdeal J) =
        (P * starIdeal P) * (J * starIdeal J) by ring,
      hP_star, ih hJ_ne, Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]

/-- The unique ramified prime ideal above any prime `p ∣ quadDisc n`. -/
noncomputable def ramPrimeD (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ quadDisc n) : Ideal (QuadRing n) := by
  have hk0 : kron (-(quadDisc n : ℤ)) p = 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      rw [kron_two]; unfold kronTwo
      have : (-(quadDisc n : ℤ)) % 2 = 0 := by
        obtain ⟨k, hk⟩ := hpdvd; omega
      simp [this]
    · have : Fact p.Prime := ⟨hp⟩
      rw [kron_prime_odd _ hp hp2, ← jacobiSym.legendreSym.to_jacobiSym,
        legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hpdvd)
  exact Classical.choose ((prime_splitting_quadRing (n := n) hp).resolve_right (by
    rintro (⟨h1, _⟩ | ⟨hm1, _⟩) <;> omega)).2

lemma ramPrimeD_spec {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ quadDisc n) :
    (ramPrimeD (n := n) p hp hpdvd).IsMaximal ∧
    Ideal.absNorm (ramPrimeD (n := n) p hp hpdvd) = p ∧
    (ramPrimeD (n := n) p hp hpdvd) ^ 2 = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ∧
    starIdeal (ramPrimeD (n := n) p hp hpdvd) = ramPrimeD (n := n) p hp hpdvd ∧
    ∀ Q : Ideal (QuadRing n), Q.IsMaximal → (p : QuadRing n) ∈ Q →
      Q = ramPrimeD (n := n) p hp hpdvd := by
  have hk0 : kron (-(quadDisc n : ℤ)) p = 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      rw [kron_two]; unfold kronTwo
      have : (-(quadDisc n : ℤ)) % 2 = 0 := by obtain ⟨k, hk⟩ := hpdvd; omega
      simp [this]
    · have : Fact p.Prime := ⟨hp⟩
      rw [kron_prime_odd _ hp hp2, ← jacobiSym.legendreSym.to_jacobiSym,
        legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hpdvd)
  exact Classical.choose_spec ((prime_splitting_quadRing (n := n) hp).resolve_right (by
    rintro (⟨h1, _⟩ | ⟨hm1, _⟩) <;> omega)).2

lemma oddPart_dvd_quadDisc : oddPart n ∣ quadDisc n := by
  have h1 : oddPart n ∣ n := oddPart_dvd_n hnFact.out
  have h2 : n ∣ quadDisc n := by unfold quadDisc; split_ifs; exact dvd_rfl; exact dvd_mul_left n 4
  exact h1.trans h2

/-- The unique ramified prime ideal above an odd prime `p ∣ oddPart n`. -/
noncomputable def ramPrime (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ oddPart n) : Ideal (QuadRing n) :=
  ramPrimeD (n := n) p hp (hpdvd.trans oddPart_dvd_quadDisc)

lemma ramPrime_spec {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ oddPart n) :
    (ramPrime (n := n) p hp hpdvd).IsMaximal ∧
    Ideal.absNorm (ramPrime (n := n) p hp hpdvd) = p ∧
    (ramPrime (n := n) p hp hpdvd) ^ 2 = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ∧
    starIdeal (ramPrime (n := n) p hp hpdvd) = ramPrime (n := n) p hp hpdvd ∧
    ∀ Q : Ideal (QuadRing n), Q.IsMaximal → (p : QuadRing n) ∈ Q →
      Q = ramPrime (n := n) p hp hpdvd :=
  ramPrimeD_spec hp (hpdvd.trans oddPart_dvd_quadDisc)

/-- Product `𝔇_odd` of all odd ramified prime ideals of `QuadRing n` (norm `oddPart n`). -/
noncomputable def ramOddIdeal : Ideal (QuadRing n) :=
  ∏ p ∈ (oddPart n).primeFactors.attach,
    ramPrime (n := n) p.1 (Nat.prime_of_mem_primeFactors p.2) (Nat.dvd_of_mem_primeFactors p.2)

lemma absNorm_ramOddIdeal : Ideal.absNorm (ramOddIdeal (n := n)) = oddPart n := by
  unfold ramOddIdeal
  rw [map_prod]
  have h1 : ∀ x : {p // p ∈ (oddPart n).primeFactors},
      Ideal.absNorm (ramPrime (n := n) x.1 (Nat.prime_of_mem_primeFactors x.2)
        (Nat.dvd_of_mem_primeFactors x.2)) = x.1 := fun x => (ramPrime_spec _ _).2.1
  simp_rw [h1]
  rw [Finset.prod_attach (oddPart n).primeFactors (fun p => p)]
  exact Nat.prod_primeFactors_of_squarefree (oddPart_squarefree hnFact.out)

lemma ramOddIdeal_sq :
    (ramOddIdeal (n := n)) ^ 2 = Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n)) := by
  unfold ramOddIdeal
  rw [← Finset.prod_pow]
  have h1 : ∀ x : {p // p ∈ (oddPart n).primeFactors},
      (ramPrime (n := n) x.1 (Nat.prime_of_mem_primeFactors x.2)
        (Nat.dvd_of_mem_primeFactors x.2)) ^ 2 =
        Ideal.span ({(x.1 : QuadRing n)} : Set (QuadRing n)) := fun x => (ramPrime_spec _ _).2.2.1
  simp_rw [h1]
  rw [Finset.prod_attach (oddPart n).primeFactors (fun p => Ideal.span ({(p : QuadRing n)} : Set _))]
  have hprod : ∀ s : Finset ℕ,
      ∏ p ∈ s, Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) =
        Ideal.span ({((∏ p ∈ s, p : ℕ) : QuadRing n)} : Set (QuadRing n)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ih, Ideal.span_singleton_mul_span_singleton,
        Nat.cast_mul]
  rw [hprod, Nat.prod_primeFactors_of_squarefree (oddPart_squarefree hnFact.out)]

lemma ramOddIdeal_ne_bot : ramOddIdeal (n := n) ≠ ⊥ := by
  intro h
  have := congrArg Ideal.absNorm h
  rw [absNorm_ramOddIdeal, Ideal.absNorm_bot] at this
  exact (oddPart_pos hnFact.out).ne' this

private lemma le_ramOddIdeal_of_forall_ramPrime {J : Ideal (QuadRing n)}
    (hJ : ∀ p (hp : p.Prime) (hdvd : p ∣ oddPart n), J ≤ ramPrime (n := n) p hp hdvd) :
    J ≤ ramOddIdeal (n := n) := by
  unfold ramOddIdeal
  suffices ∀ s : Finset {p // p ∈ (oddPart n).primeFactors},
      J ≤ ∏ p ∈ s, ramPrime (n := n) p.1 (Nat.prime_of_mem_primeFactors p.2)
        (Nat.dvd_of_mem_primeFactors p.2) from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have h1 : J ≤ ramPrime (n := n) a.1 (Nat.prime_of_mem_primeFactors a.2)
        (Nat.dvd_of_mem_primeFactors a.2) :=
      hJ a.1 (Nat.prime_of_mem_primeFactors a.2) (Nat.dvd_of_mem_primeFactors a.2)
    let Pa := ramPrime (n := n) a.1 (Nat.prime_of_mem_primeFactors a.2) (Nat.dvd_of_mem_primeFactors a.2)
    let Ps := ∏ p ∈ s, ramPrime (n := n) p.1 (Nat.prime_of_mem_primeFactors p.2)
      (Nat.dvd_of_mem_primeFactors p.2)
    have hcop : IsCoprime Pa Ps := by
      rw [Ideal.isCoprime_iff_sup_eq]
      have ha_prime : a.1.Prime := Nat.prime_of_mem_primeFactors a.2
      have hna : Ideal.absNorm Pa = a.1 := (ramPrime_spec _ _).2.1
      have hns : Ideal.absNorm Ps = ∏ p ∈ s, p.1 := by
        dsimp only [Ps]; rw [map_prod]
        exact Finset.prod_congr rfl fun p _ => (ramPrime_spec _ _).2.1
      have hcop_nat : a.1.Coprime (∏ p ∈ s, p.1) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
        have hne : a.1 ≠ p.1 := fun h => ha (by convert hp; exact Subtype.ext h)
        exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
      have hd1 : Ideal.absNorm (Pa ⊔ Ps) ∣ a.1 := hna ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_left
      have hd2 : Ideal.absNorm (Pa ⊔ Ps) ∣ ∏ p ∈ s, p.1 :=
        hns ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_right
      exact Ideal.absNorm_eq_one_iff.mp (Nat.dvd_one.mp (hcop_nat.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    change J ≤ Pa * Ps
    rw [Ideal.mul_eq_inf_of_isCoprime hcop]
    exact le_inf h1 ih

/-- Explicit generators of `ramOddIdeal n`. -/
lemma ramOddIdeal_eq_explicit :
    ramOddIdeal (n := n) =
      if n % 8 = 3 then Ideal.span ({2 * QuadraticAlgebra.omega - 1} : Set (QuadRing n))
      else Ideal.span ({(oddPart n : QuadRing n), QuadraticAlgebra.omega} : Set (QuadRing n)) := by
  split_ifs with h3
  · have hodd : oddPart n = n := by simp [oddPart]; omega
    have h2w : (2 * QuadraticAlgebra.omega - 1 : QuadRing n) = ⟨-1, 2⟩ := by
      have h2 : (2 : QuadRing n) = ((2 : ℕ) : QuadRing n) := by norm_num
      have h1 : (1 : QuadRing n) = ((1 : ℕ) : QuadRing n) := by norm_num
      rw [h2, h1]
      ext
      · rw [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast]
        simp only [QuadraticAlgebra.omega]; ring
      · rw [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_natCast]
        simp only [QuadraticAlgebra.omega]; ring
    have hsq : (2 * QuadraticAlgebra.omega - 1 : QuadRing n) *
        (2 * QuadraticAlgebra.omega - 1) = -(n : QuadRing n) := by
      rw [h2w]
      ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]
        dsimp only; simp only [quadA, h3, ↓reduceIte]; omega
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_natCast]
        dsimp only; simp only [quadB, h3, ↓reduceIte]; omega
    have hle : Ideal.span ({2 * QuadraticAlgebra.omega - 1} : Set (QuadRing n)) ≤
        ramOddIdeal (n := n) := by
      refine le_ramOddIdeal_of_forall_ramPrime fun p hp hdvd => ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have hPmax := (ramPrime_spec (n := n) hp hdvd).1
      have hPsq := (ramPrime_spec (n := n) hp hdvd).2.2.1
      have hp_mem : (p : QuadRing n) ∈ ramPrime (n := n) p hp hdvd := by
        have hle' : (ramPrime (n := n) p hp hdvd) ^ 2 ≤ ramPrime (n := n) p hp hdvd := by
          rw [sq]; exact Ideal.mul_le_left
        rw [hPsq] at hle'
        exact hle' (Ideal.subset_span rfl)
      have hpn : p ∣ n := hodd ▸ hdvd
      obtain ⟨k, hk⟩ := hpn
      have hn_cast : (n : QuadRing n) = (p : QuadRing n) * (k : QuadRing n) := by
        exact_mod_cast hk
      have hmem2 : (2 * QuadraticAlgebra.omega - 1 : QuadRing n) *
          (2 * QuadraticAlgebra.omega - 1) ∈ ramPrime (n := n) p hp hdvd := by
        rw [hsq, hn_cast]
        exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hp_mem)
      exact (hPmax.isPrime.mem_or_mem hmem2).elim id id
    have hnorm : Ideal.absNorm (Ideal.span ({2 * QuadraticAlgebra.omega - 1} : Set (QuadRing n))) =
        oddPart n := by
      rw [absNorm_span_singleton_quadRing, h2w, quadRing_norm_eq]
      simp only [quadA, quadB, h3, ↓reduceIte]
      have hval : (-1 : ℤ) ^ 2 + 1 * (-1) * 2 - -(((n : ℤ) + 1) / 4) * 2 ^ 2 = (n : ℤ) := by omega
      rw [hval, hodd]
      exact Int.natAbs_natCast n
    exact (eq_of_le_of_absNorm_eq hle ramOddIdeal_ne_bot (by rw [hnorm, absNorm_ramOddIdeal])).symm
  · let J : Ideal (QuadRing n) := Ideal.span {(oddPart n : QuadRing n), QuadraticAlgebra.omega}
    have hdvd_n : oddPart n ∣ n := oddPart_dvd_n hnFact.out
    have hJle : J ≤ ramOddIdeal (n := n) := by
      refine le_ramOddIdeal_of_forall_ramPrime fun p hp hdvd => ?_
      rw [Ideal.span_le]
      intro x hx
      have hPmax := (ramPrime_spec (n := n) hp hdvd).1
      have hPsq := (ramPrime_spec (n := n) hp hdvd).2.2.1
      have hp_mem : (p : QuadRing n) ∈ ramPrime (n := n) p hp hdvd := by
        have hle' : (ramPrime (n := n) p hp hdvd) ^ 2 ≤ ramPrime (n := n) p hp hdvd := by
          rw [sq]; exact Ideal.mul_le_left
        rw [hPsq] at hle'
        exact hle' (Ideal.subset_span rfl)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · obtain ⟨k, hk⟩ := hdvd
        have ho_cast : (oddPart n : QuadRing n) = (p : QuadRing n) * (k : QuadRing n) := by
          exact_mod_cast hk
        rw [SetLike.mem_coe, ho_cast]
        exact Ideal.mul_mem_right _ _ hp_mem
      · have hpn : p ∣ n := hdvd.trans hdvd_n
        obtain ⟨k, hk⟩ := hpn
        have hn_cast : (n : QuadRing n) = (p : QuadRing n) * (k : QuadRing n) := by
          exact_mod_cast hk
        have hw2 : (QuadraticAlgebra.omega : QuadRing n) * QuadraticAlgebra.omega =
            -(n : QuadRing n) := by
          ext
          · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]
            simp only [QuadraticAlgebra.omega, quadA, h3, ↓reduceIte]; ring
          · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_natCast]
            simp only [QuadraticAlgebra.omega, quadB, h3, ↓reduceIte]; ring
        have hmem2 : (QuadraticAlgebra.omega : QuadRing n) * QuadraticAlgebra.omega ∈
            ramPrime (n := n) p hp hdvd := by
          rw [hw2, hn_cast]
          exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hp_mem)
        exact (hPmax.isPrime.mem_or_mem hmem2).elim id id
    have : NeZero (oddPart n) := ⟨(oddPart_pos hnFact.out).ne'⟩
    let φ : QuadRing n →+* ZMod (oddPart n) :=
      { toFun := fun x => (x.re : ZMod (oddPart n))
        map_one' := by change ((1 : ℤ) : ZMod (oddPart n)) = 1; simp
        map_mul' := fun x y => by
          simp only [QuadraticAlgebra.re_mul, quadA, h3, ↓reduceIte, Int.cast_add, Int.cast_mul,
            Int.cast_neg, Int.cast_natCast]
          have hn0 : (n : ZMod (oddPart n)) = 0 :=
            (ZMod.natCast_eq_zero_iff n (oddPart n)).mpr hdvd_n
          rw [hn0]; ring
        map_zero' := by simp
        map_add' := fun x y => by simp }
    have hφ_surj : Function.Surjective φ := fun c => ⟨⟨(c.val : ℤ), 0⟩, by simp [φ]⟩
    have hker_eq : RingHom.ker φ = J := by
      apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re (oddPart n)).mp hx
        have hx_eq : x = (q : QuadRing n) * (oddPart n : QuadRing n) +
            (x.im : QuadRing n) * QuadraticAlgebra.omega := by
          ext
          · simp [QuadraticAlgebra.omega]; linarith
          · simp [QuadraticAlgebra.omega]
        rw [hx_eq]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · simp [φ]
        · simp [φ, QuadraticAlgebra.omega]
    have hJ_norm : Ideal.absNorm J = oddPart n := by
      rw [← hker_eq, quad_absNorm_eq_card,
        Nat.card_congr (RingHom.quotientKerEquivOfSurjective hφ_surj).toEquiv, Nat.card_zmod]
    exact (eq_of_le_of_absNorm_eq hJle ramOddIdeal_ne_bot
      (by rw [hJ_norm, absNorm_ramOddIdeal])).symm

end PrimeSplitting

/-! ### Section 4: Exact Ideal Norm Counting `#{I : absNorm I = m} = R_1(m)` -/

section IdealNormCount

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

/-- Number of ideals of `QuadRing n` with absolute norm equal to `m`. -/
noncomputable def idealCount (m : ℕ) : ℕ :=
  Set.ncard { I : Ideal (QuadRing n) | Ideal.absNorm I = m }

private lemma idealCount_one : idealCount (n := n) 1 = 1 := by
  have hset : { I : Ideal (QuadRing n) | Ideal.absNorm I = 1 } = {⊤} := by
    ext I; simp [Ideal.absNorm_eq_one_iff]
  unfold idealCount
  rw [hset, Set.ncard_singleton]

/-- Multiplicativity of `idealCount` on coprime integers via unique ideal factorization. -/
private lemma idealCount_mul_coprime {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (hcop : a.Coprime b) :
    idealCount (n := n) (a * b) = idealCount (n := n) a * idealCount (n := n) b := by
  let Sa := { I : Ideal (QuadRing n) | Ideal.absNorm I = a }
  let Sb := { I : Ideal (QuadRing n) | Ideal.absNorm I = b }
  let Sab := { I : Ideal (QuadRing n) | Ideal.absNorm I = a * b }
  have hfa : Sa.Finite := Ideal.finite_setOfPred_absNorm_eq a
  have hfb : Sb.Finite := Ideal.finite_setOfPred_absNorm_eq b
  change Sab.ncard = Sa.ncard * Sb.ncard
  rw [← Set.ncard_prod]
  symm
  refine Set.ncard_congr (fun (p : Ideal (QuadRing n) × Ideal (QuadRing n)) _ => p.1 * p.2)
    ?_ ?_ ?_
  · rintro ⟨I, J⟩ ⟨hI, hJ⟩
    change Ideal.absNorm (I * J) = a * b
    rw [map_mul, hI, hJ]
  · rintro ⟨I₁, J₁⟩ ⟨I₂, J₂⟩ ⟨hI₁, hJ₁⟩ ⟨hI₂, hJ₂⟩ hmul
    dsimp only [Sa, Sb, Set.mem_ofPred_eq] at hI₁ hJ₁ hI₂ hJ₂
    have hcop_IJ : ∀ I J : Ideal (QuadRing n), Ideal.absNorm I = a → Ideal.absNorm J = b →
        IsCoprime I J := by
      intro I J hIa hJb
      rw [Ideal.isCoprime_iff_sup_eq]
      have hd1 : Ideal.absNorm (I ⊔ J) ∣ a := hIa ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_left
      have hd2 : Ideal.absNorm (I ⊔ J) ∣ b := hJb ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_right
      have h1 : Ideal.absNorm (I ⊔ J) = 1 :=
        Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
      exact Ideal.absNorm_eq_one_iff.mp h1
    have hdvd1 : I₁ ∣ I₂ := (hcop_IJ I₁ J₂ hI₁ hJ₂).dvd_of_dvd_mul_right ⟨J₁, hmul.symm⟩
    have hdvd2 : I₂ ∣ I₁ := (hcop_IJ I₂ J₁ hI₂ hJ₁).dvd_of_dvd_mul_right ⟨J₂, hmul⟩
    have hIeq : I₁ = I₂ := le_antisymm (Ideal.dvd_iff_le.mp hdvd2) (Ideal.dvd_iff_le.mp hdvd1)
    subst hIeq
    have hI_ne : I₁ ≠ ⊥ := by
      intro h; rw [h, Ideal.absNorm_bot] at hI₁; omega
    have hJeq : J₁ = J₂ := mul_left_cancel₀ hI_ne hmul
    exact Prod.ext rfl hJeq
  · intro K hK
    let I := K ⊔ Ideal.span ({(a : QuadRing n)} : Set (QuadRing n))
    let J := K ⊔ Ideal.span ({(b : QuadRing n)} : Set (QuadRing n))
    have hcop_ab : Ideal.span ({(a : QuadRing n)} : Set (QuadRing n)) ⊔
        Ideal.span ({(b : QuadRing n)} : Set (QuadRing n)) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
        have := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one] at this; exact_mod_cast this
      have h1 : (1 : QuadRing n) = (Nat.gcdA a b : QuadRing n) * (a : QuadRing n) +
          (Nat.gcdB a b : QuadRing n) * (b : QuadRing n) := by
        have := congrArg (Int.cast : ℤ → QuadRing n) hbez
        push_cast at this; linear_combination this
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    have hcop_IJ : IsCoprime I J := by
      rw [Ideal.isCoprime_iff_sup_eq]
      exact top_unique (hcop_ab ▸ sup_le_sup le_sup_right le_sup_right)
    have hK_mem : ((a * b : ℕ) : QuadRing n) ∈ K := by
      rw [← hK]; exact Ideal.absNorm_mem K
    have hK_eq_mul : K = I * J := by
      have hle1 : K ≤ I ⊓ J := le_inf le_sup_left le_sup_left
      rw [← Ideal.mul_eq_inf_of_isCoprime hcop_IJ] at hle1
      have hle2 : I * J ≤ K := by
        dsimp only [I, J]
        rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup]
        refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
          (sup_le Ideal.mul_le_right ?_)
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
        exact_mod_cast hK_mem
      exact le_antisymm hle1 hle2
    have hIa_dvd : Ideal.absNorm I ∣ a ^ 2 := by
      rw [← absNorm_span_natCast_quadRing (n := n) a]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have hJb_dvd : Ideal.absNorm J ∣ b ^ 2 := by
      rw [← absNorm_span_natCast_quadRing (n := n) b]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have hprod_eq : Ideal.absNorm I * Ideal.absNorm J = a * b := by
      rw [← map_mul, ← hK_eq_mul, hK]
    have hcop_Ia_b : (Ideal.absNorm I).Coprime b :=
      (hcop.pow_left 2).coprime_dvd_left hIa_dvd
    have hcop_Jb_a : (Ideal.absNorm J).Coprime a :=
      (hcop.symm.pow_left 2).coprime_dvd_left hJb_dvd
    have hIa_eq : Ideal.absNorm I = a := by
      have hd1 : Ideal.absNorm I ∣ a :=
        hcop_Ia_b.dvd_of_dvd_mul_right ⟨Ideal.absNorm J, hprod_eq.symm⟩
      have hd2 : a ∣ Ideal.absNorm I :=
        hcop_Jb_a.symm.dvd_of_dvd_mul_right ⟨b, hprod_eq⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hJb_eq : Ideal.absNorm J = b := by
      rw [hIa_eq] at hprod_eq; exact Nat.eq_of_mul_eq_mul_left ha hprod_eq
    exact ⟨(I, J), ⟨hIa_eq, hJb_eq⟩, hK_eq_mul.symm⟩

/-- Every ideal whose norm is a power of `p` is a power of the unique prime `P` above `p`. -/
private lemma ideal_eq_pow_of_only_prime {p : ℕ} (hp : p.Prime)
    {P : Ideal (QuadRing n)}
    (hPuniq : ∀ Q : Ideal (QuadRing n), Q.IsMaximal → (p : QuadRing n) ∈ Q → Q = P)
    {I : Ideal (QuadRing n)} (hI : ∃ k : ℕ, Ideal.absNorm I = p ^ k) :
    ∃ m : ℕ, I = P ^ m := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    obtain ⟨k, hk⟩ := hI
    rw [Ideal.zero_eq_bot, Ideal.absNorm_bot] at hk
    exact absurd hk.symm (pow_ne_zero k hp.ne_zero)
  | h₂ u hu => exact ⟨0, by rw [pow_zero, Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp hu⟩
  | h₃ J Q hJ hQ ih =>
    obtain ⟨k, hk⟩ := hI
    rw [map_mul] at hk
    have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
    have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ.ne_zero
    obtain ⟨q, e, he, hqQ, hq, hqnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
    have hqdvd : q ^ e ∣ p ^ k := hqnorm ▸ hk ▸ dvd_mul_right _ _
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow ((dvd_pow_self q he.ne').trans hqdvd))
    have hQP : Q = P := hPuniq Q hQ_max (hqp ▸ hqQ)
    have hJnorm : ∃ k', Ideal.absNorm J = p ^ k' := by
      rw [hqnorm, hqp] at hk
      have he_le : e ≤ k := by
        by_contra hlt
        push Not at hlt
        have hltp : p ^ k < p ^ e := Nat.pow_lt_pow_right hp.one_lt hlt
        have hJpos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
        have hle : p ^ e ≤ p ^ e * Ideal.absNorm J := Nat.le_mul_of_pos_right _ hJpos
        omega
      refine ⟨k - e, ?_⟩
      have hmul : p ^ e * Ideal.absNorm J = p ^ e * p ^ (k - e) := by
        rw [← pow_add, Nat.add_sub_of_le he_le, hk]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hmul
    obtain ⟨m, rfl⟩ := ih hJnorm
    exact ⟨m + 1, by rw [hQP, pow_succ']⟩

/-- Every ideal whose norm is a power of a split prime `p` equals `P₁^a * P₂^b`. -/
private lemma ideal_eq_mul_pow_of_two_primes {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : Ideal (QuadRing n)}
    (hPuniq : ∀ Q : Ideal (QuadRing n), Q.IsMaximal → (p : QuadRing n) ∈ Q → Q = P₁ ∨ Q = P₂)
    {I : Ideal (QuadRing n)} (hI : ∃ k : ℕ, Ideal.absNorm I = p ^ k) :
    ∃ a b : ℕ, I = P₁ ^ a * P₂ ^ b := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    obtain ⟨k, hk⟩ := hI
    rw [Ideal.zero_eq_bot, Ideal.absNorm_bot] at hk
    exact absurd hk.symm (pow_ne_zero k hp.ne_zero)
  | h₂ u hu => exact ⟨0, 0, by simp [Ideal.isUnit_iff.mp hu]⟩
  | h₃ J Q hJ hQ ih =>
    obtain ⟨k, hk⟩ := hI
    rw [map_mul] at hk
    have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
    have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ.ne_zero
    obtain ⟨q, e, he, hqQ, hq, hqnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
    have hqdvd : q ^ e ∣ p ^ k := hqnorm ▸ hk ▸ dvd_mul_right _ _
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow ((dvd_pow_self q he.ne').trans hqdvd))
    have hJnorm : ∃ k', Ideal.absNorm J = p ^ k' := by
      rw [hqnorm, hqp] at hk
      have he_le : e ≤ k := by
        by_contra hlt
        push Not at hlt
        have hltp : p ^ k < p ^ e := Nat.pow_lt_pow_right hp.one_lt hlt
        have hJpos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
        have hle : p ^ e ≤ p ^ e * Ideal.absNorm J := Nat.le_mul_of_pos_right _ hJpos
        omega
      refine ⟨k - e, ?_⟩
      have hmul : p ^ e * Ideal.absNorm J = p ^ e * p ^ (k - e) := by
        rw [← pow_add, Nat.add_sub_of_le he_le, hk]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hmul
    obtain ⟨a, b, rfl⟩ := ih hJnorm
    rcases hPuniq Q hQ_max (hqp ▸ hqQ) with rfl | rfl
    · exact ⟨a + 1, b, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨a, b + 1, by rw [pow_succ', mul_left_comm]⟩

/-- Prime-power ideal norm count matches `∑_{j=0}^k kron (-D) (p^j)`. -/
private lemma idealCount_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (idealCount (n := n) (p ^ k) : ℤ) =
      ∑ j ∈ Finset.range (k + 1), kron (-(quadDisc n : ℤ)) (p ^ j) := by
  have hsum_kron : ∑ j ∈ Finset.range (k + 1), kron (-(quadDisc n : ℤ)) (p ^ j) =
      ∑ j ∈ Finset.range (k + 1), (kron (-(quadDisc n : ℤ)) p) ^ j :=
    Finset.sum_congr rfl fun j _ => kron_pow _ hp.ne_zero j
  rw [hsum_kron]
  clear hsum_kron
  rcases prime_splitting_quadRing (n := n) hp with
    ⟨hk0, P, _, hPnorm, _, _, hPuniq⟩ |
    ⟨hk1, P₁, P₂, hne, hP1max, hP2max, hP1norm, hP2norm, _, _, hPuniq⟩ |
    ⟨hkm1, _, hnormp, hPuniq⟩
  · have hset : { I : Ideal (QuadRing n) | Ideal.absNorm I = p ^ k } = {P ^ k} := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hI
        obtain ⟨m, rfl⟩ := ideal_eq_pow_of_only_prime hp hPuniq ⟨k, hI⟩
        rw [map_pow, hPnorm] at hI
        have hmk : m = k := Nat.pow_right_injective hp.two_le hI
        rw [hmk]
      · rintro rfl; rw [map_pow, hPnorm]
    rw [idealCount, hset, Set.ncard_singleton, hk0]
    rw [Finset.sum_range_succ']
    simp
  · have hset : { I : Ideal (QuadRing n) | Ideal.absNorm I = p ^ k } =
        (fun j : ℕ => P₁ ^ j * P₂ ^ (k - j)) '' ((Finset.range (k + 1) : Set ℕ)) := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro hI
        obtain ⟨a, b, rfl⟩ := ideal_eq_mul_pow_of_two_primes hp hPuniq ⟨k, hI⟩
        rw [map_mul, map_pow, map_pow, hP1norm, hP2norm, ← pow_add] at hI
        have hab : a + b = k := Nat.pow_right_injective hp.two_le hI
        exact ⟨a, by omega, by rw [show k - a = b by omega]⟩
      · rintro ⟨j, hj, rfl⟩
        rw [map_mul, map_pow, map_pow, hP1norm, hP2norm, ← pow_add, Nat.add_sub_of_le (by omega)]
    have hinj : Set.InjOn (fun j : ℕ => P₁ ^ j * P₂ ^ (k - j)) (Finset.range (k + 1) : Set ℕ) := by
      have hne_lt : ∀ i j : ℕ, i < j → j < k + 1 → P₁ ^ i * P₂ ^ (k - i) ≠ P₁ ^ j * P₂ ^ (k - j) := by
        intro i j hlt hj heq
        have hP1ne : P₁ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int P₁
        have hP2ne : P₂ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int P₂
        have hcancel : P₂ ^ (j - i) = P₁ ^ (j - i) := by
          have h1 : P₁ ^ i * P₂ ^ (k - j) * P₂ ^ (j - i) = P₁ ^ i * P₂ ^ (k - j) * P₁ ^ (j - i) := by
            calc P₁ ^ i * P₂ ^ (k - j) * P₂ ^ (j - i)
                = P₁ ^ i * (P₂ ^ (k - j) * P₂ ^ (j - i)) := by rw [mul_assoc]
              _ = P₁ ^ i * P₂ ^ (k - i) := by rw [← pow_add, show k - j + (j - i) = k - i by omega]
              _ = P₁ ^ j * P₂ ^ (k - j) := heq
              _ = (P₁ ^ i * P₁ ^ (j - i)) * P₂ ^ (k - j) := by
                  rw [← pow_add, show i + (j - i) = j by omega]
              _ = P₁ ^ i * P₂ ^ (k - j) * P₁ ^ (j - i) := by ring
          exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hP1ne) (pow_ne_zero (k - j) hP2ne)) h1
        have hdvd : P₁ ∣ P₂ ^ (j - i) := by
          rw [hcancel]; exact dvd_pow_self P₁ (by omega)
        have hP1_dvd_P2 : P₁ ∣ P₂ :=
          (Ideal.prime_of_isPrime hP1ne hP1max.isPrime).dvd_of_dvd_pow hdvd
        have hle : P₂ ≤ P₁ := Ideal.dvd_iff_le.mp hP1_dvd_P2
        exact hne (hP2max.eq_of_le hP1max.ne_top hle).symm
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact hne_lt i j hlt hj heq
      · exact hne_lt j i hgt hi heq.symm
    rw [idealCount, hset, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range, hk1]
    simp
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hset : { I : Ideal (QuadRing n) | Ideal.absNorm I = p ^ (m + m) } =
          {(Ideal.span ({(p : QuadRing n)} : Set (QuadRing n))) ^ m} := by
        ext I
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hI
          obtain ⟨j, rfl⟩ := ideal_eq_pow_of_only_prime hp hPuniq ⟨m + m, hI⟩
          rw [map_pow, hnormp, ← pow_mul] at hI
          have hjm : 2 * j = m + m := Nat.pow_right_injective hp.two_le hI
          rw [show j = m by omega]
        · rintro rfl; rw [map_pow, hnormp, ← pow_mul, two_mul]
      rw [idealCount, hset, Set.ncard_singleton, hkm1]
      clear hset
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show m + 1 + (m + 1) + 1 = (m + m + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h1 : (-1 : ℤ) ^ (m + m + 1) = -1 := by
          rw [pow_succ, ← two_mul, pow_mul, neg_one_sq, one_pow]; ring
        have h2 : (-1 : ℤ) ^ (m + m + 1 + 1) = 1 := by
          rw [pow_succ, h1]; ring
        linarith
    · have hset : { I : Ideal (QuadRing n) | Ideal.absNorm I = p ^ (2 * m + 1) } = ∅ := by
        ext I
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hI
        obtain ⟨j, rfl⟩ := ideal_eq_pow_of_only_prime hp hPuniq ⟨2 * m + 1, hI⟩
        rw [map_pow, hnormp, ← pow_mul] at hI
        have := Nat.pow_right_injective hp.two_le hI
        omega
      rw [idealCount, hset, Set.ncard_empty, hkm1]
      clear hset
      induction m with
      | zero => simp [Finset.sum_range_succ]
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h1 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
        have h2 : (-1 : ℤ) ^ (2 * m + 1 + 1 + 1) = -1 := by
          rw [pow_succ, h1]; ring
        linarith

/-- Multiplicativity of `rDivisor D 1 m` on coprime positive integers. -/
private lemma rDivisor_one_mul_coprime (D : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    rDivisor D 1 (a * b) = rDivisor D 1 a * rDivisor D 1 b := by
  have hrew : ∀ m : ℕ, 0 < m →
      rDivisor D 1 m = ∑ d ∈ m.divisors, kron (-(D : ℤ)) d := by
    intro m hm
    unfold rDivisor
    have h1 : ∑ k ∈ m.divisors, kron 1 k * kron (-(D : ℤ) / 1) (m / k) =
        ∑ k ∈ m.divisors, kron (-(D : ℤ)) (m / k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
      rw [kron_one_left hk0, one_mul, Int.ediv_one]
    rw [h1]
    exact Finset.sum_bij (fun k _ => m / k)
      (fun k hk => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hm.ne'⟩)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        have h1' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk₁)
        have h2' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk₂)
        rw [heq] at h1'
        have hqpos : 0 < m / k₂ := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hk₂))
          (Nat.pos_of_mem_divisors hk₂)
        exact Nat.eq_of_mul_eq_mul_right hqpos (h1'.trans h2'.symm))
      (fun d hd => ⟨m / d,
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm.ne'⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm.ne'⟩)
      (fun _ _ => rfl)
  rw [hrew (a * b) (mul_pos ha hb), hrew a ha, hrew b hb, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, (mul_pos ha hb).ne'⟩
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hcop1 : u₁.Coprime v₂ := hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
    have hcop2 : u₂.Coprime v₁ := hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
    have hu1 : u₁ ∣ u₂ := hcop1.dvd_of_dvd_mul_right ⟨v₁, heq.symm⟩
    have hu2 : u₂ ∣ u₁ := hcop2.dvd_of_dvd_mul_right ⟨v₂, heq⟩
    have hu : u₁ = u₂ := Nat.dvd_antisymm hu1 hu2
    subst hu
    have hu_pos : 0 < u₁ := Nat.pos_of_dvd_of_pos hp₁.1.1 ha
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hu_pos heq)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(d.gcd a, d.gcd b), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
    · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd.1
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_product] at hp
    exact (kron_mul _ (Nat.pos_of_mem_divisors hp.1).ne' (Nat.pos_of_mem_divisors hp.2).ne').symm

/-- Exact ideal norm counting theorem: `#{I : Ideal (QuadRing n) | absNorm I = m} = rDivisor D 1 m`. -/
theorem card_ideals_absNorm_eq {m : ℕ} (hm : 0 < m) :
    (idealCount (n := n) m : ℤ) = rDivisor (quadDisc n) 1 m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm.ne'
  | one =>
    rw [idealCount_one]
    simp [rDivisor]
  | prime_pow p k hp hk =>
    rw [idealCount_prime_pow hp k]
    unfold rDivisor
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_bij (fun j _ => k - j)
      (fun j hj => by simp only [Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_range] at hj₁ hj₂; omega)
      (fun j hj => ⟨k - j, by simp only [Finset.mem_range] at hj ⊢; omega, by
        simp only [Finset.mem_range] at hj; omega⟩)
      (fun j hj => ?_)
    simp only [Finset.mem_range] at hj
    simp only [Function.Embedding.coeFn_mk, Int.ediv_one,
      kron_one_left (pow_ne_zero (k - j) hp.ne_zero), one_mul]
    rw [Nat.pow_div (by omega) hp.pos, show k - (k - j) = j by omega]
  | coprime a b ha hb hcop iha ihb =>
    rw [idealCount_mul_coprime (by omega) (by omega) hcop, Nat.cast_mul,
      iha (by omega), ihb (by omega),
      rDivisor_one_mul_coprime (quadDisc n) (by omega) (by omega) hcop]

end IdealNormCount

end Conjectures.MathEncyclopedia.TunnellConverseOdd
