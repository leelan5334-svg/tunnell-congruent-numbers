import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Data.Fintype.Option

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-- The congruent number elliptic curve `E_n : y^2 = x^3 - n^2 * x` over `ℚ`. -/
def congruentCurve (n : ℕ) : WeierstrassCurve.Affine ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -((n : ℚ) ^ 2)
  a₆ := 0

lemma congruentCurve_Δ (n : ℕ) : (congruentCurve n).Δ = 64 * (n : ℚ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, congruentCurve]
  ring

lemma congruentCurve_isElliptic {n : ℕ} (hn : n ≠ 0) : (congruentCurve n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, congruentCurve_Δ]
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  positivity

lemma congruentCurve_equation_iff (n : ℕ) (x y : ℚ) :
    (congruentCurve n).Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [congruentCurve]
  constructor <;> intro h <;> linarith

/-- Zagier formula: any rational point `(x, y)` on `E_n` with `y ≠ 0` yields a rational
right triangle of area `n`. -/
lemma exists_triangle_of_point_y_ne_zero {n : ℕ} {x y : ℚ}
    (heq : (congruentCurve n).Equation x y) (hy : y ≠ 0) :
    ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ (n : ℚ) = (2⁻¹ : ℚ) * a * b := by
  rw [congruentCurve_equation_iff] at heq
  refine ⟨(x ^ 2 - (n : ℚ) ^ 2) / y, 2 * (n : ℚ) * x / y, (x ^ 2 + (n : ℚ) ^ 2) / y, ?_, ?_⟩
  · field_simp [hy]
    ring
  · field_simp [hy]
    rw [heq]
    ring

/-- Positive `ℤ`-rank of an abelian group implies it is infinite. -/
lemma infinite_of_one_le_rank {M : Type*} [AddCommGroup M]
    (h : (1 : Cardinal) ≤ Module.rank ℤ M) : Infinite M := by
  have hpos : (0 : Cardinal) < Module.rank ℤ M := lt_of_lt_of_le zero_lt_one h
  rw [Module.rank_def] at hpos
  obtain ⟨⟨s, hs⟩, hspos⟩ := exists_lt_of_lt_ciSup hpos
  have hne : Nonempty s := Cardinal.mk_ne_zero_iff.mp hspos.ne'
  obtain ⟨⟨P, hPs⟩⟩ := hne
  refine Infinite.of_injective (fun k : ℤ => k • P) ?_
  intro k₁ k₂ hk
  dsimp only at hk
  have hzero : (k₁ - k₂) • P = 0 := by
    rw [sub_smul, hk, sub_self]
  have hlin := linearIndependent_iff'.mp hs ({⟨P, hPs⟩} : Finset s) (fun _ => k₁ - k₂)
  simp only [Finset.sum_singleton] at hlin
  exact sub_eq_zero.mp (hlin hzero ⟨P, hPs⟩ (Finset.mem_singleton_self _))

/-- If the Mordell-Weil group of `E_n` has `ℤ`-rank at least 1, then `n` is a congruent number. -/
theorem exists_triangle_of_one_le_rank {n : ℕ}
    (hrank : (1 : Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point) :
    ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ (n : ℚ) = (2⁻¹ : ℚ) * a * b := by
  have hinf : Infinite (congruentCurve n).Point := infinite_of_one_le_rank hrank
  by_contra hno
  have hall : ∀ x y : ℚ, (congruentCurve n).Nonsingular x y → y = 0 := by
    intro x y hns
    by_contra hy
    exact hno (exists_triangle_of_point_y_ne_zero hns.1 hy)
  let f : (congruentCurve n).Point → Option ℚ := fun P =>
    match P with
    | .zero => none
    | .some x _ _ => some x
  have hfinj : Function.Injective f := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h => simp [f] at hPQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [f] at hPQ
      | some x₂ y₂ h₂ =>
        simp only [f, Option.some.injEq] at hPQ
        have hy₁ : y₁ = 0 := hall x₁ y₁ h₁
        have hy₂ : y₂ = 0 := hall x₂ y₂ h₂
        subst hPQ; subst hy₁; subst hy₂; rfl
  let S : Finset (Option ℚ) := {none, some 0, some (n : ℚ), some (-(n : ℚ))}
  have hrange : ∀ P : (congruentCurve n).Point, f P ∈ S := by
    intro P
    cases P with
    | zero => simp [f, S]
    | some x y h =>
      have hy : y = 0 := hall x y h
      have heq := (congruentCurve_equation_iff n x y).mp h.1
      rw [hy] at heq
      have hfac : x * (x - (n : ℚ)) * (x + (n : ℚ)) = 0 := by linear_combination -heq
      simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hfac
      rcases hfac with (hx | hx) | hx <;> simp [f, S, hx]
  have hfin : Finite (congruentCurve n).Point := by
    refine Finite.of_injective (fun P => (⟨f P, hrange P⟩ : S)) ?_
    intro P Q hPQ
    exact hfinj (congrArg Subtype.val hPQ)
  exact not_finite (congruentCurve n).Point

end Conjectures.MathEncyclopedia.TunnellConverseOdd
