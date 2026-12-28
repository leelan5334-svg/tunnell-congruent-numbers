import Conjectures.MathEncyclopedia.TunnellConverseOdd.Bridge
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice

/- A fixed hypotenuse gives a nonzero quartic in the abscissa of the
   corresponding point. This proves infinitude even after forgetting
   the signs of the sides and the order of the legs. -/

namespace TunnellFamily

open Conjectures.MathEncyclopedia.TunnellConverseOdd
open Polynomial

def hypotenuses (n : ℕ) : Set ℚ :=
  {c : ℚ | 0 < c ∧ ∃ a b : ℚ, 0 < a ∧ 0 < b ∧
    a^2 + b^2 = c^2 ∧ (n : ℚ) = 2⁻¹ * a * b}

private noncomputable def quartic (n : ℕ) (c : ℚ) : ℚ[X] :=
  (X^2 + C ((n : ℚ)^2))^2 - C (c^2) * (X^3 - C ((n : ℚ)^2) * X)

private lemma quartic_ne_zero {n : ℕ} (hn : n ≠ 0) (c : ℚ) :
    quartic n c ≠ 0 := by
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hv : (quartic n c).eval 0 = ((n : ℚ)^2)^2 := by simp [quartic]
  intro he
  rw [he, eval_zero] at hv
  exact pow_ne_zero 2 (pow_ne_zero 2 hq) hv.symm

private lemma point_hypotenuse {n : ℕ} (hn : n ≠ 0) {x y : ℚ}
    (h : y^2 = x^3 - (n : ℚ)^2 * x) (hy : y ≠ 0) :
    ∃ c ∈ hypotenuses n, (quartic n c).IsRoot x := by
  let a := (x^2 - (n : ℚ)^2) / y
  let b := 2 * (n : ℚ) * x / y
  let c := (x^2 + (n : ℚ)^2) / y
  have ht : a^2 + b^2 = c^2 := by
    dsimp [a,b,c]
    field_simp [hy]
    ring
  have ha : (n : ℚ) = 2⁻¹ * a * b := by
    dsimp [a,b]
    field_simp [hy]
    rw [h]
    ring
  have hq : (0 : ℚ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp : 0 < a*b := by linarith
  have hc : c ≠ 0 := div_ne_zero (by positivity) hy
  refine ⟨|c|, ⟨abs_pos.mpr hc, |a|, |b|, abs_pos.mpr (left_ne_zero_of_mul hp.ne'),
    abs_pos.mpr (right_ne_zero_of_mul hp.ne'), ?_, ?_⟩, ?_⟩
  · rw [sq_abs, sq_abs, sq_abs]
    exact ht
  · rw [mul_assoc, ← abs_mul, abs_of_pos hp, ← mul_assoc]
    exact ha
  · change (quartic n |c|).eval x = 0
    simp only [quartic, eval_sub, eval_pow, eval_add, eval_X, eval_C, eval_mul]
    rw [sq_abs, ← h]
    dsimp [c]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hy), sub_self]

private lemma finite_ordinates (r : ℚ) : Set.Finite {y : ℚ | y^2 = r} := by
  by_cases h : ∃ z : ℚ, z^2 = r
  · obtain ⟨z,rfl⟩ := h
    refine ((Set.finite_singleton (-z)).insert z).subset ?_
    intro y hy
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hy
  · refine Set.finite_empty.subset ?_
    intro y hy
    exact (h ⟨y,hy⟩).elim

private lemma finite_points {n : ℕ} {s : Set ℚ} (hs : s.Finite)
    (hall : ∀ x y : ℚ, (congruentCurve n).Nonsingular x y → x ∈ s) :
    Finite (congruentCurve n).Point := by
  let coords : Set (ℚ × ℚ) := {p | (congruentCurve n).Nonsingular p.1 p.2}
  let fiber (x : ℚ) := (fun y : ℚ => (x,y)) '' {y | y^2 = x^3 - (n : ℚ)^2*x}
  have hf : (⋃ x ∈ s, fiber x).Finite :=
    hs.biUnion fun x _ => (finite_ordinates _).image _
  have hcoords : coords.Finite := by
    refine hf.subset ?_
    rintro ⟨x,y⟩ hxy
    have hn : (congruentCurve n).Nonsingular x y := hxy
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hall x y hn,
      ⟨y,(congruentCurve_equation_iff n x y).mp hn.1,rfl⟩⟩⟩
  let _ : Fintype coords := hcoords.fintype
  let e : (congruentCurve n).Point → Option coords := (congruentCurve n).nonsingularPointEquiv
  have hi : Function.Injective e := (congruentCurve n).nonsingularPointEquiv.injective
  exact Finite.of_injective e hi

/-- Positive rank yields infinitely many distinct positive rational
    hypotenuses of right triangles with the prescribed area. -/
theorem infinite_hypotenuses {n : ℕ} (hn : n ≠ 0)
    (h : (1 : Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point) :
    Set.Infinite {c : ℚ | 0 < c ∧ ∃ a b : ℚ, 0 < a ∧ 0 < b ∧
      a^2 + b^2 = c^2 ∧ (n : ℚ) = 2⁻¹ * a * b} := by
  change (hypotenuses n).Infinite
  intro hf
  let rootsFor (c : ℚ) := {x : ℚ | (quartic n c).IsRoot x}
  have hroots : (⋃ c ∈ hypotenuses n, rootsFor c).Finite :=
    hf.biUnion fun c _ => finite_setOfPred_isRoot (quartic_ne_zero hn c)
  have hs := ((hroots.insert (-(n : ℚ))).insert (n : ℚ)).insert 0
  have _ : Infinite (congruentCurve n).Point := infinite_of_one_le_rank h
  have _ : Finite (congruentCurve n).Point := by
    apply finite_points hs
    intro x y hxy
    have heq := (congruentCurve_equation_iff n x y).mp hxy.1
    by_cases hy : y = 0
    · rw [hy] at heq
      have hfac : x * (x - (n : ℚ)) * (x + (n : ℚ)) = 0 := by linear_combination -heq
      simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hfac
      rcases hfac with (hx | hx) | hx <;> simp [hx]
    · obtain ⟨c,hc,hr⟩ := point_hypotenuse hn heq hy
      exact Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨hc,hr⟩⟩)))
  exact not_finite (congruentCurve n).Point

end TunnellFamily

#print axioms TunnellFamily.infinite_hypotenuses
