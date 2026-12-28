import Conjectures.MathEncyclopedia.TunnellConverseOdd.Bridge
import Conjectures.MathEncyclopedia.TunnellConverseOdd.DoubleGrowth
import Mathlib.GroupTheory.OrderOfElement

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The reverse of the rank-to-triangle implication. Every rational point
with nonzero ordinate has infinite order. The proof uses the 2-adic
growth law on doubles, including points with unit normalized abscissa.
-/

open WeierstrassCurve.Affine

namespace Doubling

variable {n : ℕ} {x y : ℚ}

private lemma not_on_axis (hy : y ≠ 0) : y ≠ (congruentCurve n).negY x y := by
  simp only [negY,congruentCurve,zero_mul,sub_zero]
  intro h
  exact hy (by linarith)

private lemma denom_eq (hn : (n:ℚ) ≠ 0) (he : (congruentCurve n).Equation x y) :
    4 * (x/n) * ((x/n)^2 - 1) = 4 * y ^ 2 / (n:ℚ)^3 := by
  rw [(congruentCurve_equation_iff ..).mp he]
  field_simp

private lemma double_ratio (hn : (n:ℚ) ≠ 0) (he : (congruentCurve n).Equation x y)
    (hy : y ≠ 0) :
    (congruentCurve n).addX x x ((congruentCurve n).slope x x y y) / n =
      ((x/n)^2 + 1)^2 / (4 * (x/n) * ((x/n)^2 - 1)) := by
  have hx : (congruentCurve n).addX x x ((congruentCurve n).slope x x y y) * (4*y^2) =
      (x^2 + (n:ℚ)^2)^2 := by
    rw [addX,slope_of_Y_ne rfl (not_on_axis hy)]
    simp only [negY,congruentCurve,zero_mul,mul_zero,add_zero,sub_zero,
      show y - -y = 2*y by ring]
    field_simp
    linear_combination (-32*x) * (congruentCurve_equation_iff ..).mp he
  rw [denom_eq hn he,eq_div_iff (by positivity)]
  calc
    _ = (congruentCurve n).addX x x ((congruentCurve n).slope x x y y) * (4*y^2) / (n:ℚ)^4 := by
      ring
    _ = _ := by rw [hx]; field_simp

private noncomputable def size (n : ℕ) : (congruentCurve n).Point → ℝ
  | .zero => 0
  | .some x _ _ => ‖((x / (n:ℚ) : ℚ) : ℚ_[2])‖

private lemma growth (hn : (n:ℚ) ≠ 0) (h : (congruentCurve n).Nonsingular x y)
    (hy : y ≠ 0) :
    max (size n (.some x y h)) 1 < size n (Point.some x y h + Point.some x y h) := by
  have hd : 4 * (x/n) * ((x/n)^2 - 1) ≠ 0 := by
    rw [denom_eq hn h.1]
    positivity
  have h₀ : x/(n:ℚ) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have h₁ : (x/(n:ℚ))^2 - 1 ≠ 0 := right_ne_zero_of_mul hd
  rw [Point.add_self_of_Y_ne (not_on_axis hy)]
  simp only [size,double_ratio hn h.1 hy]
  have ht := norm_growth (u := ((x/(n:ℚ) : ℚ) : ℚ_[2]))
    (by exact_mod_cast h₀) (by exact_mod_cast h₁)
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_one] using ht

private lemma grow_large (hn : (n:ℚ) ≠ 0) (P : (congruentCurve n).Point)
    (hp : 1 < size n P) : size n P < size n (P + P) := by
  cases P with
  | zero => norm_num [size] at hp
  | some x y h =>
    have hy : y ≠ 0 := by
      intro hzero
      have he := (congruentCurve_equation_iff ..).mp h.1
      rw [hzero] at he
      have ha : x * (x - n) * (x + n) = 0 := by linear_combination -he
      rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at ha
      rcases ha with (rfl|rfl)|rfl <;> norm_num [size,hn] at hp
    exact (le_max_left _ _).trans_lt (growth hn h hy)

theorem infinite_order (hn : (n:ℚ) ≠ 0) (h : (congruentCurve n).Nonsingular x y)
    (hy : y ≠ 0) : ¬ IsOfFinAddOrder (Point.some x y h) := by
  classical
  let P := Point.some x y h
  intro hf
  have hs : (↑(AddSubmonoid.multiples P) : Set (congruentCurve n).Point).Finite := hf.finite_multiples
  have hp := AddSubmonoid.mem_multiples P
  have h₂ : P + P ∈ hs.toFinset := hs.mem_toFinset.mpr (add_mem hp hp)
  obtain ⟨Q,hQ,hmax⟩ := hs.toFinset.exists_max_image (size n) ⟨_,h₂⟩
  have hbig : 1 < size n Q :=
    ((le_max_right _ _).trans_lt (growth hn h hy)).trans_le (hmax _ h₂)
  have hq : Q ∈ AddSubmonoid.multiples P := hs.mem_toFinset.mp hQ
  exact (grow_large hn Q hbig).not_ge (hmax _ (hs.mem_toFinset.mpr (add_mem hq hq)))

end Doubling

theorem one_le_rank_of_triangle {n : ℕ} (hn : n ≠ 0) {a b c : ℚ}
    (htri : a^2 + b^2 = c^2) (harea : (n:ℚ) = 2⁻¹ * a * b) :
    (1 : Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point := by
  have hq : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ha : a ≠ 0 := fun h => hq (by rw [harea,h]; ring)
  have hb : b ≠ 0 := fun h => hq (by rw [harea,h]; ring)
  have hc : a + c ≠ 0 := by
    intro he
    have h : c = -a := by linarith
    rw [h] at htri
    nlinarith [sq_pos_of_ne_zero hb]
  let x := a * (a+c) / 2
  have hy : a*x ≠ 0 := by unfold x; positivity
  have hx : x^2 - (n:ℚ)^2 = a^2*x := by
    unfold x
    rw [harea]
    linear_combination (-(a^2)/4) * htri
  have he : (congruentCurve n).Equation x (a*x) := by
    rw [congruentCurve_equation_iff,show x^3 - (n:ℚ)^2 * x = x * (x^2 - (n:ℚ)^2) by ring,hx]
    ring
  have hΔ : (congruentCurve n).Δ ≠ 0 := by rw [congruentCurve_Δ]; positivity
  have h := (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp he
  exact Module.one_le_rank_iff.mpr
    ⟨LinearMap.toSpanSingleton ℤ _ (Point.some x (a*x) h),
      injective_zsmul_iff_not_isOfFinAddOrder.mpr (Doubling.infinite_order hq h hy)⟩

end Conjectures.MathEncyclopedia.TunnellConverseOdd
