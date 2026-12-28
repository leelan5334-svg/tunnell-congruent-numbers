import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyRayStep

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A certificate for a path of rays consists of the interior rays and
the integral ratios k with previous + next = k times the middle ray.
The endpoint terms and a finite sum modulo 32 give its total contribution.
-/

namespace Farey

abbrev Interiors := List (ℤ × Ray)

def nextRay (v : Ray) : Interiors → Ray
  | [] => v
  | (_,w)::_ => w

def prevRay (u : Ray) : Interiors → Ray
  | [] => u
  | (_,w)::l => prevRay w l

def validPart {p : ℕ} (j : Line p) (u v : Ray) : Interiors → Bool
  | [] => decide (Usable j u ∧ Usable j v ∧ wedge u v = (p:ℤ))
  | (k,w)::l =>
    decide (Usable j u ∧ wedge u w = (p:ℤ) ∧
      u.1 + (nextRay v l).1 = k*w.1 ∧ u.2 + (nextRay v l).2 = k*w.2) &&
      validPart j w v l

def pathFee (c b : ℤ) (u v : Ray) : Interiors → ℤ
  | [] => -pair32 (wt c b u) (wt c b v)
  | (k,w)::l => -pair32 (wt c b u) (wt c b w) +
    k * alpha32 (wt c b w) + pathFee c b w v l

def arm (c b : ℤ) (u v : Ray) : ℚ :=
  (alpha32 (wt c b u) : ℚ) * fr (wt c b v) (wt c b u)

lemma validPart_first {p : ℕ} {j : Line p} {u v : Ray} {l : Interiors}
    (h : validPart j u v l = true) : Usable j u := by
  cases l with
  | nil => exact (of_decide_eq_true h).1
  | cons x l =>
    obtain ⟨k,w⟩ := x
    rw [validPart,Bool.and_eq_true] at h
    exact (of_decide_eq_true h.1).1

lemma arm_sum {c b k : ℤ} {u w v : Ray} (hw : 0 < wt c b w)
    (h₁ : u.1+v.1 = k*w.1) (h₂ : u.2+v.2 = k*w.2) :
    arm c b w u + arm c b w v = ((k * alpha32 (wt c b w) : ℤ) : ℚ) := by
  have H : wt c b u + wt c b v = k*wt c b w := by
    unfold wt
    linear_combination c*h₁+b*h₂
  have hn : (wt c b w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [arm,arm,← mul_add,fr,fr,← add_div,← Int.cast_add,H,Int.cast_mul,mul_div_cancel_right₀ _ hn,
    Int.cast_mul,mul_comm]

lemma ray_step_scaled {p : ℕ} (hp : 0 < p) (ho : (p:ℤ) % 2 = 1)
    {a c r b : ℤ} (he : Edge a c r b) {s j : Line p} (hs : Hits a c r b s j)
    {u v : Ray} (hu : Usable j u) (hv : Usable j v) (hw : wedge u v = (p:ℤ)) :
    32 * (gap (branch s (slope a c r b u)) - gap (branch s (slope a c r b v))) =
      arm c b u v + arm c b v u - pair32 (wt c b u) (wt c b v) := by
  rw [ray_step hp ho he hs hu hv hw,edge32_formula,arm,arm,add_comm]

theorem path_formula {p : ℕ} (hp : 0 < p) (ho : (p:ℤ) % 2 = 1)
    {a c r b : ℤ} (he : Edge a c r b) {s j : Line p} (hs : Hits a c r b s j)
    {u v : Ray} {l : Interiors} (hl : validPart j u v l = true) :
    32 * (gap (branch s (slope a c r b u)) - gap (branch s (slope a c r b v))) =
      arm c b u (nextRay v l) + arm c b v (prevRay u l) + pathFee c b u v l := by
  induction l generalizing u with
  | nil =>
    obtain ⟨hu,hv,hw⟩ := of_decide_eq_true hl
    rw [ray_step_scaled hp ho he hs hu hv hw,nextRay,prevRay,pathFee,Int.cast_neg,sub_eq_add_neg]
  | cons x l ih =>
    obtain ⟨k,w⟩ := x
    rw [validPart,Bool.and_eq_true] at hl
    obtain ⟨hu,huw,h₁,h₂⟩ := of_decide_eq_true hl.1
    have hw := validPart_first hl.2
    have hstep := ray_step_scaled hp ho he hs hu hw huw
    have hsum := arm_sum (wt_pos hw he.pos he.pos') h₁ h₂
    rw [nextRay,prevRay,pathFee,Int.cast_add,Int.cast_add,Int.cast_neg]
    linear_combination hstep + ih hl.2 + hsum

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
