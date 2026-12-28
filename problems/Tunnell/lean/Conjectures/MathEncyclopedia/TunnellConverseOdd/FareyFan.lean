import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyRoute

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Summing all the paths removes the variable ratios of the two endpoint
denominators. What remains is the integral table rowValue modulo 32.
-/

namespace Farey

abbrev Fan (p : ℕ) := Line p → Route

abbrev Balanced {p : ℕ} (f : Fan p) (z : ℤ) :=
  (∑ i, (Route.L p (f i)).1) = (p:ℤ)*z ∧
  (∑ i, (Route.L p (f i)).2) = (p:ℤ)*(p+1) ∧
  (∑ i, (Route.R p (f i)).1) = (p:ℤ)*(p+1) ∧
  (∑ i, (Route.R p (f i)).2) = (p:ℤ)*z

def rowValue {p : ℕ} (f : Fan p) (z c b : ℤ) :=
  -((p:ℤ)+1)*pair32 c b - z*(alpha32 c + alpha32 b) - ∑ i, Route.fee c b (f i)

lemma sum_fr {p : ℕ} (hp : 0 < p) (v : Line p → Ray) (c b d : ℤ) {s t : ℤ}
    (h₁ : (∑ i, (v i).1) = (p:ℤ)*s) (h₂ : (∑ i, (v i).2) = (p:ℤ)*t) :
    (∑ i, fr (wt c b (v i)) ((p:ℤ)*d)) = (s:ℚ)*fr c d + (t:ℚ)*fr b d := by
  have hw : (∑ i, wt c b (v i)) = (p:ℤ)*(s*c+t*b) := by
    unfold wt
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₁,h₂]
    ring
  have hh : (p:ℤ) ≠ 0 := by omega
  simp only [fr,← Finset.sum_div,← Int.cast_sum,hw]
  rw [← fr,fr_mul hh,fr]
  push_cast
  ring

lemma sum_branches {p : ℕ} (hp : p.Prime) (ho : (p:ℤ) % 2 = 1)
    {f : Fan p} {z : ℤ} (hv : ∀ j, Route.valid j (f j) = true) (hbal : Balanced f z)
    {a c r b : ℤ} (he : Edge a c r b) :
    32 * (∑ s : Line p, (gap (branch s (fr a c)) - gap (branch s (fr r b)))) =
      (alpha32 c : ℚ) * (z + (p+1 : ℚ) * fr b c) +
      (alpha32 b : ℚ) * ((p+1 : ℚ) * fr c b + z) +
      ((∑ j, Route.fee c b (f j) : ℤ) : ℚ) := by
  obtain ⟨e,hs⟩ := he.line_perm hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hbal
  have hL := sum_fr hp.pos (fun j => Route.L p (f j)) c b c h₁ h₂
  have hR := sum_fr hp.pos (fun j => Route.R p (f j)) c b b h₃ h₄
  have hc : fr c c = 1 := div_self (by exact_mod_cast he.pos.ne')
  have hb : fr b b = 1 := div_self (by exact_mod_cast he.pos'.ne')
  rw [hc,mul_one] at hL
  rw [hb,mul_one] at hR
  push_cast at hL hR
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Line p)) = Finset.univ)
    (fun j _ => Route.formula hp.pos ho he (hs j) (hv j))
  rw [← Equiv.sum_comp e,Finset.mul_sum,hsum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,hL,hR,Int.cast_sum]

theorem fan_jump {p : ℕ} (hp : p.Prime) (ho : (p:ℤ) % 2 = 1)
    {f : Fan p} {z : ℤ} (hv : ∀ j, Route.valid j (f j) = true) (hbal : Balanced f z)
    {a c r b : ℤ} (he : Edge a c r b) :
    32 * (periodCandidate p (fr a c) - periodCandidate p (fr r b)) = rowValue f z c b := by
  have H : gap (fr a c) - gap (fr r b) = edge32 c b := potential_edge he
  rw [periodCandidate_jump hp.pos,H,mul_sub,mul_left_comm (32:ℚ),edge32_formula,
    sum_branches hp ho hv hbal he,rowValue]
  push_cast
  ring

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
