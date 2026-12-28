import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspEdges
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GridIdentity

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The odd part of the boundary values is a symbol. Applying the finite
trace identity and the parity of the character determines the average
of the original primitive, including the exceptional case analysis.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

noncomputable def oddLimit (P : ℂ → ℂ) (x : ℚ) := cuspLimit P x - cuspLimit P (-x)

variable {f : CuspForm (Gamma0 32) 2} {P : ℂ → ℂ} (hP : CuspPrimitive f P)

include hP in
lemma CuspPrimitive.edge_rep {a c r b t : ℤ} (hc : c ≠ 0) (hb : b ≠ 0)
    (hd : a*b-r*c = 1) (ht : t ≠ 0) (hl : 32 ∣ c-t*b) :
    cuspLimit P (fr a c) - cuspLimit P (fr r b) = cuspLimit P (fr 1 t) - cuspLimit P 0 := by
  let g := edgeMatrix a c r b hd
  let g' := edgeMatrix 1 t 0 1 (by ring)
  have he : 32 ∣ g 1 0*g' 1 1-g' 1 0*g 1 1 := by
    change 32 ∣ c*1-t*b
    rwa [mul_one]
  have h := hP.edge_equal g g' hc ht hb one_ne_zero he
  change cuspLimit P (fr a c) - cuspLimit P (fr r b) =
    cuspLimit P (fr 1 t) - cuspLimit P (fr 0 1) at h
  rwa [fr_zero] at h

include hP in
theorem CuspPrimitive.symbol (hp : Function.Periodic P 1) : Symbol32 (oddLimit P) := by
  have hper (z : ℤ) : cuspLimit P z = cuspLimit P 0 := by
    simpa using (cuspLimit_periodic hp).int_mul z 0
  constructor
  · intro x
    simp [oddLimit]
  · intro z
    simp only [oddLimit,← Int.cast_neg,hper,neg_zero]
  · intro a c r b t hc hb hd ht hl
    have h₁ := hP.edge_rep hc hb hd ht hl
    have h₂ := hP.edge_rep (a := a) (r := -r) (neg_ne_zero.mpr hc) hb
      (by rw [neg_mul_neg]; exact hd) (neg_ne_zero.mpr ht)
      (by rw [show -c - -t*b = -(c-t*b) by ring]; exact dvd_neg.mpr hl)
    simp only [fr_neg,fr_neg_den] at h₂
    unfold oddLimit
    linear_combination h₁ - h₂

variable {n : ℕ} [hn : Fact (IsTunnellN n)]

lemma average_oddLimit (n : ℕ) [h : Fact (IsTunnellN n)] (hp : Function.Periodic P 1) :
    average n (quadDisc n) (oddLimit P) = 2 * average n (quadDisc n) (cuspLimit P) := by
  have hc : IsCoprime (-1:ℤ) (quadDisc n:ℤ) := ⟨-1,0,by ring⟩
  have H := average_mul (dvd_refl (quadDisc n)) (quadDisc_pos h.out) hc (cuspLimit_periodic hp)
  simp only [discChar_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul] at H
  unfold oddLimit
  rw [average_sub n _ (cuspLimit P) (fun x => cuspLimit P (-x))]
  linear_combination -H

include hP in
theorem CuspPrimitive.trace_period {k : OrderKind} (hm : OrderMatches k n) (h : n ≠ 1)
    (hp : Function.Periodic P 1) :
    2 * average n (quadDisc n) (cuspLimit P) =
      ((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) * μ (oddLimit P) 3 := by
  rw [← average_oddLimit n hp,(hP.symbol hp).trace_formula hm h]

include hP in
theorem CuspPrimitive.period_zero (hp : Function.Periodic P 1) (h : TunnellCounts n) :
    average n (quadDisc n) (cuspLimit P) = 0 := by
  have H := (hP.symbol hp).zero_of_counts h
  rw [average_oddLimit n hp] at H
  exact (mul_eq_zero.mp H).resolve_left (by norm_num)

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
