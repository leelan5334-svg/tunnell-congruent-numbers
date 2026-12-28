import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossDivisibility
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossForward

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The inverse integral pullback. The complementary coordinate is first
expanded in the product of the base ideal with both conjugate ideals.
The right action then removes one conjugation. This proves divisibility
before dividing by the norm product, so no fractional order is required.
-/

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (F : GrossFrame k n)
  (A B : GrossRep n)

def DivNeg (y : QuadRing n) : Prop :=
  ∃ w : Hurwitz, F.φ y = w * F.w.conj ∧ GrossDiv (A.q * B.q) (F.push A B w)

lemma divNeg_add {r s : QuadRing n} (hr : F.DivNeg A B r) (hs : F.DivNeg A B s) :
    F.DivNeg A B (r + s) := by
  obtain ⟨w,hw,hwd⟩ := hr
  obtain ⟨v,hv,hvd⟩ := hs
  exact ⟨w + v,by rw [map_add,hw,hv,add_mul],by rw [F.push_add]; exact hwd.add hvd⟩

lemma divNeg_term {r s y : QuadRing n} (hr : r ∈ starIdeal A.I)
    (hs : s ∈ starIdeal B.I) (hy : y ∈ F.J) : F.DivNeg A B (y * (r * s)) := by
  obtain ⟨v,hv,he⟩ := hy
  change F.φ y = v * F.w.conj at he
  have hs' := gross_star_mem hs
  rw [starIdeal_starIdeal] at hs'
  have hvs : v * F.φ (star s) = F.φ s * v := by
    have h := baseJSub_right_mul_quad F.hm F.hα (star s) hv
    rw [star_star] at h
    exact h
  refine ⟨F.φ r * v * F.φ (star s),?_,?_⟩
  · rw [mul_comm y,map_mul,map_mul,he,mul_assoc (F.φ r) v,hvs]
    simp only [mul_assoc]
  · rw [push,← mul_assoc,← mul_assoc,mul_assoc _ (F.φ (star s))]
    exact ((F.div_left A hr).mul_right v).mul (F.div_right B hs')

lemma divNeg_mem {y : QuadRing n} (hy : y ∈ F.J * A.Q B) : F.DivNeg A B y := by
  refine Submodule.mul_induction_on hy ?_ (fun _ _ => F.divNeg_add A B)
    (C := F.DivNeg A B)
  intro z hz t ht
  refine Submodule.mul_induction_on ht ?_ ?_ (C := fun u => F.DivNeg A B (z * u))
  · exact fun _ hr _ hs => F.divNeg_term A B hr hs hz
  · intro u v hu hv
    rw [mul_add]
    exact F.divNeg_add A B hu hv

lemma divNeg_push {y : QuadRing n} {w : Hurwitz} (hy : y ∈ F.Y A B)
    (he : F.φ y = w * F.w.conj) : GrossDiv (A.q * B.q) (F.push A B w) := by
  have hle : F.Y A B ≤ F.J * A.Q B := Ideal.mul_mono Ideal.mul_le_right le_rfl
  obtain ⟨v,hv,hd⟩ := F.divNeg_mem A B (hle hy)
  have hsub : (w - v) * F.w.conj = 0 := by rw [sub_mul,← he,← hv,sub_self]
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right F.w_conj_ne)
  exact hw.symm ▸ hd

lemma push_div {u : Hurwitz} (hu : F.InLattice A B u) :
    GrossDiv (A.q * B.q) (F.push A B u) := by
  obtain ⟨x,hx,y,hy,_,w,_,he,hwy⟩ := hu
  have h := (F.push_pos_div A B (Ideal.mul_le_right hx)).add (F.divNeg_push A B hy hwy)
  rw [← F.push_add,he,F.push_scalar] at h
  exact GrossDiv.cancel (A.coprime.mul_left B.coprime).symm h

theorem lattice_pull {u : Hurwitz} (hu : F.InLattice A B u) :
    ∃ t : Hurwitz, k.inHom (F.idx A) (F.idx B) t = true ∧ F.pull A B t = u := by
  obtain ⟨t,ht⟩ := F.push_div A B hu
  have huO : u ∈ F.O := by obtain ⟨_,_,_,_,h⟩ := hu; exact h.1
  have hH := F.push_mem A B huO
  rw [ht] at hH
  refine ⟨t,gross_hom_cancel (A.odd.mul B.odd) hH,?_⟩
  have h := F.pull_push A B u
  rw [ht] at h
  apply Hurwitz.intCast_mul_cancel (c := ((A.q * B.q : ℕ) : ℤ))
    (Int.natCast_ne_zero.mpr (mul_pos A.pos B.pos).ne')
  rw [Int.cast_natCast,← h]
  unfold pull
  rw [← mul_assoc (F.gen A).conj,← Hurwitz.natCast_mul_comm]
  simp only [mul_assoc]

theorem lattice_iff (u : Hurwitz) : F.InLattice A B u ↔
    ∃ t : Hurwitz, k.inHom (F.idx A) (F.idx B) t = true ∧ F.pull A B t = u := by
  refine ⟨F.lattice_pull A B,?_⟩
  rintro ⟨t,ht,rfl⟩
  exact F.pull_lattice A B ht

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
