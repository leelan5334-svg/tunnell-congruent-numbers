import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossTrace

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Integral coordinates for the pullback. A frame fixes a base embedding and a
nonzero vector in the complementary lattice. The second coordinate is integral
and belongs to the ideal attached to that vector.
-/

structure GrossFrame (k : OrderKind) (n : ℕ) where
  hm : OrderMatches k n
  a : Fin (OrderKind.classNum k)
  α : Hurwitz
  hα : α ∈ embSet k n a
  w : Hurwitz
  hw : w ∈ baseJSub k a α
  hnz : w ≠ 0

lemma grossFrame_nonempty {k : OrderKind} {n : ℕ} (hm : OrderMatches k n) :
    Nonempty (GrossFrame k n) := by
  obtain ⟨a,α,hα⟩ := embSet_exists_basepoint hm
  obtain ⟨w,hw,hnz⟩ := baseJSub_exists_nonzero hm hα
  exact ⟨⟨hm,a,α,hα,w,hw,hnz⟩⟩

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} (F : GrossFrame k n)

abbrev O := baseOrder k F.a
abbrev V := baseJSub k F.a F.α
abbrev φ := embedQuad n F.α (embSet_trace_norm F.hm F.hα).1 (embSet_trace_norm F.hm F.hα).2
abbrev J := jIdeal F.hm F.hα F.hw

lemma φ_mem (x : QuadRing n) : F.φ x ∈ F.O := embedQuad_inHom F.hm F.hα x

lemma φ_star (x : QuadRing n) : F.φ (star x) = (F.φ x).conj :=
  embedQuad_star _ _ x

lemma J_ne : F.J ≠ ⊥ := jIdeal_ne_bot F.hm F.hα F.hw F.hnz

lemma w_pos : 0 < F.w.norm :=
  lt_of_le_of_ne (Hurwitz.norm_nonneg _) (Ne.symm ((Hurwitz.norm_eq_zero_iff _).not.mpr F.hnz))

lemma w_conj_ne : F.w.conj ≠ 0 := by
  intro h
  have he := (Hurwitz.norm_eq_zero_iff _).mpr h
  rw [Hurwitz.norm_conj] at he
  exact F.w_pos.ne' he

/-- The two equations retain the original integral lattice, not just its rational span. -/
def Coords (u : Hurwitz) (x y : QuadRing n) : Prop :=
  u ∈ F.O ∧ ∃ w ∈ F.V, F.φ x + w = (oddPart n : Hurwitz) * u ∧ F.φ y = w * F.w.conj

/-- The image of the order in the product of the two integral ideals. -/
def Glued (x y : QuadRing n) : Prop := ∃ u, F.Coords u x y

variable {F} {u v : Hurwitz} {x y x' y' : QuadRing n}

lemma Coords.add (h : F.Coords u x y) (h' : F.Coords v x' y') :
    F.Coords (u + v) (x + x') (y + y') := by
  obtain ⟨hu,w,hw,hx,hy⟩ := h
  obtain ⟨hv,z,hz,hx',hy'⟩ := h'
  refine ⟨F.O.add_mem hu hv,w + z,F.V.add_mem hw hz,?_,?_⟩
  · rw [map_add, mul_add, ← hx, ← hx']; abel
  · rw [map_add, add_mul, hy, hy']

lemma Coords.sub (h : F.Coords u x y) (h' : F.Coords v x' y') :
    F.Coords (u - v) (x - x') (y - y') := by
  obtain ⟨hu,w,hw,hx,hy⟩ := h
  obtain ⟨hv,z,hz,hx',hy'⟩ := h'
  refine ⟨F.O.sub_mem hu hv,w - z,F.V.sub_mem hw hz,?_,?_⟩
  · rw [map_sub, mul_sub, ← hx, ← hx']; abel
  · rw [map_sub, sub_mul, hy, hy']

lemma Coords.left (h : F.Coords u x y) (r : QuadRing n) :
    F.Coords (F.φ r * u) (r * x) (r * y) := by
  obtain ⟨hu,w,hw,hx,hy⟩ := h
  refine ⟨baseOrder_mul_mem (F.φ_mem r) hu,F.φ r * w,
    baseJSub_left_mul_quad F.hm F.hα r hw,?_,?_⟩
  · rw [map_mul, ← mul_add, hx, ← mul_assoc, ← Hurwitz.natCast_mul_comm, mul_assoc]
  · rw [map_mul, hy, mul_assoc]

lemma Coords.right (h : F.Coords u x y) (r : QuadRing n) :
    F.Coords (u * F.φ r) (x * r) (star r * y) := by
  obtain ⟨hu,w,hw,hx,hy⟩ := h
  refine ⟨baseOrder_mul_mem hu (F.φ_mem r),F.φ (star r) * w,
    baseJSub_left_mul_quad F.hm F.hα (star r) hw,?_,?_⟩
  · have he : w * F.φ r = F.φ (star r) * w :=
      baseJSub_right_mul_quad F.hm F.hα r hw
    rw [map_mul, ← he, ← add_mul, hx, mul_assoc]
  · rw [map_mul, hy, mul_assoc]

lemma Glued.add (h : F.Glued x y) (h' : F.Glued x' y') :
    F.Glued (x + x') (y + y') := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact ⟨u + v,hu.add hv⟩

lemma Glued.sub (h : F.Glued x y) (h' : F.Glued x' y') :
    F.Glued (x - x') (y - y') := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact ⟨u - v,hu.sub hv⟩

lemma Glued.left (h : F.Glued x y) (r : QuadRing n) :
    F.Glued (r * x) (r * y) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_,hu.left r⟩

lemma Glued.right (h : F.Glued x y) (r : QuadRing n) :
    F.Glued (x * r) (star r * y) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_,hu.right r⟩

variable (F)

lemma coords_of_quad (r : QuadRing n) :
    F.Coords (F.φ r) ((oddPart n : QuadRing n) * r) 0 := by
  refine ⟨F.φ_mem r,0,F.V.zero_mem,?_,by simp⟩
  rw [map_mul, map_natCast, add_zero]

variable [hn : Fact (IsTunnellN n)]

lemma φ_injective : Function.Injective F.φ := embedQuad_injective _ _

lemma absNorm_J : Ideal.absNorm F.J = kScale k * F.w.norm.natAbs :=
  (gram_squeeze_master F.hm F.hα F.hw F.hnz).2

noncomputable def pos (u : F.O) : QuadRing n := splitPos F.hm F.hα u

noncomputable def neg (u : F.O) : QuadRing n :=
  (jIdealEquiv F.hm F.hα F.hw F.hnz
    ⟨splitNeg F.hm F.hα u,splitNeg_mem_baseJSub F.hm F.hα u⟩).1

lemma coords (u : F.O) : F.Coords u.1 (F.pos u) (F.neg u) :=
  ⟨u.2,_,splitNeg_mem_baseJSub F.hm F.hα u,split_add_eq F.hm F.hα u,
    jIdealEquiv_spec F.hm F.hα F.hw F.hnz _⟩

lemma pos_mem (u : F.O) : F.pos u ∈ ramOddIdeal (n := n) :=
  splitPos_mem_ramOddIdeal F.hm F.hα u

lemma neg_mem (u : F.O) : F.neg u ∈ ramOddIdeal (n := n) * F.J :=
  splitNeg_mem_ramOdd_jIdeal F.hm F.hα F.hw F.hnz u

variable {F}

lemma Coords.unique (h : F.Coords u x y) (hu : u ∈ F.O) :
    x = F.pos ⟨u,hu⟩ ∧ y = F.neg ⟨u,hu⟩ := by
  obtain ⟨_,w,hw,hx,hy⟩ := h
  obtain ⟨hx',hw'⟩ := split_unique F.hm F.hα (u := ⟨u,hu⟩) hw hx
  refine ⟨hx', F.φ_injective ?_⟩
  rw [hy, hw']
  exact (jIdealEquiv_spec F.hm F.hα F.hw F.hnz
    ⟨_,splitNeg_mem_baseJSub F.hm F.hα ⟨u,hu⟩⟩).symm

lemma Coords.inj (h : F.Coords u x y) (h' : F.Coords v x y) : u = v := by
  obtain ⟨_,w,_,hx,hy⟩ := h
  obtain ⟨_,z,_,hx',hy'⟩ := h'
  have hwz : w = z := by
    have hh : (w - z) * F.w.conj = 0 := by rw [sub_mul, ← hy, ← hy', sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right F.w_conj_ne)
  apply Hurwitz.intCast_mul_cancel (c := (oddPart n : ℤ))
    (Int.natCast_ne_zero.mpr (oddPart_pos hn.out).ne')
  rw [Int.cast_natCast, ← hx, ← hx', hwz]

lemma Glued.mem (h : F.Glued x y) :
    x ∈ ramOddIdeal (n := n) ∧ y ∈ ramOddIdeal (n := n) * F.J := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hx,hy⟩ := hu.unique hu.1
  exact ⟨hx.symm ▸ F.pos_mem ⟨u,hu.1⟩,hy.symm ▸ F.neg_mem ⟨u,hu.1⟩⟩

omit hn in
lemma Coords.norm (h : F.Coords u x y) :
    x.norm * F.w.norm + y.norm = (oddPart n : ℤ)^2 * u.norm * F.w.norm := by
  obtain ⟨_,w,hw,hx,hy⟩ := h
  have h1 := norm_add_of_orth (baseKSub_orth_baseJSub F.hm F.hα x hw)
  have h2 := congrArg Hurwitz.norm hy
  change (F.φ x + w).norm = (F.φ x).norm + w.norm at h1
  have hdn : (oddPart n : Hurwitz).norm = (oddPart n : ℤ)^2 := by
    rw [Hurwitz.natCast_eq]; simp [Hurwitz.norm]
  rw [hx, Hurwitz.norm_mul, hdn, embedQuad_norm] at h1
  rw [embedQuad_norm, Hurwitz.norm_mul, Hurwitz.norm_conj] at h2
  rw [h1, h2, add_mul]

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
