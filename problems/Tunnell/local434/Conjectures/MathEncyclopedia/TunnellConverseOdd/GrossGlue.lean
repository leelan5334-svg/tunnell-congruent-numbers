import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossCoordinates

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The gluing congruence of the two projections. For fixed positive coordinate
the allowable negative coordinates form exactly one coset of dJ. Both kernels
are computed from the integral order, including the small unit groups.
-/

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [hn : Fact (IsTunnellN n)]
variable (F : GrossFrame k n) {x y z : QuadRing n}

/-- No denominator survives when the complementary coordinate is zero. -/
theorem glued_zero_right :
    F.Glued x 0 ↔ x ∈ Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n)) := by
  constructor
  · rintro ⟨u,_,w,_,hx,hy⟩
    rw [map_zero] at hy
    have hw := (mul_eq_zero.mp hy.symm).resolve_right F.w_conj_ne
    rw [hw,add_zero] at hx
    have hcomm : u * F.α = F.α * u := by
      apply Hurwitz.intCast_mul_cancel (c := (oddPart n : ℤ))
        (Int.natCast_ne_zero.mpr (oddPart_pos hn.out).ne')
      rw [Int.cast_natCast, ← mul_assoc, ← hx, ← mul_assoc,
        Hurwitz.natCast_mul_comm (oddPart n) F.α, mul_assoc, ← hx]
      exact (comm_iff_mem_range_embedQuad hn.out.1 F.hm F.hα (F.φ x)).mpr ⟨x,rfl⟩
    obtain ⟨r,hr⟩ := (comm_iff_mem_range_embedQuad hn.out.1 F.hm F.hα u).mp hcomm
    refine Ideal.mem_span_singleton.mpr ⟨r,F.φ_injective ?_⟩
    rw [map_mul, map_natCast, hr, hx]
  · intro h
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h
    exact ⟨_,F.coords_of_quad r⟩

/-- The complementary axis in the coordinate image is precisely d times J. -/
theorem glued_zero_left :
    F.Glued 0 y ↔ y ∈ Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n)) * F.J := by
  constructor
  · rintro ⟨u,hu,w,hw,hx,hy⟩
    rw [map_zero, zero_add] at hx
    have huV : u ∈ F.V := by
      refine ⟨hu,?_⟩
      apply Hurwitz.intCast_mul_cancel (c := (oddPart n : ℤ))
        (Int.natCast_ne_zero.mpr (oddPart_pos hn.out).ne')
      rw [Int.cast_natCast, ← mul_assoc, ← hx, ← mul_assoc,
        Hurwitz.natCast_mul_comm (oddPart n) F.α.conj, mul_assoc, ← hx]
      exact hw.2
    let t := jIdealEquiv F.hm F.hα F.hw F.hnz ⟨u,huV⟩
    refine Ideal.mem_span_singleton_mul.mpr ⟨t.1,t.2,F.φ_injective ?_⟩
    have ht : F.φ t.1 = u * F.w.conj := jIdealEquiv_spec F.hm F.hα F.hw F.hnz _
    rw [map_mul, map_natCast, ht, hy, hx, mul_assoc]
  · intro h
    obtain ⟨t,ht,rfl⟩ := Ideal.mem_span_singleton_mul.mp h
    obtain ⟨w,hw,htw⟩ := ht
    refine ⟨w,hw.1,(oddPart n : Hurwitz) * w,?_,by simp,?_⟩
    · simpa only [nsmul_eq_mul] using F.V.nsmul_mem hw (oddPart n)
    · rw [map_mul, map_natCast, htw, mul_assoc]

/-- Each member of the ramified ideal lifts to an actual integral quaternion,
with no quotient and no extra coprimality assumptions. -/
theorem exists_glued (hx : x ∈ ramOddIdeal (n := n)) : ∃ y, F.Glued x y := by
  obtain ⟨u,hu⟩ := splitPos_surjective_mod_oddPart F.hm F.hα hx
  have hx' : F.Glued (F.pos u - x) 0 := F.glued_zero_right.mpr hu
  have h : F.Glued (F.pos u) (F.neg u) := ⟨_,F.coords u⟩
  exact ⟨F.neg u,by simpa using h.sub hx'⟩

/-- Exact congruence criterion, in a form independent of a representative
for the lift of x. -/
theorem glued_iff_sub_mem (hz : F.Glued x z) :
    F.Glued x y ↔ y - z ∈ Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n)) * F.J := by
  rw [← F.glued_zero_left]
  exact ⟨fun hy => by simpa using hy.sub hz,fun hy => by simpa using hy.add hz⟩

/-- The whole fibre is a single nonempty coset. -/
theorem glued_coset (hx : x ∈ ramOddIdeal (n := n)) :
    ∃ z ∈ ramOddIdeal (n := n) * F.J, ∀ y : QuadRing n, F.Glued x y ↔
      y - z ∈ ramOddIdeal (n := n) * (ramOddIdeal (n := n) * F.J) := by
  obtain ⟨z,hz⟩ := F.exists_glued hx
  refine ⟨z,hz.mem.2,fun y => ?_⟩
  rw [← mul_assoc, ← sq, ramOddIdeal_sq]
  exact F.glued_iff_sub_mem hz

/-- An integer prime to the odd ramification product may be cancelled
in the gluing condition. -/
lemma glued_nat_mul_iff {q : ℕ} (hq : q.Coprime (oddPart n))
    (hx : x ∈ ramOddIdeal (n := n)) (hy : y ∈ ramOddIdeal (n := n) * F.J) :
    F.Glued ((q : QuadRing n) * x) ((q : QuadRing n) * y) ↔ F.Glued x y := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := F.exists_glued hx
    have hsub := (F.glued_iff_sub_mem (hz.left (q : QuadRing n))).mp h
    rw [← mul_sub] at hsub
    apply (F.glued_iff_sub_mem hz).mpr
    have hJ : y - z ∈ F.J := F.J.sub_mem
      (Ideal.mul_le_right hy) (Ideal.mul_le_right hz.mem.2)
    have hbez : (q.gcdA (oddPart n) : QuadRing n) * (q : QuadRing n) +
        (q.gcdB (oddPart n) : QuadRing n) * (oddPart n : QuadRing n) = 1 := by
      have hg := Nat.gcd_eq_gcd_ab q (oddPart n)
      rw [hq.gcd_eq_one] at hg
      have hcast := congrArg (fun a : ℤ => (a : QuadRing n)) hg.symm
      push_cast at hcast
      rw [mul_comm _ (q : QuadRing n), mul_comm _ (oddPart n : QuadRing n)]
      exact hcast
    let I := Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n)) * F.J
    have hmem : ((oddPart n : QuadRing n) * (y - z)) ∈ I :=
      Ideal.mem_span_singleton_mul.mpr ⟨y-z,hJ,rfl⟩
    have hsum := I.add_mem (I.mul_mem_left (q.gcdA (oddPart n) : QuadRing n) hsub)
      (I.mul_mem_left (q.gcdB (oddPart n) : QuadRing n) hmem)
    rwa [← mul_assoc, ← mul_assoc, ← add_mul, hbez, one_mul] at hsum
  · exact fun h => h.left _

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
