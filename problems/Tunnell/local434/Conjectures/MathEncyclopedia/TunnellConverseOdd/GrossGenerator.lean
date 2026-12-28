import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossRepresentatives

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Compatible generators of induced Hurwitz ideals. The generator can be
chosen with target exactly the order index appearing in the orbit sum.
The two sandwich maps are inverse up to the product of the ideal norms.
-/

open scoped nonZeroDivisors

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (F : GrossFrame k n)
  (A B : GrossRep n)

noncomputable abbrev idx := grossIndex F.hm F.hα A.cls

lemma gen_exists : ∃ g : Hurwitz,
    (∀ z, z ∈ hurwitzLeftIdeal F.φ A.I ↔ ∃ h, z = h * g) ∧
      g.norm = (A.q : ℤ) ∧ k.inHom (F.idx A) F.a g = true := by
  obtain ⟨b,g,β,hg,hN,hH,hc,hβ⟩ := exists_aligned_ideal_gen F.hm F.hα A.odd
  let p : EmbPt k n := ⟨F.a,⟨F.α,F.hα⟩⟩
  let I : (Ideal (QuadRing n))⁰ := ⟨A.I,mem_nonZeroDivisors_of_ne_zero A.ne⟩
  have he : Quotient.mk (embSetoid k n) (alignedPointOfClass F.hm F.a F.α F.hα A.cls) =
      Quotient.mk (embSetoid k n) ⟨b,⟨β,hβ⟩⟩ :=
    (alignedPointOfClass_mk F.hm F.a F.α F.hα A.cls).trans
      ((classAct_eq_idealAct F.hm (𝔞 := I) A.odd (Quotient.mk (embSetoid k n) p)).trans
        (idealActPt_eq_of_gen F.hm A.odd p hβ hg hN hH hc))
  obtain ⟨hb,_,_⟩ := Quotient.exact he
  have hi : F.idx A = b := hb
  exact ⟨g,hg,hN,by rw [hi]; exact hH⟩

noncomputable def gen := (F.gen_exists A).choose

lemma gen_spec (z : Hurwitz) : z ∈ hurwitzLeftIdeal F.φ A.I ↔ ∃ h, z = h * F.gen A :=
  (F.gen_exists A).choose_spec.1 z

lemma gen_norm : (F.gen A).norm = (A.q : ℤ) := (F.gen_exists A).choose_spec.2.1

lemma gen_hom : k.inHom (F.idx A) F.a (F.gen A) = true := (F.gen_exists A).choose_spec.2.2

lemma gen_conj_hom : k.inHom F.a (F.idx A) (F.gen A).conj = true := by
  apply k.inHom_conj_of_odd_norm _ (F.gen_hom A)
  rw [F.gen_norm]
  obtain ⟨i,hi⟩ := A.odd
  omega

lemma gen_mem : F.gen A ∈ hurwitzLeftIdeal F.φ A.I :=
  (F.gen_spec A _).mpr ⟨1,(one_mul _).symm⟩

lemma gen_mul_conj : F.gen A * (F.gen A).conj = (A.q : Hurwitz) := by
  rw [Hurwitz.mul_conj,F.gen_norm,Int.cast_natCast]

lemma conj_mul_gen : (F.gen A).conj * F.gen A = (A.q : Hurwitz) := by
  rw [Hurwitz.conj_mul_self,F.gen_norm,Int.cast_natCast]

noncomputable def pull (t : Hurwitz) := (F.gen A).conj * t * F.gen B

noncomputable def push (u : Hurwitz) := F.gen A * u * (F.gen B).conj

lemma pull_mem {t : Hurwitz} (ht : k.inHom (F.idx A) (F.idx B) t = true) :
    F.pull A B t ∈ F.O := k.inHom_mul (k.inHom_mul (F.gen_conj_hom A) ht) (F.gen_hom B)

lemma push_mem {u : Hurwitz} (hu : u ∈ F.O) :
    k.inHom (F.idx A) (F.idx B) (F.push A B u) = true :=
  k.inHom_mul (k.inHom_mul (F.gen_hom A) hu) (F.gen_conj_hom B)

lemma pull_norm (t : Hurwitz) : (F.pull A B t).norm = ((A.q * B.q : ℕ) : ℤ) * t.norm := by
  rw [pull,Hurwitz.norm_mul,Hurwitz.norm_mul,Hurwitz.norm_conj,F.gen_norm,F.gen_norm,
    Nat.cast_mul]
  ring

lemma push_pull (t : Hurwitz) : F.push A B (F.pull A B t) = ((A.q * B.q : ℕ) : Hurwitz) * t := by
  unfold push pull
  rw [← mul_assoc,← mul_assoc,F.gen_mul_conj,mul_assoc _ (F.gen B),F.gen_mul_conj,
    ← Hurwitz.natCast_mul_comm,Nat.cast_mul,← mul_assoc,← Nat.cast_mul,mul_comm B.q,Nat.cast_mul]

lemma pull_push (u : Hurwitz) : F.pull A B (F.push A B u) = ((A.q * B.q : ℕ) : Hurwitz) * u := by
  unfold push pull
  rw [← mul_assoc,← mul_assoc,F.conj_mul_gen,mul_assoc _ (F.gen B).conj,F.conj_mul_gen,
    ← Hurwitz.natCast_mul_comm,Nat.cast_mul,← mul_assoc,← Nat.cast_mul,mul_comm B.q,Nat.cast_mul]

lemma pull_injective : Function.Injective (F.pull A B) := by
  intro t u h
  have h' := congrArg (F.push A B) h
  rw [F.push_pull,F.push_pull] at h'
  apply Hurwitz.intCast_mul_cancel (c := ((A.q * B.q : ℕ) : ℤ))
    (Int.natCast_ne_zero.mpr (mul_pos A.pos B.pos).ne')
  rwa [Int.cast_natCast]

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
