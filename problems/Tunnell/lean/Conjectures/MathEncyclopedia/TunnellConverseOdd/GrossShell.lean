import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossRamified
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossTrace

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Counting points of a fixed norm in an integral ideal. The normalized ideal
of a nonzero element is unique. Its generators form a torsor under the full
unit group, including the exceptional discriminants three and four.
-/

open scoped nonZeroDivisors

def grossShell {n : ℕ} [Fact (IsTunnellN n)] (I : Ideal (QuadRing n)) (m : ℕ) : Set (QuadRing n) :=
  {x | x ∈ I ∧ x.norm.natAbs = Ideal.absNorm I * m}

section Shells
variable {n : ℕ} [hn : Fact (IsTunnellN n)]

noncomputable abbrev grossClass (I : Ideal (QuadRing n)) (h : I ≠ ⊥) :=
  ClassGroup.mk0 (⟨I,mem_nonZeroDivisors_of_ne_zero h⟩ : (Ideal (QuadRing n))⁰)

lemma grossClass_mul {I J : Ideal (QuadRing n)} (hi : I ≠ ⊥) (hj : J ≠ ⊥)
    (hij : I * J ≠ ⊥) : grossClass (I * J) hij = grossClass I hi * grossClass J hj :=
  map_mul ClassGroup.mk0 (⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩ : (Ideal (QuadRing n))⁰)
    (⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩ : (Ideal (QuadRing n))⁰)

lemma grossClass_star {I : Ideal (QuadRing n)} (hi : I ≠ ⊥) (hs : starIdeal I ≠ ⊥) :
    grossClass (starIdeal I) hs = (grossClass I hi)⁻¹ :=
  (classGroup_inv_eq_starIdeal ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩).symm

lemma grossClass_principal {I : Ideal (QuadRing n)} (hi : I ≠ ⊥) :
    grossClass I hi = 1 ↔ I.IsPrincipal :=
  ClassGroup.mk0_eq_one_iff _

lemma grossClass_mul_eq_one {I J : Ideal (QuadRing n)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    grossClass J hj = (grossClass I hi)⁻¹ ↔
      ∃ x : QuadRing n, Ideal.span ({x} : Set (QuadRing n)) = I * J := by
  have hij : I * J ≠ ⊥ := mul_ne_zero hi hj
  rw [eq_inv_iff_mul_eq_one, mul_comm (grossClass J hj), ← grossClass_mul hi hj hij,
    grossClass_principal]
  exact ⟨fun ⟨⟨x,hx⟩⟩ => ⟨x,hx.symm⟩,fun ⟨x,hx⟩ => ⟨⟨x,hx.symm⟩⟩⟩

lemma grossShell_zero (I : Ideal (QuadRing n)) :
    grossShell I 0 = {0} := by
  ext x
  simp only [grossShell,Set.mem_ofPred_eq, mul_zero, Int.natAbs_eq_zero,
    quadRing_norm_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ I.zero_mem,h⟩⟩

lemma grossShell_factor {I : Ideal (QuadRing n)} (hi : I ≠ ⊥)
    {t : ℕ} (ht : 0 < t) {x : QuadRing n} (hx : x ∈ grossShell I t) :
    ∃ L : Ideal (QuadRing n), (Ideal.absNorm L = t ∧
        ∃ hL : L ∈ (Ideal (QuadRing n))⁰, ClassGroup.mk0 ⟨L,hL⟩ = (grossClass I hi)⁻¹) ∧
      Ideal.span ({x} : Set (QuadRing n)) = I * L := by
  obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hx.1)
  have hN := congrArg Ideal.absNorm hL
  rw [map_mul, absNorm_span_singleton_quadRing,hx.2] at hN
  have hLt := (Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hi)) hN).symm
  have hl : L ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hLt ▸ ht.ne')
  exact ⟨L,⟨hLt,mem_nonZeroDivisors_of_ne_zero hl,(grossClass_mul_eq_one hi hl).mpr ⟨x,hL⟩⟩,hL⟩

/-- The unweighted shell has one full unit orbit per ideal of inverse class. -/
theorem grossShell_card {I : Ideal (QuadRing n)} (hi : I ≠ ⊥) {t : ℕ} (ht : 0 < t) :
    (grossShell I t).ncard = quadUnitsCard n * idealCountInClass (grossClass I hi)⁻¹ t := by
  classical
  let S := {L : Ideal (QuadRing n) | Ideal.absNorm L = t ∧
    ∃ hL : L ∈ (Ideal (QuadRing n))⁰, ClassGroup.mk0 ⟨L,hL⟩ = (grossClass I hi)⁻¹}
  have choose_gen : ∀ L ∈ S, ∃ x : QuadRing n, Ideal.span ({x} : Set (QuadRing n)) = I * L := by
    rintro L ⟨_,hl,hc⟩
    exact (grossClass_mul_eq_one hi (nonZeroDivisors.coe_ne_zero ⟨L,hl⟩)).mp hc
  choose gen hgen using choose_gen
  have hgen_ne : ∀ L (hl : L ∈ S), gen L hl ≠ 0 := by
    intro L hl h0
    have hnz : L ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hl.1 ▸ ht.ne')
    have hh := hgen L hl
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hh
    exact (mul_ne_zero hi hnz) hh.symm
  have hunit : ∀ L (hl : L ∈ S) (u : (QuadRing n)ˣ),
      Ideal.span ({gen L hl * (u : QuadRing n)} : Set (QuadRing n)) = I * L := by
    intro L hl u
    exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated (gen L hl)
      (gen L hl * (u : QuadRing n)) from ⟨u,rfl⟩)).symm.trans (hgen L hl)
  change (grossShell I t).ncard = _ * S.ncard
  rw [← card_units_quadRing, ← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.ncard_prod]
  symm
  refine Set.ncard_congr (fun p hp => gen p.2 hp.2 * (p.1 : QuadRing n)) ?_ ?_ ?_
  · rintro ⟨u,L⟩ ⟨_,hl⟩
    have hs := hunit L hl u
    refine ⟨(Ideal.span_singleton_le_iff_mem I).mp (hs ▸ Ideal.mul_le_left),?_⟩
    rw [← absNorm_span_singleton_quadRing, hs, map_mul, hl.1]
  · rintro ⟨u,L⟩ ⟨v,M⟩ ⟨_,hl⟩ ⟨_,hm⟩ huv
    dsimp only at huv
    have heq : I * L = I * M := by rw [← hunit L hl u, ← hunit M hm v, huv]
    have hLM := mul_left_cancel₀ hi heq
    subst M
    exact Prod.ext (Units.ext (mul_left_cancel₀ (hgen_ne L hl) huv)) rfl
  · intro x hx
    obtain ⟨L,hl,heq⟩ := grossShell_factor hi ht hx
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ((hgen L hl).trans heq.symm)
    exact ⟨(u,L),⟨Set.mem_univ _,hl⟩,hu⟩

theorem grossShell_finite {I : Ideal (QuadRing n)} (hi : I ≠ ⊥) (t : ℕ) :
    (grossShell I t).Finite := by
  classical
  by_cases ht : t = 0
  · rw [ht,grossShell_zero]
    exact Set.finite_singleton _
  by_cases he : (grossShell I t).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨L,hL,_⟩ := grossShell_factor hi (Nat.pos_of_ne_zero ht) hx
    have hf : {J : Ideal (QuadRing n) | Ideal.absNorm J = t ∧
        ∃ hJ : J ∈ (Ideal (QuadRing n))⁰,
          ClassGroup.mk0 ⟨J,hJ⟩ = (grossClass I hi)⁻¹}.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq t).subset (fun _ h => h.1)
    refine Set.finite_of_ncard_ne_zero ?_
    rw [grossShell_card hi (Nat.pos_of_ne_zero ht)]
    exact mul_ne_zero (quadUnitsCard_pos n).ne' ((Set.ncard_pos hf).mpr ⟨L,hL⟩).ne'
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact Set.finite_empty

end Shells

end Conjectures.MathEncyclopedia.TunnellConverseOdd
