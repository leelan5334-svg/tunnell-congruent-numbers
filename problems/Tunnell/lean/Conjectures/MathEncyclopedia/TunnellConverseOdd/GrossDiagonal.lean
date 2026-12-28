import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossPairs

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The diagonal shell does not use the sign average. Its positive coordinate
is a multiple of the odd part, leaving a single ideal of class B divided by A.
-/

section Diagonal

variable {n : ℕ} [hn : Fact (IsTunnellN n)]

lemma gross_absNorm_mem {I : Ideal (QuadRing n)} (hI : I ≠ ⊥) :
    (Ideal.absNorm I : QuadRing n) ∈ I := by
  have hle : I * starIdeal I ≤ I := Ideal.mul_le_left
  rw [mul_starIdeal I hI] at hle
  exact hle (Ideal.subset_span rfl)

lemma gross_absNorm_mul_cancel {I : Ideal (QuadRing n)} (hI : I ≠ ⊥)
    {q : ℕ} (hc : q.Coprime (Ideal.absNorm I)) {r : QuadRing n}
    (hr : (q : QuadRing n) * r ∈ I) : r ∈ I :=
  gross_mul_mem_cancel hc hr (Ideal.mul_mem_right _ _ (gross_absNorm_mem hI))

lemma GrossRep.diagonal_shell (A B : GrossRep n) (m : ℕ) (r : QuadRing n) :
    (oddPart n : QuadRing n) * r ∈ grossShell (A.X B) (m * oddPart n) ↔
      r ∈ grossShell (A.P B) m := by
  have hS : (oddPart n : QuadRing n) ∈ ramOddIdeal (n := n) := by
    simpa only [absNorm_ramOddIdeal] using gross_absNorm_mem (ramOddIdeal_ne_bot (n := n))
  have hc : (oddPart n).Coprime (Ideal.absNorm (A.P B)) := by
    rw [A.P_norm]; exact (A.coprime.mul_left B.coprime).symm
  have hsq : 0 < (oddPart n)^2 := pow_pos (oddPart_pos hn.out) _
  have he : Ideal.absNorm (A.X B) * (m * oddPart n) =
      (oddPart n)^2 * (Ideal.absNorm (A.P B) * m) := by
    rw [A.X_norm,A.P_norm]; ring
  simp only [grossShell, Set.mem_ofPred_eq]
  rw [he,map_mul (QuadraticAlgebra.norm (R := ℤ) (a := quadA n) (b := quadB n)),
    QuadraticAlgebra.norm_natCast,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact ⟨fun ⟨hr,hN⟩ => ⟨gross_absNorm_mul_cancel (A.P_ne B) hc (Ideal.mul_le_right hr),
      Nat.eq_of_mul_eq_mul_left hsq hN⟩,
    fun ⟨hr,hN⟩ => ⟨Ideal.mul_mem_mul hS hr,congrArg (fun t => (oddPart n)^2 * t) hN⟩⟩

theorem GrossFrame.diagonal_pairs {k : OrderKind} (F : GrossFrame k n) (A B : GrossRep n)
    {m : ℕ} (hm : 0 < m) :
    (F.pairs A B (m * oddPart n) 0).ncard =
      quadUnitsCard n * idealCountInClass (A.cls / B.cls) m := by
  rw [← A.P_class B,← grossShell_card (A.P_ne B) hm]
  symm
  have hd : (oddPart n : QuadRing n) ≠ 0 := Nat.cast_ne_zero.mpr (oddPart_pos hn.out).ne'
  refine Set.ncard_congr (fun r _ => ((oddPart n : QuadRing n) * r,0)) ?_ ?_ ?_
  · intro r hr
    exact ⟨⟨(A.diagonal_shell B m r).mpr hr,by rw [grossShell_zero]; exact rfl⟩,
      F.glued_zero_right.mpr (Ideal.mem_span_singleton.mpr ⟨r,rfl⟩)⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hd (congrArg Prod.fst h)
  · rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hg⟩
    change y ∈ grossShell _ 0 at hy
    rw [grossShell_zero,Set.mem_singleton_iff] at hy
    subst y
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (F.glued_zero_right.mp hg)
    change x = (oddPart n : QuadRing n) * r at hr
    subst x
    exact ⟨r,(A.diagonal_shell B m r).mp hx,rfl⟩

end Diagonal

section DiagonalSum

variable {n : ℕ} [Fact (IsTunnellN n)] {m : ℕ}

lemma gross_sum_ideals (hm : 0 < m) :
    ∑ A : ClassGroup (QuadRing n), (idealCountInClass A m : ℤ) = rDivisor (quadDisc n) 1 m := by
  have h := sum_genusChar_ideals_eq_rDivisor (n := n) (one_dvd _) hm
  rw [genusChar_one_eq_one,show signedOdd 1 = 1 by decide] at h
  simpa using h

theorem GrossFrame.sum_diagonal {k : OrderKind} (F : GrossFrame k n)
    (C : GrossRep n) (hm : 0 < m) :
    ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
      ((F.pairs ((GrossRep.ofClass A).mul C) ((GrossRep.ofClass B).mul C)
        (m * oddPart n) 0).ncard : ℤ) =
      (Nat.card (ClassGroup (QuadRing n)) : ℤ) * quadUnitsCard n * rDivisor (quadDisc n) 1 m := by
  classical
  simp_rw [F.diagonal_pairs _ _ hm,GrossRep.cls_mul,GrossRep.ofClass_cls,
    mul_div_mul_right_eq_div,Nat.cast_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _B : ClassGroup (QuadRing n), (quadUnitsCard n : ℤ) * rDivisor (quadDisc n) 1 m := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.mul_sum,← gross_sum_ideals hm]
      exact congrArg (fun t : ℤ => (quadUnitsCard n : ℤ) * t)
        ((Equiv.divRight B).sum_comp (fun A => (idealCountInClass A m : ℤ)))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_assoc]

end DiagonalSum

end Conjectures.MathEncyclopedia.TunnellConverseOdd
