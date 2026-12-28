import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossDiagonal

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Averaging shell counts. A single twist acts on both class variables. We
only need invariance of the full matrix sum, not of its separate shells.
-/

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [hn : Fact (IsTunnellN n)] (F : GrossFrame k n)

noncomputable def shellSum (C : GrossRep n) (a b : ℕ) : ℤ :=
  ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
    ((F.pairs ((GrossRep.ofClass A).mul C) ((GrossRep.ofClass B).mul C) a b).ncard : ℤ)

noncomputable def totalPairs (A B : GrossRep n) (m : ℕ) : ℤ :=
  ((F.pairs A B (m * oddPart n) 0).ncard : ℤ) +
    ∑ b ∈ grossRange k (m * oddPart n),
      ((F.pairs A B (m * oddPart n - kScale k * b) b).ncard : ℤ)

noncomputable def totalSum (C : GrossRep n) (m : ℕ) : ℤ :=
  ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
    F.totalPairs ((GrossRep.ofClass A).mul C) ((GrossRep.ofClass B).mul C) m

lemma totalSum_split (C : GrossRep n) {m : ℕ} (hm : 0 < m) :
    F.totalSum C m =
      (Nat.card (ClassGroup (QuadRing n)) : ℤ) * quadUnitsCard n * rDivisor (quadDisc n) 1 m +
        ∑ b ∈ grossRange k (m * oddPart n), F.shellSum C (m * oddPart n - kScale k * b) b := by
  unfold totalSum totalPairs shellSum
  simp only [Finset.sum_add_distrib]
  rw [F.sum_diagonal C hm]
  congr 1
  rw [Finset.sum_comm (s := grossRange k (m * oddPart n))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum_rawPairs {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
      ((F.rawPairs (GrossRep.ofClass A) (GrossRep.ofClass B) a b).ncard : ℤ) =
        (quadUnitsCard n : ℤ)^2 * grossClassPairs (GrossRep.U n) (jClass F.hm F.hα) a b := by
  unfold grossClassPairs
  simp only [F.rawPairs_card _ _ a b ha hb, GrossRep.ofClass_cls, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]

lemma sum_shellSum {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a + kScale k * b = m * oddPart n) :
    ∑ e ∈ (oddPart n).divisors, F.shellSum (grossTwistAt n e).C a b =
      (((oddPart n).gcd b).divisors.card : ℤ) *
        ((quadUnitsCard n : ℤ)^2 * grossClassPairs (GrossRep.U n) (jClass F.hm F.hα) a b) := by
  unfold shellSum
  rw [← F.sum_rawPairs ha hb,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ =>
    F.sum_pairs_twist (GrossRep.ofClass A) (GrossRep.ofClass B) a b he

theorem average_shellSum {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a + kScale k * b = m * oddPart n) :
    (cOrd k : ℤ) * (∑ e ∈ (oddPart n).divisors, F.shellSum (grossTwistAt n e).C a b) =
      ((oddPart n).divisors.card : ℤ) * ((quadUnitsCard n : ℤ)^2 * grossWeight k n a b) := by
  have hd : oddPart n ∣ a + kScale k * b := he.symm ▸ dvd_mul_left _ _
  have hc := gross_class_pairs_eq_active_mul_weight F.hm F.hα (GrossRep.U n) ha hb hd
  have hcount : (oddPart n).divisors.card =
      ((oddPart n).gcd b).divisors.card * activeSignCount n b :=
    gross_divisor_count (oddPart_squarefree hn.out) b
  rw [F.sum_shellSum ha hb he,hcount,Nat.cast_mul]
  linear_combination (((oddPart n).gcd b).divisors.card : ℤ) * (quadUnitsCard n : ℤ)^2 * hc

theorem average_totalSum {m : ℕ} (hm : 0 < m) :
    (cOrd k : ℤ) * (∑ e ∈ (oddPart n).divisors, F.totalSum (grossTwistAt n e).C m) =
      ((oddPart n).divisors.card : ℤ) *
        ((cOrd k : ℤ) * (Nat.card (ClassGroup (QuadRing n)) : ℤ) * quadUnitsCard n *
            rDivisor (quadDisc n) 1 m + (quadUnitsCard n : ℤ)^2 * grossOffDiagonal k n m) := by
  simp_rw [F.totalSum_split _ hm]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_comm,
    grossOffDiagonal_eq_sum_norms,mul_add,mul_add ((oddPart n).divisors.card : ℤ)]
  congr 1
  · ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hbp,hb₁⟩ := mem_grossRange.mp hb
    rw [← Finset.mul_sum]
    exact F.average_shellSum (Nat.sub_pos_of_lt hb₁) hbp (Nat.sub_add_cancel hb₁.le)

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
