import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossShell
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossGlue

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Representatives away from twice the odd discriminant and the two ideals on
which the positive and negative coordinate shells live.
-/

structure GrossRep (n : ℕ) [Fact (IsTunnellN n)] where
  I : Ideal (QuadRing n)
  cop : (Ideal.absNorm I).Coprime (2 * oddPart n)

namespace GrossRep

variable {n : ℕ} [hn : Fact (IsTunnellN n)] (A B : GrossRep n)

noncomputable abbrev q := Ideal.absNorm A.I

lemma odd : Odd A.q := (A.cop.coprime_dvd_right (dvd_mul_right 2 _)).odd_of_right

lemma pos : 0 < A.q := by obtain ⟨t,ht⟩ := A.odd; omega

lemma ne : A.I ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp A.pos.ne'

lemma star_ne : starIdeal A.I ≠ ⊥ :=
  Ideal.absNorm_eq_zero_iff.not.mp (by rw [gross_absNorm_star]; exact A.pos.ne')

lemma coprime : A.q.Coprime (oddPart n) := A.cop.coprime_dvd_right (dvd_mul_left _ _)

noncomputable abbrev cls := grossClass A.I A.ne

lemma exists_rep (C : ClassGroup (QuadRing n)) : ∃ A : GrossRep n, A.cls = C := by
  obtain ⟨I,hI,hc⟩ := exists_coprime_rep C (mul_ne_zero (show (2 : ℕ) ≠ 0 by decide)
    (oddPart_pos hn.out).ne')
  exact ⟨⟨I,hc⟩,hI⟩

noncomputable def ofClass (C : ClassGroup (QuadRing n)) := (exists_rep C).choose

lemma ofClass_cls (C : ClassGroup (QuadRing n)) : (ofClass C).cls = C :=
  (exists_rep C).choose_spec

def mul : GrossRep n := ⟨A.I * B.I,by rw [map_mul]; exact A.cop.mul_left B.cop⟩

lemma cls_mul : (A.mul B).cls = A.cls * B.cls := grossClass_mul A.ne B.ne (A.mul B).ne

lemma q_mul : (A.mul B).q = A.q * B.q := map_mul Ideal.absNorm A.I B.I

abbrev P := starIdeal A.I * B.I

abbrev Q := starIdeal A.I * starIdeal B.I

noncomputable abbrev X := ramOddIdeal * A.P B

lemma P_ne : A.P B ≠ ⊥ := mul_ne_zero A.star_ne B.ne

lemma Q_ne : A.Q B ≠ ⊥ := mul_ne_zero A.star_ne B.star_ne

lemma X_ne : A.X B ≠ ⊥ := mul_ne_zero ramOddIdeal_ne_bot (A.P_ne B)

lemma P_norm : Ideal.absNorm (A.P B) = A.q * B.q := by
  rw [P,map_mul,gross_absNorm_star]

lemma Q_norm : Ideal.absNorm (A.Q B) = A.q * B.q := by
  rw [Q,map_mul,gross_absNorm_star,gross_absNorm_star]

lemma X_norm : Ideal.absNorm (A.X B) = oddPart n * (A.q * B.q) := by
  rw [X,map_mul,absNorm_ramOddIdeal,P_norm]

noncomputable abbrev U (n : ℕ) [Fact (IsTunnellN n)] :=
  (grossClass (ramOddIdeal (n := n)) ramOddIdeal_ne_bot)⁻¹

lemma P_class : (grossClass (A.P B) (A.P_ne B))⁻¹ = A.cls / B.cls := by
  rw [grossClass_mul A.star_ne B.ne, grossClass_star A.ne, mul_inv, inv_inv, div_eq_mul_inv]

lemma X_class : (grossClass (A.X B) (A.X_ne B))⁻¹ = U n * A.cls / B.cls := by
  rw [grossClass_mul ramOddIdeal_ne_bot (A.P_ne B),mul_inv,P_class,← mul_div_assoc]

end GrossRep

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [hn : Fact (IsTunnellN n)] (F : GrossFrame k n)
  (A B : GrossRep n)

noncomputable abbrev T := ramOddIdeal * F.J

noncomputable abbrev Y := F.T * A.Q B

lemma T_ne : F.T ≠ ⊥ := mul_ne_zero ramOddIdeal_ne_bot F.J_ne

lemma Y_ne : F.Y A B ≠ ⊥ := mul_ne_zero F.T_ne (A.Q_ne B)

lemma T_norm : Ideal.absNorm F.T = oddPart n * Ideal.absNorm F.J := by
  rw [T,map_mul,absNorm_ramOddIdeal]

lemma Y_norm : Ideal.absNorm (F.Y A B) = Ideal.absNorm F.T * (A.q * B.q) := by
  rw [Y,map_mul,GrossRep.Q_norm]

lemma J_class : grossClass F.J F.J_ne = jClass F.hm F.hα :=
  (jClass_eq_mk0 F.hm F.hα F.hw F.hnz).symm

lemma Y_class : (grossClass (F.Y A B) (F.Y_ne A B))⁻¹ =
    GrossRep.U n * A.cls * B.cls / jClass F.hm F.hα := by
  rw [grossClass_mul F.T_ne (A.Q_ne B),grossClass_mul ramOddIdeal_ne_bot F.J_ne,
    grossClass_mul A.star_ne B.star_ne, grossClass_star A.ne,grossClass_star B.ne,
    F.J_class,mul_inv,mul_inv,mul_inv,inv_inv,inv_inv,div_eq_mul_inv]
  unfold GrossRep.U GrossRep.cls
  ac_rfl

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
