import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossRepresentatives

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Simultaneous twists of two representatives. For every divisor e of the odd
discriminant, the ratio of the two principal multipliers has sign minus at
the primes dividing e and sign plus at the remaining ramified odd primes.
-/

section Twists

variable {n : ℕ} [hn : Fact (IsTunnellN n)] {e : ℕ}

lemma gross_exists_ramified (he : e ∣ oddPart n) :
    ∃ E : Ideal (QuadRing n), Ideal.absNorm E = e := by
  have h := Nat.primeFactors_mono (dvd_quadDisc_of_dvd_oddPart he) (quadDisc_pos hn.out).ne'
  exact ⟨ramProdD _ h,(absNorm_ramProdD _ h).trans
    (Nat.prod_primeFactors_of_squarefree (squarefree_of_dvd_oddPart he))⟩

lemma gross_trace_mem (E : Ideal (QuadRing n)) (hE : Ideal.absNorm E ∣ oddPart n)
    {β : QuadRing n} (hβ : β ∈ E) :
    ∃ t : ℤ, β + star β = (Ideal.absNorm E : QuadRing n) * (t : QuadRing n) := by
  have hs : starIdeal E = E := gross_ramified_unique hE (gross_absNorm_star E)
  let a := 2 * β.re + quadB n * β.im
  have ha : β + star β = (a : QuadRing n) := by
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_intCast,Int.cast_id,QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_star]
      unfold a
      ring
    · rw [QuadraticAlgebra.im_intCast,QuadraticAlgebra.im_add,QuadraticAlgebra.im_star, add_neg_cancel]
  have haE : (a : QuadRing n) ∈ E := by
    rw [← ha]
    exact E.add_mem hβ (hs ▸ gross_star_mem hβ)
  have hd := gross_norm_dvd_of_mem haE
  rw [QuadraticAlgebra.norm_intCast,Int.cast_id,Int.natAbs_pow] at hd
  have hda : Ideal.absNorm E ∣ a.natAbs := (squarefree_of_dvd_oddPart hE).isRadical _ _ hd
  obtain ⟨t,ht⟩ := Int.natCast_dvd.mpr hda
  exact ⟨t,by rw [ha,ht,Int.cast_mul,Int.cast_natCast]⟩

lemma gross_twist_generator {E : Ideal (QuadRing n)} (he : e ∣ oddPart n)
    (hE : Ideal.absNorm E = e) (C : GrossRep n) {β : QuadRing n}
    (hβ : Ideal.span ({β} : Set (QuadRing n)) = E * starIdeal C.I) :
    ∃ γ : QuadRing n, Ideal.span ({γ} : Set (QuadRing n)) = C.Q C ∧
      (e : QuadRing n) * γ = β * β := by
  have hep := Nat.pos_of_dvd_of_pos he (oddPart_pos hn.out)
  have he0 : (e : QuadRing n) ≠ 0 := Nat.cast_ne_zero.mpr hep.ne'
  have hE0 : E ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hE.symm ▸ hep.ne')
  have hs : starIdeal E = E := gross_ramified_unique (hE.symm ▸ he) (gross_absNorm_star E)
  have hmul := mul_starIdeal E hE0
  rw [hs,hE] at hmul
  have hsq : Ideal.span ({β * β} : Set (QuadRing n)) =
      Ideal.span ({(e : QuadRing n)} : Set (QuadRing n)) * C.Q C := by
    rw [← Ideal.span_singleton_mul_span_singleton,hβ,← hmul,GrossRep.Q]
    ac_rfl
  obtain ⟨γ,_,hγ⟩ := Ideal.mem_span_singleton_mul.mp
    ((Ideal.span_singleton_le_iff_mem _).mp hsq.le)
  refine ⟨γ,?_,hγ⟩
  apply mul_left_cancel₀ (Ideal.span_singleton_eq_bot.not.mpr he0)
  rw [Ideal.span_singleton_mul_span_singleton,hγ,hsq]

structure GrossTwist (n : ℕ) [Fact (IsTunnellN n)] (e : ℕ) where
  C : GrossRep n
  γ : QuadRing n
  span : Ideal.span ({γ} : Set (QuadRing n)) = C.Q C
  sign : ∀ {p : ℕ} (hp : p.Prime) (hd : p ∣ oddPart n),
    (if p ∣ e then γ + (C.q : QuadRing n) else γ - (C.q : QuadRing n)) ∈ ramPrime p hp hd

theorem grossTwist_nonempty (he : e ∣ oddPart n) : Nonempty (GrossTwist n e) := by
  obtain ⟨E,hE⟩ := gross_exists_ramified he
  have hep := Nat.pos_of_dvd_of_pos he (oddPart_pos hn.out)
  have he0 : (e : QuadRing n) ≠ 0 := Nat.cast_ne_zero.mpr hep.ne'
  have hE0 : E ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hE.symm ▸ hep.ne')
  let C := GrossRep.ofClass (grossClass E hE0)
  have hC : C.cls = grossClass E hE0 := GrossRep.ofClass_cls _
  obtain ⟨β,hβ⟩ := (grossClass_mul_eq_one hE0 C.star_ne).mp
    ((grossClass_star C.ne C.star_ne).trans (congrArg Inv.inv hC))
  obtain ⟨γ,hγ,hγβ⟩ := gross_twist_generator he hE C hβ
  have hβE : β ∈ E := (Ideal.span_singleton_le_iff_mem _).mp (hβ.le.trans Ideal.mul_le_left)
  have hβn := congrArg Ideal.absNorm hβ
  rw [absNorm_span_singleton_quadRing,map_mul,hE,gross_absNorm_star] at hβn
  have hnorm : β * star β = (e : QuadRing n) * (C.q : QuadRing n) := by
    rw [gross_mul_star,← Int.natAbs_of_nonneg (quadRing_norm_nonneg β),
      Int.cast_natCast,hβn,Nat.cast_mul]
  refine ⟨⟨C,γ,hγ,?_⟩⟩
  intro p hp hd
  let P := ramPrime (n := n) p hp hd
  have hP : Ideal.absNorm P = p := (ramPrime_spec hp hd).2.1
  split
  next hpe =>
    obtain ⟨t,ht⟩ := gross_trace_mem E (hE.symm ▸ he) hβE
    rw [hE] at ht
    have heq : γ + (C.q : QuadRing n) = β * (t : QuadRing n) := by
      apply mul_left_cancel₀ he0
      rw [mul_add,hγβ,← hnorm,← mul_add,ht]
      ac_rfl
    rw [heq]
    exact Ideal.mul_mem_right _ _ (gross_le_ramPrime hp hd (hE.symm ▸ hpe) hβE)
  next hpe =>
    have heP : (e : QuadRing n) ∉ P := by
      intro h
      have h1 := gross_norm_dvd_of_mem h
      rw [hP,QuadraticAlgebra.norm_natCast,Int.natAbs_pow,Int.natAbs_natCast] at h1
      exact hpe (hp.dvd_of_dvd_pow h1)
    have hmul : (e : QuadRing n) * (γ - (C.q : QuadRing n)) ∈ P := by
      rw [mul_sub,hγβ,← hnorm,← mul_sub]
      have hle : ramOddIdeal (n := n) ≤ P := gross_le_ramPrime hp hd (by
        rw [absNorm_ramOddIdeal]; exact hd)
      exact Ideal.mul_mem_left _ _ (hle (gross_star_sub_mem β))
    exact ((ramPrime_spec hp hd).1.isPrime.mem_or_mem hmul).resolve_left heP

end Twists

namespace GrossTwist

variable {n : ℕ} [Fact (IsTunnellN n)] {e : ℕ} (D : GrossTwist n e)

lemma γ_ne : D.γ ≠ 0 := Ideal.span_singleton_eq_bot.not.mp
  (D.span.symm ▸ D.C.Q_ne D.C)

lemma X_change (A B : GrossRep n) :
    (A.mul D.C).X (B.mul D.C) = Ideal.span ({(D.C.q : QuadRing n)} : Set (QuadRing n)) * A.X B := by
  unfold GrossRep.X GrossRep.P GrossRep.mul GrossRep.q
  dsimp only
  rw [starIdeal_mul,← mul_starIdeal D.C.I D.C.ne]
  ac_rfl

lemma Y_change {k : OrderKind} (F : GrossFrame k n) (A B : GrossRep n) :
    F.Y (A.mul D.C) (B.mul D.C) = Ideal.span ({D.γ} : Set (QuadRing n)) * F.Y A B := by
  rw [D.span]
  unfold GrossFrame.Y GrossRep.Q GrossRep.mul
  dsimp only
  rw [starIdeal_mul,starIdeal_mul]
  ac_rfl

end GrossTwist

end Conjectures.MathEncyclopedia.TunnellConverseOdd
