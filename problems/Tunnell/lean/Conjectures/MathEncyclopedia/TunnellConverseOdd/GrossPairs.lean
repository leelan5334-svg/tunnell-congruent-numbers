import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossMultiplicity

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Counting pairs of shells subject to the integral congruence. Changing both
representatives by one twist is a bijective rescaling before imposing the
congruence. Averaging over those twists counts every pair with the same
multiplicity.
-/

section Scaling

variable {n : ℕ} [Fact (IsTunnellN n)] {I : Ideal (QuadRing n)}
  {a : ℕ} {r x : QuadRing n}

lemma grossShell_mul_iff (hr : r ≠ 0) :
    r * x ∈ grossShell (Ideal.span ({r} : Set (QuadRing n)) * I) a ↔
      x ∈ grossShell I a := by
  have hrp := Nat.pos_of_ne_zero (Int.natAbs_eq_zero.not.mpr
    ((quadRing_norm_eq_zero_iff r).not.mpr hr))
  simp only [grossShell,Set.mem_ofPred_eq,Ideal.mem_span_singleton_mul,
    map_mul,absNorm_span_singleton_quadRing,Int.natAbs_mul,mul_assoc]
  exact ⟨fun ⟨⟨z,hz,hzx⟩,hn⟩ =>
      ⟨mul_left_cancel₀ hr hzx ▸ hz,Nat.eq_of_mul_eq_mul_left hrp hn⟩,
    fun ⟨hx,hN⟩ => ⟨⟨x,hx,rfl⟩,congrArg (fun t => r.norm.natAbs * t) hN⟩⟩

lemma grossShell_unscale (hr : r ≠ 0)
    (hx : x ∈ grossShell (Ideal.span ({r} : Set (QuadRing n)) * I) a) :
    ∃ t ∈ grossShell I a, r * t = x := by
  obtain ⟨t,_,ht⟩ := Ideal.mem_span_singleton_mul.mp hx.1
  exact ⟨t,(grossShell_mul_iff hr).mp (ht.symm ▸ hx),ht⟩

end Scaling

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (F : GrossFrame k n)
  (A B : GrossRep n) (a b : ℕ)

noncomputable def rawPairs : Set (QuadRing n × QuadRing n) :=
  grossShell (A.X B) a ×ˢ grossShell (F.Y A B) b

noncomputable def pairs : Set (QuadRing n × QuadRing n) :=
  {v ∈ F.rawPairs A B a b | F.Glued v.1 v.2}

lemma rawPairs_finite : (F.rawPairs A B a b).Finite :=
  (grossShell_finite (A.X_ne B) a).prod (grossShell_finite (F.Y_ne A B) b)

lemma pairs_finite : (F.pairs A B a b).Finite :=
  (F.rawPairs_finite A B a b).subset fun _ h => h.1

lemma rawPairs_card (ha : 0 < a) (hb : 0 < b) :
    (F.rawPairs A B a b).ncard =
      (quadUnitsCard n)^2 * (idealCountInClass (GrossRep.U n * A.cls / B.cls) a *
        idealCountInClass (GrossRep.U n * A.cls * B.cls / jClass F.hm F.hα) b) := by
  rw [rawPairs,Set.ncard_prod,grossShell_card (A.X_ne B) ha,
    grossShell_card (F.Y_ne A B) hb,A.X_class,F.Y_class]
  ring

open scoped Classical

theorem pairs_twist {e : ℕ} (D : GrossTwist n e) :
    ((F.pairs (A.mul D.C) (B.mul D.C) a b).ncard : ℤ) =
      ∑ v ∈ (F.rawPairs_finite A B a b).toFinset,
        if F.Glued ((D.C.q : QuadRing n) * v.1) (D.γ * v.2) then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole,← Set.ncard_coe_finset]
  congr 1
  symm
  have hq : (D.C.q : QuadRing n) ≠ 0 := Nat.cast_ne_zero.mpr D.C.pos.ne'
  refine Set.ncard_congr (fun v _ => ((D.C.q : QuadRing n) * v.1,D.γ * v.2)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,hg⟩ := Finset.mem_filter.mp hv
    have h := (F.rawPairs_finite A B a b).mem_toFinset.mp hv
    refine ⟨⟨?_,?_⟩,hg⟩
    · rw [D.X_change]
      exact (grossShell_mul_iff hq).mpr h.1
    · rw [D.Y_change]
      exact (grossShell_mul_iff D.γ_ne).mpr h.2
  · intro v w _ _ h
    exact Prod.ext (mul_left_cancel₀ hq (congrArg Prod.fst h))
      (mul_left_cancel₀ D.γ_ne (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hg⟩
    rw [D.X_change] at hx
    rw [D.Y_change] at hy
    obtain ⟨r,hr,hrx⟩ := grossShell_unscale hq hx
    obtain ⟨s,hs,hsy⟩ := grossShell_unscale D.γ_ne hy
    refine ⟨(r,s),Finset.mem_filter.mpr ⟨(F.rawPairs_finite A B a b).mem_toFinset.mpr
      ⟨hr,hs⟩,?_⟩,Prod.ext hrx hsy⟩
    change F.Glued ((D.C.q : QuadRing n) * r) (D.γ * s)
    rw [hrx,hsy]
    exact hg

theorem sum_pairs_twist {m : ℕ} (he : a + kScale k * b = m * oddPart n) :
    ∑ e ∈ (oddPart n).divisors,
      ((F.pairs (A.mul (grossTwistAt n e).C) (B.mul (grossTwistAt n e).C) a b).ncard : ℤ) =
        (((oddPart n).gcd b).divisors.card : ℤ) * (F.rawPairs A B a b).ncard := by
  simp_rw [F.pairs_twist]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _v ∈ (F.rawPairs_finite A B a b).toFinset,
        (((oddPart n).gcd b).divisors.card : ℤ) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have h := (F.rawPairs_finite A B a b).mem_toFinset.mp hv
      exact twist_count h.1 h.2 he
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm,
      Set.ncard_eq_toFinset_card _ (F.rawPairs_finite A B a b)]

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
