import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossLocal

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Exact number of twists gluing a fixed pair of points. The norm equation
forces at least one local choice. Both signs work precisely at primes in
the gcd with the second shell index.
-/

section Norms

variable {n : ℕ} [hn : Fact (IsTunnellN n)] {I : Ideal (QuadRing n)}
  {a : ℕ} {x : QuadRing n}

lemma grossShell_norm (hx : x ∈ grossShell I a) :
    x.norm = (Ideal.absNorm I : ℤ) * a := by
  rw [← Int.natAbs_of_nonneg (quadRing_norm_nonneg x),hx.2,Nat.cast_mul]

lemma gross_ideal_norm_dvd (hx : x ∈ I) : (Ideal.absNorm I : ℤ) ∣ x.norm :=
  Int.natCast_dvd.mpr (gross_norm_dvd_of_mem hx)

lemma grossTwist_exists_all (n : ℕ) [hn' : Fact (IsTunnellN n)] (e : ℕ) :
    Nonempty (GrossTwist n e) := by
  obtain ⟨D⟩ := grossTwist_nonempty (Nat.gcd_dvd_left (oddPart n) e)
  refine ⟨⟨D.C,D.γ,D.span,?_⟩⟩
  intro p hp hd
  have hpe : p ∣ (oddPart n).gcd e ↔ p ∣ e :=
    ⟨fun h => h.trans (Nat.gcd_dvd_right _ _), Nat.dvd_gcd hd⟩
  simpa only [hpe] using D.sign hp hd

noncomputable def grossTwistAt (n : ℕ) [Fact (IsTunnellN n)] (e : ℕ) : GrossTwist n e :=
  Classical.choice (grossTwist_exists_all n e)

end Norms

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [hn : Fact (IsTunnellN n)] {F : GrossFrame k n}
  {A B : GrossRep n} {x y z : QuadRing n} {a b m : ℕ}

lemma shell_norm_sum (F : GrossFrame k n) (hx : x ∈ grossShell (A.X B) a)
    (hy : y ∈ grossShell (F.Y A B) b) :
    x.norm * F.w.norm + y.norm =
      (oddPart n : ℤ) * F.w.norm * (A.q * B.q : ℤ) * (a + (kScale k : ℤ) * b) := by
  rw [grossShell_norm hx,grossShell_norm hy,A.X_norm,F.Y_norm,F.T_norm,F.absNorm_J]
  push_cast
  rw [abs_of_pos F.w_pos]
  ring

lemma shell_norm_congr (hx : x ∈ grossShell (A.X B) a) (hy : y ∈ grossShell (F.Y A B) b)
    (hz : F.Glued x z) (he : a + kScale k * b = m * oddPart n) :
    (Ideal.absNorm F.T : ℤ) * (oddPart n : ℤ) ∣ y.norm - z.norm := by
  have hyn : (Ideal.absNorm F.T : ℤ) ∣ y.norm := gross_ideal_norm_dvd (Ideal.mul_le_left hy.1)
  have hzn : (Ideal.absNorm F.T : ℤ) ∣ z.norm := gross_ideal_norm_dvd hz.mem.2
  obtain ⟨r,hr⟩ := dvd_sub hyn hzn
  obtain ⟨u,hu⟩ := hz
  have hsum := F.shell_norm_sum hx hy
  have hei : (a : ℤ) + (kScale k : ℤ) * b = (m : ℤ) * (oddPart n : ℤ) := by exact_mod_cast he
  rw [hei] at hsum
  have heq : (kScale k : ℤ) * (y.norm - z.norm) =
      (Ideal.absNorm F.T : ℤ) * ((oddPart n : ℤ) * ((m : ℤ) * (A.q * B.q : ℤ) - u.norm)) := by
    rw [F.T_norm,F.absNorm_J]
    push_cast
    rw [abs_of_pos F.w_pos]
    linear_combination (kScale k : ℤ) * (hsum - hu.norm)
  rw [hr,mul_left_comm] at heq
  have hN : (Ideal.absNorm F.T : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr F.T_ne)
  have hdiv : (oddPart n : ℤ) ∣ (kScale k : ℤ) * r := ⟨_,mul_left_cancel₀ hN heq⟩
  have hc := (grossScale_coprime k (oddPart_odd hn.out)).symm.isCoprime
  rw [hr]
  exact mul_dvd_mul_left _ (hc.dvd_of_dvd_mul_left hdiv)

lemma shell_signs (hx : x ∈ grossShell (A.X B) a) (hy : y ∈ grossShell (F.Y A B) b)
    (hz : F.Glued x z) (he : a + kScale k * b = m * oddPart n)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ oddPart n) :
    (p ∣ grossResidue F.T (y + z) ∨ p ∣ grossResidue F.T (y - z)) ∧
    (p ∣ grossResidue F.T (y + z) ∧ p ∣ grossResidue F.T (y - z) ↔ p ∣ b) := by
  have hyT : y ∈ F.T := Ideal.mul_le_left hy.1
  have hzT : z ∈ F.T := hz.mem.2
  rw [← gross_prime_mem_iff F.T_ne hp hd (F.T.add_mem hyT hzT),
    ← gross_prime_mem_iff F.T_ne hp hd (F.T.sub_mem hyT hzT)]
  let P := ramPrime (n := n) p hp hd * F.T
  have hall : y + z ∈ P ∨ y - z ∈ P :=
    (gross_ramified_sign F.T_ne hp hd hyT hzT
      ((mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mpr hd)).trans
        (shell_norm_congr hx hy hz he))).symm
  have hmem : y ∈ P ↔ p ∣ b := by
    have hres : grossResidue F.T y = A.q * B.q * b := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
        (Ideal.absNorm_eq_zero_iff.not.mpr F.T_ne))
      rw [grossResidue_mul hyT,hy.2,F.Y_norm,mul_assoc]
    have hc := (A.coprime.mul_left B.coprime).symm.coprime_dvd_left hd
    rw [gross_prime_mem_iff F.T_ne hp hd hyT,hres]
    exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  refine ⟨hall,?_⟩
  rw [← hmem]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hc := (Nat.coprime_two_left.mpr (oddPart_odd hn.out)).coprime_dvd_right hd
    apply (gross_prime_cancel hp hd hc hyT).mp
    have heq : ((2 : ℕ) : QuadRing n) * y = (y + z) + (y - z) := by push_cast; ring
    rw [heq]
    exact P.add_mem h₁ h₂
  · intro h
    have hyy := P.add_mem h h
    rcases hall with h₁|h₂
    · exact ⟨h₁,by convert P.sub_mem hyy h₁ using 1; abel⟩
    · exact ⟨by convert P.sub_mem hyy h₂ using 1; abel,h₂⟩

open scoped Classical

theorem twist_count (hx : x ∈ grossShell (A.X B) a) (hy : y ∈ grossShell (F.Y A B) b)
    (he : a + kScale k * b = m * oddPart n) :
    ∑ e ∈ (oddPart n).divisors,
      (if F.Glued (((grossTwistAt n e).C.q : QuadRing n) * x) ((grossTwistAt n e).γ * y)
        then (1 : ℤ) else 0) = ((oddPart n).gcd b).divisors.card := by
  obtain ⟨z,hz⟩ := F.exists_glued (Ideal.mul_le_left hx.1)
  have hyT : y ∈ F.T := Ideal.mul_le_left hy.1
  have ht := grossSignOK_count (oddPart_squarefree hn.out)
    (fun _ hp hd => (shell_signs hx hy hz he hp hd).1)
    (fun _ hp hd => (shell_signs hx hy hz he hp hd).2)
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) ht
  simp only [twist_glued_iff (grossTwistAt n e) hyT hz]

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
