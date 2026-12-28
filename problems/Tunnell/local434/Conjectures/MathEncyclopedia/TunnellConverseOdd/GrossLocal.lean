import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossTwist
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossSignCount

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Reduce the simultaneous twist condition to divisibility of two normalized
norms. Only the odd primes enter, including when 2 ramifies in the order.
-/

section LocalMembership

variable {n : ℕ} [hn : Fact (IsTunnellN n)]
  {I : Ideal (QuadRing n)} {x y z : QuadRing n}

noncomputable def grossResidue (I : Ideal (QuadRing n)) (x : QuadRing n) :=
  x.norm.natAbs / Ideal.absNorm I

lemma grossResidue_mul (hx : x ∈ I) :
    Ideal.absNorm I * grossResidue I x = x.norm.natAbs :=
  Nat.mul_div_cancel' (gross_norm_dvd_of_mem hx)

omit hn in
lemma gross_mul_mem_cancel {r s : ℕ} (hc : r.Coprime s)
    (hr : (r : QuadRing n) * x ∈ I) (hs : (s : QuadRing n) * x ∈ I) : x ∈ I := by
  obtain ⟨a,b,hab⟩ := hc.isCoprime
  have h : (a : QuadRing n) * (r : QuadRing n) + (b : QuadRing n) * (s : QuadRing n) = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : QuadRing n)) hab
  have hm := I.add_mem (I.mul_mem_left (a : QuadRing n) hr) (I.mul_mem_left (b : QuadRing n) hs)
  rwa [← mul_assoc,← mul_assoc,← add_mul,h,one_mul] at hm

lemma gross_ram_mem_iff {J : Ideal (QuadRing n)} (hI : I ≠ ⊥)
    (hJ : Ideal.absNorm J ∣ oddPart n) (hx : x ∈ I) :
    x ∈ J * I ↔ Ideal.absNorm J ∣ grossResidue I x := by
  rw [gross_mem_ramified_mul_iff hI hJ hx,← grossResidue_mul hx]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero
    (Ideal.absNorm_eq_zero_iff.not.mpr hI)),Nat.mul_dvd_mul_left _⟩

lemma gross_prime_mem_iff (hI : I ≠ ⊥) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ oddPart n) (hx : x ∈ I) :
    x ∈ ramPrime p hp hd * I ↔ p ∣ grossResidue I x := by
  have hP : Ideal.absNorm (ramPrime p hp hd) = p := (ramPrime_spec hp hd).2.1
  rw [gross_ram_mem_iff hI (hP.symm ▸ hd) hx,hP]

lemma gross_ram_mem_local (hI : I ≠ ⊥) (hx : x ∈ I) :
    x ∈ ramOddIdeal * I ↔ ∀ p : ℕ, ∀ (hp : p.Prime) (hd : p ∣ oddPart n),
      x ∈ ramPrime p hp hd * I := by
  rw [gross_ram_mem_iff hI (by rw [absNorm_ramOddIdeal]) hx,absNorm_ramOddIdeal]
  exact ⟨fun H p hp hd => (gross_prime_mem_iff hI hp hd hx).mpr (hd.trans H),
    fun H => gross_dvd_of_primes (oddPart_squarefree hn.out) fun p hp hd =>
      (gross_prime_mem_iff hI hp hd hx).mp (H p hp hd)⟩

lemma gross_prime_cancel {p q : ℕ} (hp : p.Prime) (hd : p ∣ oddPart n)
    (hc : q.Coprime p) (hx : x ∈ I) :
    (q : QuadRing n) * x ∈ ramPrime p hp hd * I ↔ x ∈ ramPrime p hp hd * I := by
  have hpP : (p : QuadRing n) ∈ ramPrime p hp hd := by
    have hle : (ramPrime p hp hd) ^ 2 ≤ ramPrime p hp hd := by
      rw [sq]; exact Ideal.mul_le_left
    rw [(ramPrime_spec hp hd).2.2.1] at hle
    exact hle (Ideal.subset_span rfl)
  exact ⟨fun h => gross_mul_mem_cancel hc h (Ideal.mul_mem_mul hpP hx),
    fun h => Ideal.mul_mem_left _ _ h⟩

omit hn in
lemma gross_mem_congr (h : x - y ∈ I) : x ∈ I ↔ y ∈ I := by
  exact ⟨fun hx => by simpa using I.sub_mem hx h,
    fun hy => by simpa using I.add_mem h hy⟩

lemma GrossTwist.local_iff {e : ℕ} (D : GrossTwist n e) (hI : I ≠ ⊥)
    (hy : y ∈ I) (hz : z ∈ I) {p : ℕ} (hp : p.Prime) (hd : p ∣ oddPart n) :
    D.γ * y - (D.C.q : QuadRing n) * z ∈ ramPrime p hp hd * I ↔
      if p ∣ e then p ∣ grossResidue I (y + z) else p ∣ grossResidue I (y - z) := by
  have hs := D.sign hp hd
  have hc := D.C.coprime.coprime_dvd_right hd
  by_cases hpe : p ∣ e
  · rw [ite_eq_left hpe] at hs ⊢
    rw [← gross_prime_mem_iff hI hp hd (I.add_mem hy hz),
      ← gross_prime_cancel hp hd hc (I.add_mem hy hz)]
    have hnq : -(D.C.q : QuadRing n) * (y + z) ∈ ramPrime p hp hd * I ↔
        (D.C.q : QuadRing n) * (y + z) ∈ ramPrime p hp hd * I := by
      rw [neg_mul,Submodule.neg_mem_iff]
    rw [← hnq]
    apply gross_mem_congr
    convert Ideal.mul_mem_mul hs hy using 1
    ring
  · rw [ite_eq_right hpe] at hs ⊢
    rw [← gross_prime_mem_iff hI hp hd (I.sub_mem hy hz),
      ← gross_prime_cancel hp hd hc (I.sub_mem hy hz)]
    apply gross_mem_congr
    convert Ideal.mul_mem_mul hs hy using 1
    ring

end LocalMembership

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] {F : GrossFrame k n}
  {x y z : QuadRing n}

theorem twist_glued_iff {e : ℕ} (D : GrossTwist n e) (hy : y ∈ F.T) (hz : F.Glued x z) :
    F.Glued ((D.C.q : QuadRing n) * x) (D.γ * y) ↔
      GrossSignOK (oddPart n) (grossResidue F.T (y + z)) (grossResidue F.T (y - z)) e := by
  have hz' : z ∈ F.T := hz.mem.2
  rw [F.glued_iff_sub_mem (hz.left (D.C.q : QuadRing n)),← ramOddIdeal_sq,
    sq,mul_assoc,gross_ram_mem_local F.T_ne (F.T.sub_mem
      (F.T.mul_mem_left _ hy) (F.T.mul_mem_left _ hz'))]
  exact forall_congr' fun _ => forall_congr' fun hp => forall_congr' fun hd =>
    D.local_iff F.T_ne hy hz' hp hd

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
