import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossLattice

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Divisibility by a ramified ideal can be tested on norms, even in an arbitrary
integral ideal lattice. The final lemma is the local dichotomy needed to
count gluings: two elements of equal reduced norm modulo p differ by a sign.
-/

section RamifiedIdeals
variable {n : ℕ} [hn : Fact (IsTunnellN n)]

omit hn in
lemma gross_star_mono {I J : Ideal (QuadRing n)} (h : I ≤ J) :
    starIdeal I ≤ starIdeal J := Ideal.map_mono h

omit hn in
lemma gross_star_mem {I : Ideal (QuadRing n)} {x : QuadRing n} (hx : x ∈ I) :
    star x ∈ starIdeal I :=
  Ideal.mem_map_of_mem (QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := quadA n) (b := quadB n) :
    QuadRing n →+* QuadRing n) hx

lemma gross_absNorm_star (I : Ideal (QuadRing n)) :
    Ideal.absNorm (starIdeal I) = Ideal.absNorm I := by
  by_cases hI : I = ⊥
  · simp [hI,starIdeal]
  have h := congrArg Ideal.absNorm (mul_starIdeal I hI)
  rw [map_mul, absNorm_span_natCast_quadRing, sq] at h
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)) h

lemma gross_le_ramPrime {p : ℕ} (hp : p.Prime) (hd : p ∣ oddPart n)
    {I : Ideal (QuadRing n)} (h : p ∣ Ideal.absNorm I) : I ≤ ramPrime (n := n) p hp hd := by
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_le
  let P := ramPrime (n := n) p hp hd
  obtain ⟨hmax,_,hsq,hstar,_⟩ := ramPrime_spec (n := n) hp hd
  have hmul : I * starIdeal I ≤ P := by
    rw [mul_starIdeal I hI]
    apply (Ideal.span_singleton_le_iff_mem P).mpr
    have hpP : (p : QuadRing n) ∈ P := by
      have hle : P ^ 2 ≤ P := by rw [sq]; exact Ideal.mul_le_left
      rw [hsq] at hle
      exact hle (Ideal.subset_span rfl)
    obtain ⟨q,hq⟩ := h
    rw [hq,Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpP
  rcases hmax.isPrime.mul_le.mp hmul with hle|hle
  · exact hle
  · have hs := gross_star_mono hle
    rw [starIdeal_starIdeal, hstar] at hs
    exact hs

/-- Every ideal whose norm divides the odd ramification product is determined
by that norm. The divisibility form also works when I is the zero ideal. -/
theorem gross_le_ramified {I J : Ideal (QuadRing n)}
    (hJ : Ideal.absNorm J ∣ oddPart n) (hIJ : Ideal.absNorm J ∣ Ideal.absNorm I) :
    I ≤ J := by
  generalize heq : Ideal.absNorm J = e at *
  induction e using Nat.strong_induction_on generalizing I J with
  | ind e ih =>
    have hep := Nat.pos_of_dvd_of_pos hJ (oddPart_pos hn.out)
    by_cases he : e = 1
    · have htop := Ideal.absNorm_eq_one_iff.mp (heq.trans he)
      rw [htop]
      exact le_top
    obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd he
    let P := ramPrime (n := n) p hp (hpe.trans hJ)
    have hP : Ideal.absNorm P = p := (ramPrime_spec hp (hpe.trans hJ)).2.1
    have h1 : I ≤ P := gross_le_ramPrime hp (hpe.trans hJ) (hpe.trans hIJ)
    have h2 : J ≤ P := gross_le_ramPrime hp (hpe.trans hJ) (by rwa [heq])
    obtain ⟨I',hi⟩ := Ideal.dvd_iff_le.mpr h1
    obtain ⟨J',hj⟩ := Ideal.dvd_iff_le.mpr h2
    have he' : p * Ideal.absNorm J' = e := by
      rw [hj,map_mul,hP] at heq
      exact heq
    have hlt : Ideal.absNorm J' < e := by
      have hpj : 0 < Ideal.absNorm J' := Nat.pos_of_ne_zero (by
        intro hz
        rw [hz,mul_zero] at he'
        omega)
      exact he' ▸ (show Ideal.absNorm J' < p * Ideal.absNorm J' from by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpj)
    have hdj : Ideal.absNorm J' ∣ oddPart n :=
      (show Ideal.absNorm J' ∣ e from ⟨p,by rw [mul_comm]; exact he'.symm⟩).trans hJ
    have hdij : Ideal.absNorm J' ∣ Ideal.absNorm I' := by
      rw [← he',hi,map_mul,hP] at hIJ
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hIJ
    have hle : I' ≤ J' := ih _ hlt rfl hdj hdij
    rw [hi,hj]
    exact Ideal.mul_mono le_rfl hle

lemma gross_ramified_unique {I J : Ideal (QuadRing n)}
    (hJ : Ideal.absNorm J ∣ oddPart n) (hIJ : Ideal.absNorm I = Ideal.absNorm J) :
    I = J := by
  have hI : Ideal.absNorm I ∣ oddPart n := hIJ.symm ▸ hJ
  exact le_antisymm (gross_le_ramified hJ (dvd_of_eq hIJ.symm))
    (gross_le_ramified hI (dvd_of_eq hIJ))

lemma gross_norm_dvd_of_mem {I : Ideal (QuadRing n)} {x : QuadRing n} (hx : x ∈ I) :
    Ideal.absNorm I ∣ x.norm.natAbs := by
  rw [← absNorm_span_singleton_quadRing]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr hx)

lemma gross_mem_ramified_mul_iff {I J : Ideal (QuadRing n)} (hI : I ≠ ⊥)
    (hJ : Ideal.absNorm J ∣ oddPart n) {x : QuadRing n} (hx : x ∈ I) :
    x ∈ J * I ↔ Ideal.absNorm I * Ideal.absNorm J ∣ x.norm.natAbs := by
  constructor
  · intro h
    rw [mul_comm, ← map_mul]
    exact gross_norm_dvd_of_mem h
  · intro h
    obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hx)
    rw [← absNorm_span_singleton_quadRing,hL,map_mul] at h
    have hIp := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
    have hle : L ≤ J := gross_le_ramified hJ (Nat.dvd_of_mul_dvd_mul_left hIp h)
    rw [← Ideal.span_singleton_le_iff_mem,hL,mul_comm J I]
    exact Ideal.mul_mono le_rfl hle

lemma gross_mem_ramified_iff {J : Ideal (QuadRing n)}
    (hJ : Ideal.absNorm J ∣ oddPart n) {x : QuadRing n} :
    x ∈ J ↔ Ideal.absNorm J ∣ x.norm.natAbs := by
  refine ⟨gross_norm_dvd_of_mem,fun h => ?_⟩
  rw [← absNorm_span_singleton_quadRing] at h
  exact (Ideal.span_singleton_le_iff_mem J).mp (gross_le_ramified hJ h)

lemma gross_star_sub_mem (x : QuadRing n) : x - star x ∈ ramOddIdeal (n := n) := by
  have he : (x - star x).norm = (quadDisc n : ℤ) * x.im ^ 2 := by
    have h := quadRing_four_mul_norm (x - star x)
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    rw [h]
    ring
  rw [gross_mem_ramified_iff (by rw [absNorm_ramOddIdeal]), absNorm_ramOddIdeal,
    he, Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_of_dvd_left oddPart_dvd_quadDisc _

end RamifiedIdeals

section LocalSigns

variable {n : ℕ} [hn : Fact (IsTunnellN n)]

omit hn in
lemma gross_mul_star (x : QuadRing n) : x * star x = (x.norm : QuadRing n) := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact eq_intCast _ _

lemma gross_product_factor {I : Ideal (QuadRing n)} (hI : I ≠ ⊥)
    {y z : QuadRing n} (hy : y ∈ I) (hz : z ∈ I) :
    ∃ t : QuadRing n, y * star z = (Ideal.absNorm I : QuadRing n) * t := by
  have hm := Ideal.mul_mem_mul hy (gross_star_mem hz)
  rw [mul_starIdeal I hI,Ideal.mem_span_singleton] at hm
  exact hm

lemma gross_ramified_sign {I : Ideal (QuadRing n)} (hI : I ≠ ⊥)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ oddPart n)
    {y z : QuadRing n} (hy : y ∈ I) (hz : z ∈ I)
    (hcong : (Ideal.absNorm I : ℤ) * (p : ℤ) ∣ y.norm - z.norm) :
    y - z ∈ ramPrime (n := n) p hp hd * I ∨
    y + z ∈ ramPrime (n := n) p hp hd * I := by
  let P := ramPrime (n := n) p hp hd
  have hpN : Ideal.absNorm P = p := (ramPrime_spec hp hd).2.1
  have hpD : Ideal.absNorm P ∣ oddPart n := hpN.symm ▸ hd
  have hpP : (p : QuadRing n) ∈ P := by
    have hl : P ^ 2 ≤ P := by rw [sq]; exact Ideal.mul_le_left
    rw [(ramPrime_spec hp hd).2.2.1] at hl
    exact hl (Ideal.subset_span rfl)
  obtain ⟨t,ht⟩ := gross_product_factor hI hy hz
  have ht' : z * star y = (Ideal.absNorm I : QuadRing n) * star t := by
    have hh := congrArg star ht
    simpa only [star_mul, star_star, star_natCast, mul_comm (star t)] using hh
  have htP : t - star t ∈ P := by
    have hs : ramOddIdeal (n := n) ≤ P :=
      gross_le_ramPrime hp hd (by rw [absNorm_ramOddIdeal]; exact hd)
    exact hs (gross_star_sub_mem t)
  obtain ⟨r,hr⟩ := hcong
  have hN : (y.norm : QuadRing n) - (z.norm : QuadRing n) =
      (Ideal.absNorm I : QuadRing n) * (p : QuadRing n) * (r : QuadRing n) := by
    exact_mod_cast congrArg (fun a : ℤ => (a : QuadRing n)) hr
  have hm : (y - z) * star (y + z) ∈ P * (I * starIdeal I) := by
    rw [mul_starIdeal I hI, mul_comm P, Ideal.mem_span_singleton_mul]
    refine ⟨(p : QuadRing n) * (r : QuadRing n) + (t - star t),
      P.add_mem (Ideal.mul_mem_right _ _ hpP) htP,?_⟩
    rw [star_add, sub_mul, mul_add y, mul_add z, gross_mul_star, gross_mul_star, ht, ht']
    linear_combination -hN
  have hmN := gross_norm_dvd_of_mem hm
  rw [map_mul, map_mul, gross_absNorm_star, hpN, map_mul, QuadraticAlgebra.norm_star,
    Int.natAbs_mul] at hmN
  have hm₁ := I.sub_mem hy hz
  have hm₂ := I.add_mem hy hz
  obtain ⟨a,ha⟩ := gross_norm_dvd_of_mem hm₁
  obtain ⟨b,hb⟩ := gross_norm_dvd_of_mem hm₂
  rw [ha,hb,mul_comm p,mul_mul_mul_comm (Ideal.absNorm I) a] at hmN
  have hIp := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hdvd := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hIp hIp) hmN
  rcases hp.dvd_mul.mp hdvd with hpa|hpb
  · left
    rw [gross_mem_ramified_mul_iff hI hpD hm₁,ha,hpN]
    exact Nat.mul_dvd_mul_left _ hpa
  · right
    rw [gross_mem_ramified_mul_iff hI hpD hm₂,hb,hpN]
    exact Nat.mul_dvd_mul_left _ hpb

end LocalSigns

end Conjectures.MathEncyclopedia.TunnellConverseOdd
