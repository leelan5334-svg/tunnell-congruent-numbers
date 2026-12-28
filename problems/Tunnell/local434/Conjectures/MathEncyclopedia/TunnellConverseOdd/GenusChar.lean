import Mathlib.Tactic
import Conjectures.MathEncyclopedia.TunnellConverseOdd.QuadInt

/- Adapted from Mathlib fc4f59e5, RingTheory/DedekindDomain/Factorization,
   Apache-2.0, to supply the representative lemma on this older version. -/
section
open scoped nonZeroDivisors
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- In a Dedekind domain, every ideal class contains an integral ideal coprime to a given nonzero
ideal `J`. -/
theorem ClassGroup.exists_mk0_eq_and_isCoprime (C : ClassGroup R) {J : Ideal R} (hJ : J ≠ ⊥) :
    ∃ I : (Ideal R)⁰, mk0 I = C ∧ IsCoprime (I : Ideal R) J := by
  simp only [Ideal.isCoprime_iff_sup_eq]
  obtain rfl | hJ_ne := eq_or_ne J ⊤
  · obtain ⟨I, rfl⟩ := mk0_surjective C
    exact ⟨I, rfl, by simp⟩
  obtain ⟨I₀, hI₀⟩ := mk0_surjective C⁻¹
  have hI₀_nz := nonZeroDivisors.coe_ne_zero I₀
  obtain ⟨a, ha⟩ := exists_sup_span_eq (Ideal.mul_le_left : I₀.1 * J ≤ I₀) (mul_ne_zero hI₀_nz hJ)
  have ha₀ : a ≠ 0 := by
    intro rfl
    exact hJ_ne (mul_left_cancel₀ hI₀_nz (by simpa using ha))
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq ha)
  rw [hI, ← Ideal.mul_sup, mul_eq_left₀ hI₀_nz, Ideal.one_eq_top, sup_comm] at ha
  refine ⟨⟨I, mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_, ha⟩
  · contrapose! ha
    rw [ha]
    change (⊥ : Ideal R) ⊔ J ≠ ⊤
    rwa [bot_sup_eq]
  · rw [← inv_inv C, ← hI₀]
    exact mk0_eq_mk0_inv_iff.mpr ⟨a, ha₀, by rw [mul_comm, ← hI]⟩
end

/-!
# Genus Characters on `ClassGroup (QuadRing n)`

For `n` satisfying `IsTunnellN n` (`Squarefree n ∧ n % 8 ∈ {1, 2, 3}`), this file proves:
1. The completely multiplicative function `tildeChi n e m ∈ {±1}` satisfying
   `rDivisor (quadDisc n) (signedOdd e) m = tildeChi n e m * rDivisor (quadDisc n) 1 m`
   for every `e ∣ oddPart n` and `m ≥ 1`.
2. Elementary quadratic-reciprocity proof that `tildeChi n e m = 1` whenever
   `4 * m = u^2 + quadDisc n * v^2`.
3. Well-definedness of genus characters `genusChar n e he : ClassGroup (QuadRing n) →* ℤˣ`
   satisfying `(genusChar n e he (ClassGroup.mk0 I) : ℤ) = tildeChi n e (Ideal.absNorm I)`,
   their symmetric-difference multiplicativity, complementary equality for `n % 8 = 3`,
   and the weighted ideal-class norm sum `∑ C, χ_e(C) * idealCountInClass C m = rDivisor D (signedOdd e) m`.
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open scoped nonZeroDivisors

/-! ### Section 1: Arithmetic of Discriminant Split `(d₁, d₂)` and `tildeChi` -/

section TildeChi

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

/-- Prime value of the genus character `χ_e` on a rational prime `q`:
`(signedOdd e / q)` if `q ∤ e`, and `((-D / signedOdd e) / q)` if `q ∣ e`. -/
def tildeChiPrime (n e q : ℕ) : ℤ :=
  if q ∣ e then kron (-(quadDisc n : ℤ) / signedOdd e) q else kron (signedOdd e) q

/-- Completely multiplicative extension `tildeChi n e m` for `m ≥ 1` (`0` at `m = 0`). -/
def tildeChi (n e m : ℕ) : ℤ :=
  if m = 0 then 0 else ∏ q ∈ m.primeFactors, (tildeChiPrime n e q) ^ (m.factorization q)

omit hnFact in
lemma tildeChi_zero (e : ℕ) : tildeChi n e 0 = 0 := by simp [tildeChi]

omit hnFact in
lemma tildeChi_one (e : ℕ) : tildeChi n e 1 = 1 := by simp [tildeChi]

omit hnFact in
lemma tildeChi_prime {e q : ℕ} (hq : q.Prime) : tildeChi n e q = tildeChiPrime n e q := by
  simp [tildeChi, hq.ne_zero, Nat.Prime.primeFactors hq, Nat.Prime.factorization_self hq]

omit hnFact in
lemma tildeChi_mul (e : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tildeChi n e (a * b) = tildeChi n e a * tildeChi n e b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [tildeChi, ha, hb, hab, ↓reduceIte]
  rw [Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb]
  have hsub : ∀ {x : ℕ} {s : Finset ℕ}, x ≠ 0 → x.primeFactors ⊆ s →
      ∏ q ∈ s, (tildeChiPrime n e q) ^ (x.factorization q) =
        ∏ q ∈ x.primeFactors, (tildeChiPrime n e q) ^ (x.factorization q) := by
    intro x s hx hs
    symm
    refine Finset.prod_subset hs fun q _ hq => ?_
    have hf0 : x.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hq
    rw [hf0, pow_zero]
  have hrew : ∏ q ∈ a.primeFactors ∪ b.primeFactors,
      (tildeChiPrime n e q) ^ ((a.factorization + b.factorization) q) =
      (∏ q ∈ a.primeFactors ∪ b.primeFactors, (tildeChiPrime n e q) ^ (a.factorization q)) *
      (∏ q ∈ a.primeFactors ∪ b.primeFactors, (tildeChiPrime n e q) ^ (b.factorization q)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Finsupp.add_apply, pow_add]
  rw [hrew, hsub ha Finset.subset_union_left, hsub hb Finset.subset_union_right]

omit hnFact in
lemma tildeChi_pow (e : ℕ) {a : ℕ} (ha : a ≠ 0) (k : ℕ) :
    tildeChi n e (a ^ k) = (tildeChi n e a) ^ k := by
  induction k with
  | zero => simp [tildeChi_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, tildeChi_mul e (pow_ne_zero k ha) ha, ih]

lemma odd_of_dvd_oddPart {e : ℕ} (he : e ∣ oddPart n) : Odd e :=
  Odd.of_dvd_nat (oddPart_odd hnFact.out) he

lemma pos_of_dvd_oddPart {e : ℕ} (he : e ∣ oddPart n) : 0 < e :=
  Nat.pos_of_dvd_of_pos he (oddPart_pos hnFact.out)

lemma squarefree_of_dvd_oddPart {e : ℕ} (he : e ∣ oddPart n) : Squarefree e :=
  (oddPart_squarefree hnFact.out).squarefree_of_dvd he

lemma dvd_quadDisc_of_dvd_oddPart {e : ℕ} (he : e ∣ oddPart n) : e ∣ quadDisc n :=
  he.trans (oddPart_dvd_quadDisc (n := n))

lemma coprime_div_quadDisc_of_dvd_oddPart {e : ℕ} (he : e ∣ oddPart n) :
    e.Coprime (quadDisc n / e) := by
  have he_odd : Odd e := odd_of_dvd_oddPart he
  have hD_dvd : e ∣ quadDisc n := dvd_quadDisc_of_dvd_oddPart he
  refine Nat.coprime_of_dvd fun p hp hpe hpD => ?_
  have hp_odd : Odd p := Odd.of_dvd_nat he_odd hpe
  have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hp_sq_D : p ^ 2 ∣ quadDisc n := by
    have hmul : e * (quadDisc n / e) = quadDisc n := Nat.mul_div_cancel' hD_dvd
    rw [← hmul, sq]
    exact mul_dvd_mul hpe hpD
  have hp_sq_n : p ^ 2 ∣ n := by
    unfold quadDisc at hp_sq_D
    split_ifs at hp_sq_D
    · exact hp_sq_D
    · have hcop : (p ^ 2).Coprime 4 := by
        have h1 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
        have h2 : (p ^ 2).Coprime (2 ^ 2) := (h1.pow_left 2).pow_right 2
        simpa using h2
      exact hcop.dvd_of_dvd_mul_left hp_sq_D
  exact hp.not_isUnit (hnFact.out.1 p (by simpa [sq] using hp_sq_n))

lemma signedOdd_ne_zero {e : ℕ} (he : 0 < e) : signedOdd e ≠ 0 := by
  unfold signedOdd; split_ifs <;> omega

lemma signedOdd_natAbs (e : ℕ) : (signedOdd e).natAbs = e := by
  unfold signedOdd; split_ifs <;> simp

lemma signedOdd_dvd_neg_quadDisc {e : ℕ} (he : e ∣ oddPart n) :
    signedOdd e ∣ -(quadDisc n : ℤ) := by
  have hd : (e : ℤ) ∣ (quadDisc n : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_quadDisc_of_dvd_oddPart he)
  unfold signedOdd
  split_ifs
  · exact dvd_neg.mpr hd
  · exact neg_dvd.mpr (dvd_neg.mpr hd)

lemma signedOdd_mul_d2 {e : ℕ} (he : e ∣ oddPart n) :
    signedOdd e * (-(quadDisc n : ℤ) / signedOdd e) = -(quadDisc n : ℤ) :=
  Int.mul_ediv_cancel' (signedOdd_dvd_neg_quadDisc he)

lemma d2_natAbs {e : ℕ} (he : e ∣ oddPart n) :
    (-(quadDisc n : ℤ) / signedOdd e).natAbs = quadDisc n / e := by
  have he_pos : 0 < e := pos_of_dvd_oddPart he
  have hmul : (signedOdd e).natAbs * (-(quadDisc n : ℤ) / signedOdd e).natAbs =
      (-(quadDisc n : ℤ)).natAbs := by
    rw [← Int.natAbs_mul, signedOdd_mul_d2 he]
  rw [signedOdd_natAbs, Int.natAbs_neg, Int.natAbs_natCast] at hmul
  have hmul2 : e * (quadDisc n / e) = quadDisc n := Nat.mul_div_cancel' (dvd_quadDisc_of_dvd_oddPart he)
  exact Nat.eq_of_mul_eq_mul_left he_pos (hmul.trans hmul2.symm)

/-- Explicit formula for the complementary factor `d₂ = -D / signedOdd e`. -/
lemma d2_eq_explicit {e : ℕ} (he : e ∣ oddPart n) :
    -(quadDisc n : ℤ) / signedOdd e =
      if n % 8 = 3 then signedOdd (oddPart n / e)
      else if n % 8 = 1 then -4 * signedOdd (oddPart n / e)
      else -8 * signedOdd (oddPart n / e) := by
  have he_pos : 0 < e := pos_of_dvd_oddPart he
  have hd1_ne : signedOdd e ≠ 0 := signedOdd_ne_zero he_pos
  have he_odd : Odd e := odd_of_dvd_oddPart he
  have hq_odd : Odd (oddPart n / e) := by
    have hmul : e * (oddPart n / e) = oddPart n := Nat.mul_div_cancel' he
    exact (Nat.odd_mul.mp (hmul.symm ▸ oddPart_odd hnFact.out)).2
  have hsmul : signedOdd e * signedOdd (oddPart n / e) = signedOdd (oddPart n) := by
    rw [← signedOdd_mul he_odd hq_odd, Nat.mul_div_cancel' he]
  apply mul_left_cancel₀ hd1_ne
  rw [signedOdd_mul_d2 he]
  rcases hnFact.out.2 with h1 | h2 | h3
  · have hodd : oddPart n = n := by simp [oddPart]; omega
    have hD : quadDisc n = 4 * n := by simp [quadDisc]; omega
    have hsn : signedOdd (oddPart n) = (n : ℤ) := by
      rw [hodd]; unfold signedOdd; simp [show n % 4 = 1 by omega]
    have hne3 : n % 8 ≠ 3 := by omega
    rw [hD, ite_eq_right_iff.mpr (fun h => absurd h hne3), ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    push_cast
    linear_combination 4 * hsmul + 4 * hsn
  · have hodd : oddPart n = n / 2 := by simp [oddPart]; omega
    have hD : quadDisc n = 4 * n := by simp [quadDisc]; omega
    have hsn : signedOdd (oddPart n) = ((n / 2 : ℕ) : ℤ) := by
      rw [hodd]; unfold signedOdd; simp [show (n / 2) % 4 = 1 by omega]
    have h8 : (8 : ℤ) * ((n / 2 : ℕ) : ℤ) = (4 * n : ℤ) := by omega
    have hne3 : n % 8 ≠ 3 := by omega
    have hne1 : n % 8 ≠ 1 := by omega
    rw [hD, ite_eq_right_iff.mpr (fun h => absurd h hne3), ite_eq_right_iff.mpr (fun h => absurd h hne1)]
    push_cast
    linear_combination 8 * hsmul + 8 * hsn + h8
  · have hodd : oddPart n = n := by simp [oddPart]; omega
    have hD : quadDisc n = n := by simp [quadDisc, h3]
    have hsn : signedOdd (oddPart n) = -(n : ℤ) := by
      rw [hodd]; unfold signedOdd; simp [show n % 4 ≠ 1 by omega]
    rw [hD, ite_eq_left_iff.mpr (fun h => absurd h3 h), hsmul, hsn]

lemma tildeChiPrime_eq_one_or_neg_one {e q : ℕ} (he : e ∣ oddPart n) (hq : q.Prime) :
    tildeChiPrime n e q = 1 ∨ tildeChiPrime n e q = -1 := by
  have he_odd : Odd e := odd_of_dvd_oddPart he
  unfold tildeChiPrime
  split_ifs with hqe
  · have hq_odd : Odd q := Odd.of_dvd_nat he_odd hqe
    have hq2 : q ≠ 2 := by rcases hq_odd with ⟨k, rfl⟩; omega
    rw [kron_prime_odd _ hq hq2]
    have : Fact q.Prime := ⟨hq⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    apply legendreSym.eq_one_or_neg_one q
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hq_dvd_nat : q ∣ (-(quadDisc n : ℤ) / signedOdd e).natAbs := Int.natCast_dvd.mp h0
    rw [d2_natAbs he] at hq_dvd_nat
    have hcop := coprime_div_quadDisc_of_dvd_oddPart he
    exact hq.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqe hq_dvd_nat)))
  · by_cases hq2 : q = 2
    · subst hq2
      rw [kron_two]; unfold kronTwo
      have hd1_odd : (signedOdd e) % 2 ≠ 0 := by
        unfold signedOdd; rcases he_odd with ⟨k, rfl⟩; split_ifs <;> omega
      simp only [hd1_odd, ↓reduceIte]
      split_ifs <;> simp
    · rw [kron_prime_odd _ hq hq2]
      have : Fact q.Prime := ⟨hq⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      apply legendreSym.eq_one_or_neg_one q
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have hq_dvd_nat : q ∣ (signedOdd e).natAbs := Int.natCast_dvd.mp h0
      rw [signedOdd_natAbs] at hq_dvd_nat
      exact hqe hq_dvd_nat

lemma tildeChiPrime_sq {e q : ℕ} (he : e ∣ oddPart n) (hq : q.Prime) :
    (tildeChiPrime n e q) ^ 2 = 1 := by
  rcases tildeChiPrime_eq_one_or_neg_one he hq with h | h <;> rw [h] <;> norm_num

lemma tildeChi_eq_one_or_neg_one {e m : ℕ} (he : e ∣ oddPart n) (hm : m ≠ 0) :
    tildeChi n e m = 1 ∨ tildeChi n e m = -1 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm
  | one => left; exact tildeChi_one e
  | prime_pow q k hq hk =>
    rw [tildeChi_pow e hq.ne_zero, tildeChi_prime hq]
    rcases tildeChiPrime_eq_one_or_neg_one he hq with h | h
    · left; rw [h, one_pow]
    · rw [h]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · left; rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      · right; rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
  | coprime a b ha hb hcop iha ihb =>
    rw [tildeChi_mul e (by omega) (by omega)]
    rcases iha (by omega) with h1 | h1 <;> rcases ihb (by omega) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num

lemma tildeChi_sq_eq_one {e m : ℕ} (he : e ∣ oddPart n) (hm : m ≠ 0) :
    (tildeChi n e m) ^ 2 = 1 := by
  rcases tildeChi_eq_one_or_neg_one he hm with h | h <;> rw [h] <;> norm_num

omit hnFact in
lemma tildeChi_eq_kron_of_coprime {e m : ℕ} (hm : m ≠ 0) (hcop : m.Coprime e) :
    tildeChi n e m = kron (signedOdd e) m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm
  | one => simp [tildeChi_one]
  | prime_pow q k hq hk =>
    rw [tildeChi_pow e hq.ne_zero, tildeChi_prime hq, kron_pow _ hq.ne_zero]
    congr 1
    have hqdvd : ¬(q ∣ e) := by
      intro hqe
      have hq1 : q ∣ (q ^ k).gcd e := Nat.dvd_gcd (dvd_pow_self q hk.ne') hqe
      rw [hcop.gcd_eq_one] at hq1
      exact hq.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp hq1))
    simp [tildeChiPrime, hqdvd]
  | coprime a b ha hb hcop_ab iha ihb =>
    have hca : a.Coprime e := hcop.coprime_dvd_left (dvd_mul_right a b)
    have hcb : b.Coprime e := hcop.coprime_dvd_left (dvd_mul_left b a)
    rw [tildeChi_mul e (by omega) (by omega), kron_mul _ (by omega) (by omega),
      iha (by omega) hca, ihb (by omega) hcb]

omit hnFact in
lemma tildeChi_eq_kron_d2_of_dvd {e g : ℕ} (hg : g ≠ 0) (hge : g ∣ e) :
    tildeChi n e g = kron (-(quadDisc n : ℤ) / signedOdd e) g := by
  induction g using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hg
  | one => simp [tildeChi_one]
  | prime_pow q k hq hk =>
    rw [tildeChi_pow e hq.ne_zero, tildeChi_prime hq, kron_pow _ hq.ne_zero]
    congr 1
    have hqe : q ∣ e := (dvd_pow_self q hk.ne').trans hge
    simp [tildeChiPrime, hqe]
  | coprime a b ha hb hcop_ab iha ihb =>
    rw [tildeChi_mul e (by omega) (by omega), kron_mul _ (by omega) (by omega),
      iha (by omega) ((dvd_mul_right a b).trans hge),
      ihb (by omega) ((dvd_mul_left b a).trans hge)]

/-- Multiplicativity of `rDivisor D d1` on coprime positive integers. -/
lemma rDivisor_mul_coprime (D : ℕ) (d1 : ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    rDivisor D d1 (a * b) = rDivisor D d1 a * rDivisor D d1 b := by
  unfold rDivisor
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, (mul_pos ha hb).ne'⟩
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hcop1 : u₁.Coprime v₂ := (hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
    have hcop2 : u₂.Coprime v₁ := (hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
    have hu : u₁ = u₂ := Nat.dvd_antisymm
      (hcop1.dvd_of_dvd_mul_right ⟨v₁, heq.symm⟩)
      (hcop2.dvd_of_dvd_mul_right ⟨v₂, heq⟩)
    subst hu
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hp₁.1.1 ha) heq)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(d.gcd a, d.gcd b), ?_, (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd.1⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    have hu0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos hp.1.1 ha).ne'
    have hv0 : v ≠ 0 := (Nat.pos_of_dvd_of_pos hp.2.1 hb).ne'
    have hau0 : a / u ≠ 0 := (Nat.div_pos (Nat.le_of_dvd ha hp.1.1) (Nat.pos_of_ne_zero hu0)).ne'
    have hbv0 : b / v ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hb hp.2.1) (Nat.pos_of_ne_zero hv0)).ne'
    have hdiv : a * b / (u * v) = (a / u) * (b / v) := by
      have hm : a * b = (u * v) * ((a / u) * (b / v)) := by
        calc a * b = (u * (a / u)) * (v * (b / v)) := by
              rw [Nat.mul_div_cancel' hp.1.1, Nat.mul_div_cancel' hp.2.1]
          _ = (u * v) * ((a / u) * (b / v)) := by ring
      rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (mul_ne_zero hu0 hv0))]
    rw [hdiv, kron_mul d1 hu0 hv0, kron_mul _ hau0 hbv0]
    ring

/-- Key divisor-sum identity: `R_{d₁, d₂}(m) = tildeChi n e m * R_1(m)` for every `e ∣ oddPart n`
and `m > 0`. -/
theorem rDivisor_eq_tildeChi_mul_rDivisor_one {e m : ℕ} (he : e ∣ oddPart n) (hm : 0 < m) :
    rDivisor (quadDisc n) (signedOdd e) m = tildeChi n e m * rDivisor (quadDisc n) 1 m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm.ne'
  | one => simp [rDivisor, tildeChi_one]
  | prime_pow q k hq hk =>
    rw [tildeChi_pow e hq.ne_zero, tildeChi_prime hq]
    unfold rDivisor
    rw [Nat.divisors_prime_pow hq, Finset.sum_map, Finset.sum_map, Finset.mul_sum]
    by_cases hqe : q ∣ e
    · have hq_odd : Odd q := Odd.of_dvd_nat (odd_of_dvd_oddPart he) hqe
      have hq2 : q ≠ 2 := by rcases hq_odd with ⟨t, rfl⟩; omega
      have hk1 : kron (signedOdd e) q = 0 := by
        rw [kron_prime_odd _ hq hq2]
        have : Fact q.Prime := ⟨hq⟩
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        unfold signedOdd; split_ifs
        · exact Int.natCast_dvd_natCast.mpr hqe
        · exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hqe)
      have hkD : kron (-(quadDisc n : ℤ)) q = 0 := by
        rw [kron_prime_odd _ hq hq2]
        have : Fact q.Prime := ⟨hq⟩
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (hqe.trans (dvd_quadDisc_of_dvd_oddPart he)))
      have htc : tildeChiPrime n e q = kron (-(quadDisc n : ℤ) / signedOdd e) q := by
        simp [tildeChiPrime, hqe]
      have hlhs : ∑ j ∈ Finset.range (k + 1),
          kron (signedOdd e) (q ^ j) * kron (-(quadDisc n : ℤ) / signedOdd e) (q ^ k / q ^ j) =
          kron (-(quadDisc n : ℤ) / signedOdd e) q ^ k := by
        rw [Finset.sum_range_succ']
        have hzero : ∑ i ∈ Finset.range k,
            kron (signedOdd e) (q ^ (i + 1)) *
              kron (-(quadDisc n : ℤ) / signedOdd e) (q ^ k / q ^ (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [kron_pow _ hq.ne_zero, hk1, zero_pow (Nat.succ_ne_zero i), zero_mul]
        rw [hzero, zero_add, pow_zero, kron_one, one_mul, Nat.div_one, kron_pow _ hq.ne_zero]
      have hrhs : ∑ j ∈ Finset.range (k + 1),
          kron 1 (q ^ j) * kron (-(quadDisc n : ℤ) / 1) (q ^ k / q ^ j) = 1 := by
        rw [Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range k,
            kron 1 (q ^ i) * kron (-(quadDisc n : ℤ) / 1) (q ^ k / q ^ i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [Int.ediv_one, Nat.pow_div (by omega) hq.pos,
            kron_one_left (pow_ne_zero i hq.ne_zero), one_mul,
            kron_pow _ hq.ne_zero, hkD, zero_pow (by omega)]
        rw [hzero, zero_add, Int.ediv_one, kron_one_left (pow_ne_zero k hq.ne_zero), one_mul,
          Nat.div_self (pow_pos hq.pos k), kron_one]
      have hrhs' : ∑ x ∈ Finset.range (k + 1),
          tildeChiPrime n e q ^ k * (kron 1 (q ^ x) * kron (-(quadDisc n : ℤ) / 1) (q ^ k / q ^ x)) =
          kron (-(quadDisc n : ℤ) / signedOdd e) q ^ k := by
        rw [← Finset.mul_sum, hrhs, mul_one, htc]
      simpa only [Function.Embedding.coeFn_mk] using hlhs.trans hrhs'.symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [Function.Embedding.coeFn_mk, Int.ediv_one,
        kron_one_left (pow_ne_zero j hq.ne_zero), one_mul]
      rw [Nat.pow_div (by omega) hq.pos, kron_pow _ hq.ne_zero, kron_pow _ hq.ne_zero,
        kron_pow _ hq.ne_zero]
      have htc : tildeChiPrime n e q = kron (signedOdd e) q := by simp [tildeChiPrime, hqe]
      have hsq : kron (signedOdd e) q ^ 2 = 1 := htc ▸ tildeChiPrime_sq he hq
      have hprod : kron (signedOdd e) q * kron (-(quadDisc n : ℤ) / signedOdd e) q =
          kron (-(quadDisc n : ℤ)) q := by
        rw [← kron_mul_left _ _ hq.ne_zero, signedOdd_mul_d2 he]
      have hd2 : kron (-(quadDisc n : ℤ) / signedOdd e) q =
          kron (signedOdd e) q * kron (-(quadDisc n : ℤ)) q := by
        calc kron (-(quadDisc n : ℤ) / signedOdd e) q
            = 1 * kron (-(quadDisc n : ℤ) / signedOdd e) q := (one_mul _).symm
          _ = kron (signedOdd e) q ^ 2 * kron (-(quadDisc n : ℤ) / signedOdd e) q := by rw [hsq]
          _ = kron (signedOdd e) q * (kron (signedOdd e) q * kron (-(quadDisc n : ℤ) / signedOdd e) q) := by ring
          _ = kron (signedOdd e) q * kron (-(quadDisc n : ℤ)) q := by rw [hprod]
      rw [htc, hd2, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  | coprime a b ha hb hcop iha ihb =>
    rw [rDivisor_mul_coprime _ _ (by omega) (by omega) hcop,
      rDivisor_mul_coprime _ _ (by omega) (by omega) hcop,
      tildeChi_mul e (by omega) (by omega), iha (by omega), ihb (by omega)]
    ring

end TildeChi

/-! ### Section 2: Triviality on Principal Ideals and Definition of `genusChar` -/

section GenusCharDef

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

lemma jacobiSym_sq_eq_one_of_coprime {a : ℤ} {b : ℕ} (hcop : a.natAbs.Coprime b) :
    jacobiSym a b ^ 2 = 1 := by
  by_cases hb : b = 0
  · subst hb; simp
  · have : NeZero b := ⟨hb⟩
    rcases jacobiSym.trichotomy a b with h0 | h1 | hm1
    · exfalso
      have hg : a.gcd b = 1 := by simpa [Int.gcd] using hcop.gcd_eq_one
      have hnot : a.gcd b ≠ 1 := jacobiSym.eq_zero_iff_not_coprime.mp h0
      exact hnot hg
    · rw [h1]; norm_num
    · rw [hm1]; norm_num

lemma jacobiSym_sq_left_eq_one {a : ℤ} {b : ℕ} (hcop : a.natAbs.Coprime b) :
    jacobiSym (a ^ 2) b = 1 := by
  rw [jacobiSym.pow_left]
  exact jacobiSym_sq_eq_one_of_coprime hcop

lemma jacobiSym_four_eq_one {b : ℕ} (hb : Odd b) : jacobiSym 4 b = 1 := by
  have hcop : (2 : ℤ).natAbs.Coprime b := by
    change (2 : ℕ).Coprime b
    exact Nat.coprime_two_left.mpr hb
  have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
  rw [h4]
  exact jacobiSym_sq_left_eq_one hcop

private lemma jacobiSym_neg_sgn_mul_reciprocity {g h : ℕ} (hg : Odd g) (hh : Odd h)
    (hcop : g.Coprime h) :
    jacobiSym (-(if (g * h) % 4 = 1 then (1 : ℤ) else -1) * (h : ℤ)) g * jacobiSym (g : ℤ) h = 1 := by
  have hg4 : g % 4 = 1 ∨ g % 4 = 3 := by rcases hg with ⟨k, rfl⟩; omega
  have hh4 : h % 4 = 1 ∨ h % 4 = 3 := by rcases hh with ⟨k, rfl⟩; omega
  have hm4 : (g * h) % 4 = ((g % 4) * (h % 4)) % 4 := Nat.mul_mod g h 4
  have hsq_gh : jacobiSym (g : ℤ) h ^ 2 = 1 :=
    jacobiSym_sq_eq_one_of_coprime (by simpa using hcop)
  have hsq_hg : jacobiSym (h : ℤ) g ^ 2 = 1 :=
    jacobiSym_sq_eq_one_of_coprime (by simpa using hcop.symm)
  have hneg : ∀ x : ℤ, jacobiSym (-x) g = jacobiSym (-1) g * jacobiSym x g := fun x => by
    rw [show -x = (-1) * x by ring, jacobiSym.mul_left]
  rcases hg4 with c1 | c1 <;> rcases hh4 with c2 | c2
  · have hgh : (g * h) % 4 = 1 := by rw [hm4, c1, c2]
    have hgz : (g : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, c1]; rfl
    have hχ1 : ZMod.χ₄ 1 = 1 := rfl
    simp only [hgh, ↓reduceIte, neg_mul, one_mul]
    rw [hneg, jacobiSym.at_neg_one hg, hgz, hχ1, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four c1 hh]
    simpa [sq] using hsq_hg
  · have hgh : (g * h) % 4 = 3 := by rw [hm4, c1, c2]
    simp only [show (g * h) % 4 ≠ 1 by omega, ↓reduceIte, neg_neg, one_mul]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four c1 hh]
    simpa [sq] using hsq_hg
  · have hgh : (g * h) % 4 = 3 := by rw [hm4, c1, c2]
    simp only [show (g * h) % 4 ≠ 1 by omega, ↓reduceIte, neg_neg, one_mul]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hg c2]
    simpa [sq] using hsq_hg
  · have hgh : (g * h) % 4 = 1 := by rw [hm4, c1, c2]
    have hgz : (g : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, c1]; rfl
    have hχ3 : ZMod.χ₄ 3 = -1 := rfl
    simp only [hgh, ↓reduceIte, neg_mul, one_mul]
    rw [hneg, jacobiSym.at_neg_one hg, hgz, hχ3,
      jacobiSym.quadratic_reciprocity_three_mod_four c1 c2]
    linear_combination hsq_hg

lemma dvd_int_of_squarefree_forall_prime {g : ℕ} {u : ℤ} (hg : Squarefree g)
    (h : ∀ p : ℕ, p.Prime → p ∣ g → (p : ℤ) ∣ u) : (g : ℤ) ∣ u := by
  induction g using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hg.ne_zero
  | one => simp
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hsq : p * p ∣ p ^ k := by rw [← sq]; exact Nat.pow_dvd_pow p hk2
      exact hp.not_isUnit (hg p hsq)
    subst hk1
    rw [pow_one]
    exact h p hp (by rw [pow_one])
  | coprime a b ha hb hcop iha ihb =>
    have hga : Squarefree a := hg.squarefree_of_dvd (dvd_mul_right a b)
    have hgb : Squarefree b := hg.squarefree_of_dvd (dvd_mul_left b a)
    have ha_dvd : (a : ℤ) ∣ u := iha hga fun p hp hpa => h p hp (hpa.trans (dvd_mul_right a b))
    have hb_dvd : (b : ℤ) ∣ u := ihb hgb fun p hp hpb => h p hp (hpb.trans (dvd_mul_left b a))
    rw [Nat.cast_mul]
    have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    exact hcopZ.mul_dvd ha_dvd hb_dvd

/-- Core quadratic-reciprocity identity: whenever `4 * m = u^2 + D * v^2` with `m > 0`,
every genus character evaluates to `1` at `m`. -/
theorem tildeChi_eq_one_of_quadForm {e : ℕ} (he : e ∣ oddPart n) :
    ∀ {m : ℕ}, 0 < m → ∀ u v : ℤ, 4 * (m : ℤ) = u ^ 2 + (quadDisc n : ℤ) * v ^ 2 →
      tildeChi n e m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm u v hform
    by_cases hcommon : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v
    · obtain ⟨p, hp, hp2, ⟨u', rfl⟩, ⟨v', rfl⟩⟩ := hcommon
      have hp2_dvd_4m : (p ^ 2 : ℕ) ∣ 4 * m := by
        have hZ : ((p ^ 2 : ℕ) : ℤ) ∣ ((4 * m : ℕ) : ℤ) := by
          refine ⟨u' ^ 2 + (quadDisc n : ℤ) * v' ^ 2, ?_⟩
          push_cast; linear_combination hform
        exact Int.natCast_dvd_natCast.mp hZ
      have hcop4 : (p ^ 2).Coprime 4 := by
        have h1 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
        simpa using (h1.pow_left 2).pow_right 2
      have hp2_dvd_m : p ^ 2 ∣ m := hcop4.dvd_of_dvd_mul_left hp2_dvd_4m
      obtain ⟨m1, hm1_eq⟩ := hp2_dvd_m
      have hm1_pos : 0 < m1 := by
        by_contra h0; push Not at h0
        have : m1 = 0 := by omega
        rw [this, mul_zero] at hm1_eq; omega
      have hm1_lt : m1 < m := by
        have hp2_gt1 : 1 < p ^ 2 := by have := hp.two_le; nlinarith
        nlinarith
      have hform1 : 4 * (m1 : ℤ) = u' ^ 2 + (quadDisc n : ℤ) * v' ^ 2 := by
        have hmul : ((p : ℤ) ^ 2) * (4 * (m1 : ℤ)) =
            ((p : ℤ) ^ 2) * (u' ^ 2 + (quadDisc n : ℤ) * v' ^ 2) := by
          have : (m : ℤ) = (p : ℤ) ^ 2 * (m1 : ℤ) := by exact_mod_cast hm1_eq
          linear_combination hform - 4 * this
        exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)) hmul
      rw [hm1_eq, tildeChi_mul e (pow_ne_zero 2 hp.ne_zero) hm1_pos.ne',
        tildeChi_pow e hp.ne_zero 2, tildeChi_prime hp, tildeChiPrime_sq he hp,
        one_mul, ih m1 hm1_lt hm1_pos u' v' hform1]
    · push Not at hcommon
      set g := m.gcd e
      set h := e / g
      set m' := m / g
      have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m e
      have hg_dvd_e : g ∣ e := Nat.gcd_dvd_right m e
      have hg_dvd_odd : g ∣ oddPart n := hg_dvd_e.trans he
      have hg_pos : 0 < g := pos_of_dvd_oddPart hg_dvd_odd
      have hg_odd : Odd g := odd_of_dvd_oddPart hg_dvd_odd
      have hg_sf : Squarefree g := squarefree_of_dvd_oddPart hg_dvd_odd
      have he_sf : Squarefree e := squarefree_of_dvd_oddPart he
      have hgh : g * h = e := Nat.mul_div_cancel' hg_dvd_e
      have hgm' : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hg_dvd_m) hg_pos
      have hh_pos : 0 < h := Nat.div_pos (Nat.le_of_dvd (pos_of_dvd_oddPart he) hg_dvd_e) hg_pos
      have hh_odd : Odd h := (Nat.odd_mul.mp (hgh.symm ▸ odd_of_dvd_oddPart he)).2
      have hcop_gh : g.Coprime h := by
        refine Nat.coprime_of_dvd fun p hp hpg hph => ?_
        exact hp.not_isUnit (he_sf p (hgh ▸ mul_dvd_mul hpg hph))
      have hg_dvd_u : (g : ℤ) ∣ u := by
        refine dvd_int_of_squarefree_forall_prime hg_sf fun p hp hpg => ?_
        have hpD : (p : ℤ) ∣ (quadDisc n : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hpg.trans (dvd_quadDisc_of_dvd_oddPart hg_dvd_odd))
        have hpm : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (hpg.trans hg_dvd_m)
        have hpu2 : (p : ℤ) ∣ u ^ 2 := by
          have : u ^ 2 = 4 * (m : ℤ) - (quadDisc n : ℤ) * v ^ 2 := by linarith
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hpm 4) (dvd_mul_of_dvd_left hpD _)
        exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpu2
      obtain ⟨u', hu'⟩ := hg_dvd_u
      have hcop_gv : g.Coprime v.natAbs := by
        refine Nat.coprime_of_dvd fun p hp hpg hpv => ?_
        have hp2 : p ≠ 2 := by rcases Odd.of_dvd_nat hg_odd hpg with ⟨k, rfl⟩; omega
        have hpu : (p : ℤ) ∣ u := (Int.natCast_dvd_natCast.mpr hpg).trans ⟨u', hu'⟩
        have hpvZ : (p : ℤ) ∣ v := Int.natCast_dvd.mpr hpv
        exact hcommon p hp hp2 hpu hpvZ
      have hg_dvd_D : g ∣ quadDisc n := dvd_quadDisc_of_dvd_oddPart hg_dvd_odd
      set Dg := quadDisc n / g
      have hDg_eq : g * Dg = quadDisc n := Nat.mul_div_cancel' hg_dvd_D
      have hform_div : 4 * (m' : ℤ) = (g : ℤ) * u' ^ 2 + (Dg : ℤ) * v ^ 2 := by
        have hmul : (g : ℤ) * (4 * (m' : ℤ)) =
            (g : ℤ) * ((g : ℤ) * u' ^ 2 + (Dg : ℤ) * v ^ 2) := by
          have h1 : (g : ℤ) * (m' : ℤ) = (m : ℤ) := by exact_mod_cast hgm'
          have h2 : (g : ℤ) * (Dg : ℤ) = (quadDisc n : ℤ) := by exact_mod_cast hDg_eq
          calc (g : ℤ) * (4 * (m' : ℤ)) = 4 * ((g : ℤ) * (m' : ℤ)) := by ring
            _ = 4 * (m : ℤ) := by rw [h1]
            _ = u ^ 2 + (quadDisc n : ℤ) * v ^ 2 := hform
            _ = ((g : ℤ) * u') ^ 2 + ((g : ℤ) * (Dg : ℤ)) * v ^ 2 := by rw [hu', ← h2]
            _ = (g : ℤ) * ((g : ℤ) * u' ^ 2 + (Dg : ℤ) * v ^ 2) := by ring
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') hmul
      have hDg_mul : h * (quadDisc n / e) = Dg := by
        have h1 : g * (h * (quadDisc n / e)) = g * Dg := by
          rw [← mul_assoc, hgh, Nat.mul_div_cancel' (dvd_quadDisc_of_dvd_oddPart he), hDg_eq]
        exact Nat.eq_of_mul_eq_mul_left hg_pos h1
      have hcop_g_Dg : g.Coprime Dg := by
        rw [← hDg_mul]
        exact hcop_gh.mul_right ((coprime_div_quadDisc_of_dvd_oddPart he).coprime_dvd_left hg_dvd_e)
      have hcop_gm' : g.Coprime m' := by
        refine Nat.coprime_of_dvd fun p hp hpg hpm' => ?_
        have hp_dvd_rhs : (p : ℤ) ∣ (Dg : ℤ) * v ^ 2 := by
          have : (Dg : ℤ) * v ^ 2 = 4 * (m' : ℤ) - (g : ℤ) * u' ^ 2 := by linarith
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpm') 4)
            (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpg) _)
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hp_dvd_rhs with hpDg | hpv2
        · have hpDg' : p ∣ Dg := Int.natCast_dvd_natCast.mp hpDg
          exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hcop_g_Dg.gcd_eq_one ▸ Nat.dvd_gcd hpg hpDg')))
        · have hpv : (p : ℤ) ∣ v := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpv2
          have hpv' : p ∣ v.natAbs := Int.natCast_dvd.mp hpv
          exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hcop_gv.gcd_eq_one ▸ Nat.dvd_gcd hpg hpv')))
      have hcop_m'e : m'.Coprime e := by
        refine Nat.coprime_of_dvd fun p hp hpm' hpe => ?_
        have hpg : p ∣ g := Nat.dvd_gcd (hpm'.trans (hgm' ▸ dvd_mul_left m' g)) hpe
        exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hcop_gm'.gcd_eq_one ▸ Nat.dvd_gcd hpg hpm')))
      have hcop_hu : h.Coprime u.natAbs := by
        refine Nat.coprime_of_dvd fun p hp hph hpu => ?_
        have hp2 : p ≠ 2 := by rcases Odd.of_dvd_nat hh_odd hph with ⟨k, rfl⟩; omega
        have hpD : (p : ℤ) ∣ (quadDisc n : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hph.trans (hgh ▸ dvd_mul_left h g |>.trans (dvd_quadDisc_of_dvd_oddPart he)))
        have hpuZ : (p : ℤ) ∣ u := Int.natCast_dvd.mpr hpu
        have hp4m : p ∣ 4 * m := by
          have : (p : ℤ) ∣ ((4 * m : ℕ) : ℤ) := by
            push_cast; rw [hform]
            exact dvd_add (dvd_pow hpuZ two_ne_zero) (dvd_mul_of_dvd_left hpD _)
          exact Int.natCast_dvd_natCast.mp this
        have hcop4 : p.Coprime 4 := by
          have h1 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
          simpa using h1.pow_right 2
        have hpm : p ∣ m := hcop4.dvd_of_dvd_mul_left hp4m
        have hpg : p ∣ g := Nat.dvd_gcd hpm (hph.trans (hgh ▸ dvd_mul_left h g))
        exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hcop_gh.gcd_eq_one ▸ Nat.dvd_gcd hpg hph)))
      have hjm'h : jacobiSym (m' : ℤ) h = jacobiSym (g : ℤ) h := by
        have hh_dvd_D : (h : ℤ) ∣ (quadDisc n : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((hgh ▸ dvd_mul_left h g).trans (dvd_quadDisc_of_dvd_oddPart he))
        have hmod : (4 * ((g : ℤ) * (m' : ℤ))) ≡ u ^ 2 [ZMOD (h : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have h1 : (g : ℤ) * (m' : ℤ) = (m : ℤ) := by exact_mod_cast hgm'
          rw [h1, hform]
          refine ⟨-(v ^ 2) * ((quadDisc n : ℤ) / (h : ℤ)), ?_⟩
          have hd : (h : ℤ) * ((quadDisc n : ℤ) / (h : ℤ)) = (quadDisc n : ℤ) := Int.mul_ediv_cancel' hh_dvd_D
          linear_combination v ^ 2 * hd
        have hj1 : jacobiSym (4 * ((g : ℤ) * (m' : ℤ))) h = jacobiSym (u ^ 2) h :=
          jacobiSym.mod_left' hmod
        rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym_four_eq_one hh_odd, one_mul,
          jacobiSym_sq_left_eq_one hcop_hu.symm] at hj1
        have hgsq : jacobiSym (g : ℤ) h ^ 2 = 1 := jacobiSym_sq_eq_one_of_coprime (by simpa using hcop_gh)
        calc jacobiSym (m' : ℤ) h = 1 * jacobiSym (m' : ℤ) h := (one_mul _).symm
          _ = jacobiSym (g : ℤ) h ^ 2 * jacobiSym (m' : ℤ) h := by rw [hgsq]
          _ = jacobiSym (g : ℤ) h * (jacobiSym (g : ℤ) h * jacobiSym (m' : ℤ) h) := by ring
          _ = jacobiSym (g : ℤ) h := by rw [hj1, mul_one]
      have hjm'g : jacobiSym (m' : ℤ) g = jacobiSym (Dg : ℤ) g := by
        have hmod : (4 * (m' : ℤ)) ≡ (Dg : ℤ) * v ^ 2 [ZMOD (g : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-(u' ^ 2), ?_⟩
          linear_combination -hform_div
        have hj1 : jacobiSym (4 * (m' : ℤ)) g = jacobiSym ((Dg : ℤ) * v ^ 2) g :=
          jacobiSym.mod_left' hmod
        rw [jacobiSym.mul_left, jacobiSym_four_eq_one hg_odd, one_mul,
          jacobiSym.mul_left, jacobiSym_sq_left_eq_one hcop_gv.symm, mul_one] at hj1
        exact hj1
      have hprod_d2 : (-(quadDisc n : ℤ) / signedOdd e) * (Dg : ℤ) =
          -(if (g * h) % 4 = 1 then (1 : ℤ) else -1) * (h : ℤ) * ((quadDisc n / e : ℕ) : ℤ) ^ 2 := by
        apply mul_left_cancel₀ (signedOdd_ne_zero (pos_of_dvd_oddPart he))
        rw [← mul_assoc, signedOdd_mul_d2 he]
        have hse : signedOdd e = (if (g * h) % 4 = 1 then (1 : ℤ) else -1) * ((g * h : ℕ) : ℤ) := by
          rw [hgh]; unfold signedOdd; split_ifs <;> ring
        have hsq_sgn : (if (g * h) % 4 = 1 then (1 : ℤ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        have hD1 : (e : ℤ) * ((quadDisc n / e : ℕ) : ℤ) = (quadDisc n : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' (dvd_quadDisc_of_dvd_oddPart he)
        have hD2 : (h : ℤ) * ((quadDisc n / e : ℕ) : ℤ) = (Dg : ℤ) := by exact_mod_cast hDg_mul
        have hghZ : ((g * h : ℕ) : ℤ) = (e : ℤ) := by exact_mod_cast hgh
        calc -(quadDisc n : ℤ) * (Dg : ℤ)
            = -((e : ℤ) * ((quadDisc n / e : ℕ) : ℤ)) * ((h : ℤ) * ((quadDisc n / e : ℕ) : ℤ)) := by
                rw [hD1, hD2]
          _ = -((if (g * h) % 4 = 1 then (1 : ℤ) else -1) ^ 2) *
                ((e : ℤ) * (h : ℤ) * ((quadDisc n / e : ℕ) : ℤ) ^ 2) := by rw [hsq_sgn]; ring
          _ = signedOdd e * (-(if (g * h) % 4 = 1 then (1 : ℤ) else -1) * (h : ℤ) *
                ((quadDisc n / e : ℕ) : ℤ) ^ 2) := by rw [hse, hghZ]; ring
      rw [← hgm', tildeChi_mul e hg_pos.ne' hm'_pos.ne',
        tildeChi_eq_kron_d2_of_dvd hg_pos.ne' hg_dvd_e,
        tildeChi_eq_kron_of_coprime hm'_pos.ne' hcop_m'e,
        kron_of_odd _ hg_odd, kron_signedOdd_eq_jacobiSym (odd_of_dvd_oddPart he) hm'_pos.ne']
      rw [show jacobiSym (m' : ℤ) e = jacobiSym (m' : ℤ) (g * h) by rw [hgh],
        jacobiSym.mul_right' (m' : ℤ) hg_pos.ne' hh_pos.ne', hjm'g, hjm'h,
        ← mul_assoc, ← jacobiSym.mul_left, hprod_d2, jacobiSym.mul_left,
        jacobiSym_sq_left_eq_one (by
          rw [Int.natAbs_natCast]
          exact ((coprime_div_quadDisc_of_dvd_oddPart he).coprime_dvd_left hg_dvd_e).symm),
        mul_one]
      exact jacobiSym_neg_sgn_mul_reciprocity hg_odd hh_odd hcop_gh

/-- Every nonzero principal ideal norm has `tildeChi n e (x.norm.natAbs) = 1`. -/
lemma tildeChi_norm_eq_one {e : ℕ} (he : e ∣ oddPart n) {x : QuadRing n} (hx : x ≠ 0) :
    tildeChi n e x.norm.natAbs = 1 := by
  have hpos : 0 < x.norm.natAbs := by
    have hne : x.norm ≠ 0 := (quadRing_norm_eq_zero_iff x).not.mpr hx
    exact Int.natAbs_pos.mpr hne
  have hcast : (x.norm.natAbs : ℤ) = x.norm := Int.natAbs_of_nonneg (quadRing_norm_nonneg x)
  have h4 := quadRing_four_mul_norm x
  rw [← hcast] at h4
  exact tildeChi_eq_one_of_quadForm he hpos (2 * x.re + quadB n * x.im) x.im h4

private def unitOfSqEqOne {z : ℤ} (hz : z ^ 2 = 1) : ℤˣ :=
  ⟨z, z, by simpa [sq] using hz, by simpa [sq] using hz⟩

/-- Well-defined genus character `χ_e : ClassGroup (QuadRing n) →* ℤˣ` for `e ∣ oddPart n`. -/
noncomputable def genusChar (n e : ℕ) [Fact (IsTunnellN n)] (he : e ∣ oddPart n) :
    ClassGroup (QuadRing n) →* ℤˣ := by
  have hwell : ∀ I J : (Ideal (QuadRing n))⁰, ClassGroup.mk0 I = ClassGroup.mk0 J →
      unitOfSqEqOne (tildeChi_sq_eq_one (n := n) he
        (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I))) =
      unitOfSqEqOne (tildeChi_sq_eq_one (n := n) he
        (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero J))) := by
    intro I J heq
    rw [ClassGroup.mk0_eq_mk0_iff] at heq
    obtain ⟨x, y, hx, hy, hxy⟩ := heq
    apply Units.ext
    change tildeChi n e (Ideal.absNorm (I : Ideal (QuadRing n))) =
      tildeChi n e (Ideal.absNorm (J : Ideal (QuadRing n)))
    have hnorm := congrArg Ideal.absNorm hxy
    rw [map_mul, map_mul, absNorm_span_singleton_quadRing, absNorm_span_singleton_quadRing] at hnorm
    have hI0 : Ideal.absNorm (I : Ideal (QuadRing n)) ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I)
    have hJ0 : Ideal.absNorm (J : Ideal (QuadRing n)) ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero J)
    have hx0 : x.norm.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr ((quadRing_norm_eq_zero_iff x).not.mpr hx)
    have hy0 : y.norm.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr ((quadRing_norm_eq_zero_iff y).not.mpr hy)
    have hchi := congrArg (tildeChi n e) hnorm
    rw [tildeChi_mul e hx0 hI0, tildeChi_mul e hy0 hJ0,
      tildeChi_norm_eq_one he hx, tildeChi_norm_eq_one he hy, one_mul, one_mul] at hchi
    exact hchi
  refine
    { toFun := fun C =>
        let I := Classical.choose (ClassGroup.mk0_surjective C)
        unitOfSqEqOne (tildeChi_sq_eq_one (n := n) he
          (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I)))
      map_one' := by
        have h1 : ClassGroup.mk0 (Classical.choose (ClassGroup.mk0_surjective (1 : ClassGroup (QuadRing n)))) =
            ClassGroup.mk0 (1 : (Ideal (QuadRing n))⁰) := by
          rw [Classical.choose_spec (ClassGroup.mk0_surjective (1 : ClassGroup (QuadRing n))), map_one]
        rw [hwell _ _ h1]
        apply Units.ext
        simp only [unitOfSqEqOne, Units.val_one, Submonoid.coe_one, Ideal.one_eq_top,
          Ideal.absNorm_top, tildeChi_one]
      map_mul' := fun C₁ C₂ => by
        set I₁ := Classical.choose (ClassGroup.mk0_surjective C₁)
        set I₂ := Classical.choose (ClassGroup.mk0_surjective C₂)
        set I₁₂ := Classical.choose (ClassGroup.mk0_surjective (C₁ * C₂))
        have hmul : ClassGroup.mk0 I₁₂ = ClassGroup.mk0 (I₁ * I₂) := by
          rw [map_mul, Classical.choose_spec (ClassGroup.mk0_surjective (C₁ * C₂)),
            Classical.choose_spec (ClassGroup.mk0_surjective C₁),
            Classical.choose_spec (ClassGroup.mk0_surjective C₂)]
        rw [hwell I₁₂ (I₁ * I₂) hmul]
        apply Units.ext
        change tildeChi n e (Ideal.absNorm ((I₁ : Ideal (QuadRing n)) * (I₂ : Ideal (QuadRing n)))) =
          tildeChi n e (Ideal.absNorm (I₁ : Ideal (QuadRing n))) *
          tildeChi n e (Ideal.absNorm (I₂ : Ideal (QuadRing n)))
        rw [map_mul, tildeChi_mul e
          (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I₁))
          (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I₂))] }

lemma genusChar_mk0_val {e : ℕ} (he : e ∣ oddPart n) (I : (Ideal (QuadRing n))⁰) :
    ((genusChar n e he (ClassGroup.mk0 I) : ℤˣ) : ℤ) =
      tildeChi n e (Ideal.absNorm (I : Ideal (QuadRing n))) := by
  unfold genusChar
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  set J := Classical.choose (ClassGroup.mk0_surjective (ClassGroup.mk0 I))
  have hIJ : ClassGroup.mk0 J = ClassGroup.mk0 I :=
    Classical.choose_spec (ClassGroup.mk0_surjective (ClassGroup.mk0 I))
  rw [ClassGroup.mk0_eq_mk0_iff] at hIJ
  obtain ⟨x, y, hx, hy, hxy⟩ := hIJ
  have hnorm := congrArg Ideal.absNorm hxy
  rw [map_mul, map_mul, absNorm_span_singleton_quadRing, absNorm_span_singleton_quadRing] at hnorm
  have hJ0 : Ideal.absNorm (J : Ideal (QuadRing n)) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero J)
  have hI0 : Ideal.absNorm (I : Ideal (QuadRing n)) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I)
  have hx0 : x.norm.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr ((quadRing_norm_eq_zero_iff x).not.mpr hx)
  have hy0 : y.norm.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr ((quadRing_norm_eq_zero_iff y).not.mpr hy)
  have hchi := congrArg (tildeChi n e) hnorm
  rw [tildeChi_mul e hx0 hJ0, tildeChi_mul e hy0 hI0,
    tildeChi_norm_eq_one he hx, tildeChi_norm_eq_one he hy, one_mul, one_mul] at hchi
  exact hchi

lemma genusChar_inv {e : ℕ} (he : e ∣ oddPart n) (C : ClassGroup (QuadRing n)) :
    genusChar n e he C⁻¹ = genusChar n e he C := by
  rw [map_inv]
  rcases Int.units_eq_one_or (genusChar n e he C) with h | h <;> simp [h]

lemma genusChar_one_eq_one : genusChar n 1 (one_dvd _) = 1 := by
  ext C
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  change ((genusChar n 1 (one_dvd _) (ClassGroup.mk0 I) : ℤˣ) : ℤ) = 1
  rw [genusChar_mk0_val]
  have hI0 : Ideal.absNorm (I : Ideal (QuadRing n)) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I)
  rw [tildeChi_eq_kron_of_coprime hI0 (Nat.coprime_one_right _)]
  simp [signedOdd, hI0]

lemma classGroup_inv_eq_starIdeal (I : (Ideal (QuadRing n))⁰) :
    (ClassGroup.mk0 I)⁻¹ =
      ClassGroup.mk0 ⟨starIdeal (I : Ideal (QuadRing n)),
        mem_nonZeroDivisors_of_ne_zero (by
          intro h
          rw [Ideal.zero_eq_bot] at h
          have := congrArg starIdeal h
          rw [starIdeal_starIdeal] at this
          have hbot : starIdeal (⊥ : Ideal (QuadRing n)) = ⊥ := by simp [starIdeal]
          rw [hbot] at this
          exact nonZeroDivisors.coe_ne_zero I this)⟩ := by
  symm
  rw [eq_inv_iff_mul_eq_one, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (starIdeal (I : Ideal (QuadRing n)) * (I : Ideal (QuadRing n))).IsPrincipal
  rw [mul_comm, mul_starIdeal _ (nonZeroDivisors.coe_ne_zero I)]
  exact ⟨⟨(Ideal.absNorm (I : Ideal (QuadRing n)) : QuadRing n), rfl⟩⟩

lemma exists_coprime_rep (C : ClassGroup (QuadRing n)) {M : ℕ} (hM : M ≠ 0) :
    ∃ I : (Ideal (QuadRing n))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (QuadRing n))).Coprime M := by
  have hspan_ne : Ideal.span ({(M : QuadRing n)} : Set (QuadRing n)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hM
  obtain ⟨I, hIC, hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C hspan_ne
  refine ⟨I, hIC, ?_⟩
  refine Nat.coprime_of_dvd fun p hp hpI hpM => ?_
  have hmem : ∀ J : Ideal (QuadRing n), J ≠ ⊥ → p ∣ Ideal.absNorm J →
      ∃ Q : Ideal (QuadRing n), Q.IsMaximal ∧ J ≤ Q ∧ (p : QuadRing n) ∈ Q := by
    intro J
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd rfl h
    | h₂ u hu =>
      intro _ hpu
      rw [Ideal.isUnit_iff.mp hu, Ideal.absNorm_top] at hpu
      exact absurd (Nat.dvd_one.mp hpu) hp.ne_one
    | h₃ K Q hK hQ ih =>
      intro _ hpKQ
      rw [map_mul] at hpKQ
      rcases hp.dvd_mul.mp hpKQ with hpQ | hpK
      · have hQmax : Q.IsMaximal := (Ideal.isPrime_of_prime hQ).isMaximal hQ.ne_zero
        obtain ⟨q, e, he, hqQ, hq, hqnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
        rw [hqnorm] at hpQ
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpQ)
        exact ⟨Q, hQmax, Ideal.mul_le_left, hqp ▸ hqQ⟩
      · obtain ⟨Q', hQ'max, hKQ', hpQ'⟩ := ih hK hpK
        exact ⟨Q', hQ'max, Ideal.mul_le_right.trans hKQ', hpQ'⟩
  obtain ⟨P, hPmax, hIP, hpP⟩ := hmem (I : Ideal (QuadRing n)) (nonZeroDivisors.coe_ne_zero I) hpI
  obtain ⟨k, hk⟩ := hpM
  have hMP : (M : QuadRing n) ∈ P := by
    rw [hk, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hpP
  have hle : (I : Ideal (QuadRing n)) ⊔ Ideal.span ({(M : QuadRing n)} : Set (QuadRing n)) ≤ P :=
    sup_le hIP ((Ideal.span_singleton_le_iff_mem P).mpr hMP)
  rw [Ideal.isCoprime_iff_sup_eq.mp hcop] at hle
  exact hPmax.ne_top (top_unique hle)

/-- When `n % 8 = 3`, complementary divisors `e` and `n / e` define the same genus character. -/
lemma genusChar_div_eq_of_mod_three (h3 : n % 8 = 3) {e : ℕ} (he : e ∣ oddPart n) :
    genusChar n (oddPart n / e) (Nat.div_dvd_of_dvd he) = genusChar n e he := by
  ext C
  obtain ⟨I, rfl, hcop⟩ := exists_coprime_rep C (quadDisc_pos hnFact.out).ne'
  rw [genusChar_mk0_val, genusChar_mk0_val]
  set m := Ideal.absNorm (I : Ideal (QuadRing n))
  have hm0 : m ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I)
  have hD : quadDisc n = oddPart n := by simp [quadDisc, oddPart, h3]; omega
  have hcop_e : m.Coprime e := hcop.coprime_dvd_right (by rw [hD]; exact he)
  have hcop_q : m.Coprime (oddPart n / e) := hcop.coprime_dvd_right (by rw [hD]; exact Nat.div_dvd_of_dvd he)
  rw [tildeChi_eq_kron_of_coprime hm0 hcop_q, tildeChi_eq_kron_of_coprime hm0 hcop_e]
  have hd2 : signedOdd (oddPart n / e) = -(quadDisc n : ℤ) / signedOdd e := by
    rw [d2_eq_explicit he, ite_eq_left_iff.mpr (fun h => absurd h3 h)]
  rw [hd2]
  have hm_kron : kron (-(quadDisc n : ℤ)) m = 1 := by
    have hI_kron : ∀ J : Ideal (QuadRing n), J ≠ ⊥ → (Ideal.absNorm J).Coprime (quadDisc n) →
        kron (-(quadDisc n : ℤ)) (Ideal.absNorm J) = 1 := by
      intro J
      induction J using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ u hu => intro _ _; rw [Ideal.isUnit_iff.mp hu, Ideal.absNorm_top, kron_one]
      | h₃ K P hK hP ih =>
        intro _ hcopKP
        rw [map_mul] at hcopKP ⊢
        have hPmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
        have hP0 : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
        have hK0 : Ideal.absNorm K ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hK
        rw [kron_mul _ hP0 hK0, ih hK (hcopKP.coprime_dvd_left (dvd_mul_left _ _)), mul_one]
        obtain ⟨p, k, hk, hpP, hp, hPnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
        have hp_cop : p.Coprime (quadDisc n) :=
          (hcopKP.coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_left
            (hPnorm ▸ dvd_pow_self p hk.ne')
        rcases prime_splitting_quadRing (n := n) hp with
          ⟨hk0, _, _, _, _, _, _⟩ |
          ⟨hk1, P₁, P₂, _, _, _, hnorm1, hnorm2, _, _, huniq⟩ |
          ⟨hkm1, _, hnormp, huniq⟩
        · exfalso
          have hpdvd : p ∣ quadDisc n := by
            by_cases hp2 : p = 2
            · subst hp2; rw [kron_two] at hk0; unfold kronTwo at hk0
              by_contra hnot
              have hne0 : (-(quadDisc n : ℤ)) % 2 ≠ 0 := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)] at hk0
              split_ifs at hk0; norm_num at hk0
            · have : Fact p.Prime := ⟨hp⟩
              rw [kron_prime_odd _ hp hp2, ← jacobiSym.legendreSym.to_jacobiSym,
                legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk0
              exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hk0)
          exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hp_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpdvd)))
        · rcases huniq P hPmax hpP with rfl | rfl
          · rw [hnorm1, hk1]
          · rw [hnorm2, hk1]
        · rw [huniq P hPmax hpP, hnormp, kron_pow _ hp.ne_zero, hkm1]; norm_num
    exact hI_kron (I : Ideal (QuadRing n)) (nonZeroDivisors.coe_ne_zero I) hcop
  have hprod : kron (signedOdd e) m * kron (-(quadDisc n : ℤ) / signedOdd e) m = 1 := by
    rw [← kron_mul_left _ _ hm0, signedOdd_mul_d2 he, hm_kron]
  have hsq : kron (signedOdd e) m ^ 2 = 1 := by
    rw [← tildeChi_eq_kron_of_coprime (n := n) hm0 hcop_e]
    exact tildeChi_sq_eq_one (n := n) he hm0
  calc kron (-(quadDisc n : ℤ) / signedOdd e) m
      = 1 * kron (-(quadDisc n : ℤ) / signedOdd e) m := (one_mul _).symm
    _ = kron (signedOdd e) m ^ 2 * kron (-(quadDisc n : ℤ) / signedOdd e) m := by rw [hsq]
    _ = kron (signedOdd e) m * (kron (signedOdd e) m * kron (-(quadDisc n : ℤ) / signedOdd e) m) := by ring
    _ = kron (signedOdd e) m := by rw [hprod, mul_one]

/-- Symmetric-difference multiplicativity of `genusChar n e` in `e ∣ oddPart n`. -/
lemma genusChar_symmDiff_mul {e₁ e₂ : ℕ} (he₁ : e₁ ∣ oddPart n) (he₂ : e₂ ∣ oddPart n) :
    let g := e₁.gcd e₂
    let e₃ := e₁ * e₂ / g ^ 2
    ∀ he₃ : e₃ ∣ oddPart n, genusChar n e₃ he₃ = genusChar n e₁ he₁ * genusChar n e₂ he₂ := by
  intro g e₃ he₃
  ext C
  obtain ⟨I, rfl, hcop⟩ := exists_coprime_rep C (oddPart_pos hnFact.out).ne'
  change ((genusChar n e₃ he₃ (ClassGroup.mk0 I) : ℤˣ) : ℤ) =
    ((genusChar n e₁ he₁ (ClassGroup.mk0 I) : ℤˣ) : ℤ) *
    ((genusChar n e₂ he₂ (ClassGroup.mk0 I) : ℤˣ) : ℤ)
  rw [genusChar_mk0_val, genusChar_mk0_val, genusChar_mk0_val]
  set m := Ideal.absNorm (I : Ideal (QuadRing n))
  have hm0 : m ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero I)
  rw [tildeChi_eq_kron_of_coprime hm0 (hcop.coprime_dvd_right he₃),
    tildeChi_eq_kron_of_coprime hm0 (hcop.coprime_dvd_right he₁),
    tildeChi_eq_kron_of_coprime hm0 (hcop.coprime_dvd_right he₂)]
  have hg_dvd_1 : g ∣ e₁ := Nat.gcd_dvd_left e₁ e₂
  have hg_dvd_2 : g ∣ e₂ := Nat.gcd_dvd_right e₁ e₂
  have hg2_dvd : g ^ 2 ∣ e₁ * e₂ := by rw [sq]; exact mul_dvd_mul hg_dvd_1 hg_dvd_2
  have he_mul : e₃ * g ^ 2 = e₁ * e₂ := Nat.div_mul_cancel hg2_dvd
  have hg_odd : Odd g := Odd.of_dvd_nat (odd_of_dvd_oddPart he₁) hg_dvd_1
  have hsg2 : signedOdd (g ^ 2) = (g : ℤ) ^ 2 := by
    rw [signedOdd_pow hg_odd 2]
    unfold signedOdd; split_ifs <;> ring
  have hs_eq : signedOdd e₁ * signedOdd e₂ = signedOdd e₃ * (g : ℤ) ^ 2 := by
    rw [← signedOdd_mul (odd_of_dvd_oddPart he₁) (odd_of_dvd_oddPart he₂), ← he_mul,
      signedOdd_mul (odd_of_dvd_oddPart he₃) (hg_odd.pow), hsg2]
  rw [← kron_mul_left _ _ hm0, hs_eq, kron_mul_left _ _ hm0]
  have hcop_mg : m.Coprime g := hcop.coprime_dvd_right (hg_dvd_1.trans he₁)
  have hkg2 : kron ((g : ℤ) ^ 2) m = 1 := by
    rw [sq, kron_mul_left _ _ hm0]
    have hkg_sq : kron (g : ℤ) m ^ 2 = 1 := by
      have hg_odd_m : kron (signedOdd g) m ^ 2 = 1 := by
        rw [← tildeChi_eq_kron_of_coprime (n := n) hm0 hcop_mg]
        exact tildeChi_sq_eq_one (n := n) (hg_dvd_1.trans he₁) hm0
      have hsign : (g : ℤ) = (if g % 4 = 1 then 1 else -1) * signedOdd g := by
        unfold signedOdd; split_ifs <;> ring
      rw [hsign, kron_mul_left _ _ hm0, mul_pow, hg_odd_m, mul_one]
      split_ifs
      · rw [kron_one_left hm0, one_pow]
      · have hneg1 : kron (-1) m = 1 ∨ kron (-1) m = -1 := by
          unfold kron; simp only [hm0, ↓reduceIte]
          have hkt : kronTwo (-1) = 1 := by unfold kronTwo; decide
          rw [hkt, one_pow, one_mul]
          have hodd_part : Odd (m / 2 ^ (m.factorization 2)) := by
            rw [Nat.odd_iff]
            have hnot2 : ¬(2 ∣ m / 2 ^ (m.factorization 2)) :=
              Nat.not_dvd_ordCompl Nat.prime_two hm0
            omega
          rw [jacobiSym.at_neg_one hodd_part]
          have hm4 : (m / 2 ^ (m.factorization 2)) % 4 = 1 ∨
              (m / 2 ^ (m.factorization 2)) % 4 = 3 := by
            rcases hodd_part with ⟨k, hk⟩; omega
          rcases hm4 with h1 | h3
          · left; rw [← ZMod.natCast_mod, h1]; rfl
          · right; rw [← ZMod.natCast_mod, h3]; rfl
        rcases hneg1 with h1 | h1 <;> rw [h1] <;> norm_num
    simpa [sq] using hkg_sq
  rw [hkg2, mul_one]

/-- Number of integral ideals of `QuadRing n` in class `C` with absolute norm `m`. -/
noncomputable def idealCountInClass (C : ClassGroup (QuadRing n)) (m : ℕ) : ℕ :=
  Set.ncard { I : Ideal (QuadRing n) |
    Ideal.absNorm I = m ∧ ∃ hI : I ∈ (Ideal (QuadRing n))⁰, ClassGroup.mk0 ⟨I, hI⟩ = C }

/-- Weighted ideal-class norm count equals the twisted divisor sum `R_{d₁, d₂}(m)`. -/
theorem sum_genusChar_ideals_eq_rDivisor {e m : ℕ} (he : e ∣ oddPart n) (hm : 0 < m) :
    ∑ C : ClassGroup (QuadRing n),
      ((genusChar n e he C : ℤˣ) : ℤ) * (idealCountInClass (n := n) C m : ℤ) =
      rDivisor (quadDisc n) (signedOdd e) m := by
  classical
  let S := { I : Ideal (QuadRing n) | Ideal.absNorm I = m }
  have hSfin : S.Finite := Ideal.finite_setOfPred_absNorm_eq m
  have hI_mem : ∀ I ∈ S, I ∈ (Ideal (QuadRing n))⁰ := fun I hI =>
    mem_nonZeroDivisors_of_ne_zero (fun hbot => by
      have : Ideal.absNorm I = m := hI
      rw [hbot, Ideal.zero_eq_bot, Ideal.absNorm_bot] at this; omega)
  have hterm : ∀ C : ClassGroup (QuadRing n),
      ((genusChar n e he C : ℤˣ) : ℤ) * (idealCountInClass (n := n) C m : ℤ) =
      tildeChi n e m * (idealCountInClass (n := n) C m : ℤ) := by
    intro C
    let SC := { I : Ideal (QuadRing n) |
      Ideal.absNorm I = m ∧ ∃ hI : I ∈ (Ideal (QuadRing n))⁰, ClassGroup.mk0 ⟨I, hI⟩ = C }
    by_cases hne : SC.Nonempty
    · obtain ⟨I, hIm, hI0, hIC⟩ := hne
      have hval : ((genusChar n e he C : ℤˣ) : ℤ) = tildeChi n e m := by
        rw [← hIC, genusChar_mk0_val, hIm]
      rw [hval]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : idealCountInClass (n := n) C m = 0 := by
        change SC.ncard = 0; rw [hne, Set.ncard_empty]
      simp [h0]
  rw [Finset.sum_congr rfl fun C _ => hterm C, ← Finset.mul_sum]
  have hsum_nat : ∑ C : ClassGroup (QuadRing n), idealCountInClass (n := n) C m =
      idealCount (n := n) m := by
    let F : Finset (Ideal (QuadRing n)) := hSfin.toFinset
    have hFcard : F.card = idealCount (n := n) m := by
      unfold idealCount; rw [← Set.ncard_coe_finset]; simp [F, S]
    rw [← hFcard]
    let f : Ideal (QuadRing n) → ClassGroup (QuadRing n) := fun I =>
      if h : I ∈ (Ideal (QuadRing n))⁰ then ClassGroup.mk0 ⟨I, h⟩ else 1
    have hfiber : ∀ C : ClassGroup (QuadRing n),
        idealCountInClass (n := n) C m = (F.filter (fun I => f I = C)).card := by
      intro C
      unfold idealCountInClass
      rw [← Set.ncard_coe_finset]
      congr 1
      ext I
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, F, S, f]
      constructor
      · rintro ⟨hIm, hI0, hIC⟩
        exact ⟨hIm, by simp [hI0, hIC]⟩
      · rintro ⟨hIm, hfC⟩
        have hI0 : I ∈ (Ideal (QuadRing n))⁰ := hI_mem I hIm
        simp only [hI0, ↓reduceDIte] at hfC
        exact ⟨hIm, hI0, hfC⟩
    simp_rw [hfiber]
    rw [← Finset.card_biUnion]
    · congr 1
      ext I
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hI, _⟩ => hI, fun hI => ⟨f I, hI, rfl⟩⟩
    · intro C₁ _ C₂ _ hne
      change Disjoint (F.filter (fun I => f I = C₁)) (F.filter (fun I => f I = C₂))
      rw [Finset.disjoint_left]
      intro I h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hsum_int : (∑ C : ClassGroup (QuadRing n), (idealCountInClass (n := n) C m : ℤ)) =
      (idealCount (n := n) m : ℤ) := by exact_mod_cast hsum_nat
  rw [hsum_int, card_ideals_absNorm_eq hm, rDivisor_eq_tildeChi_mul_rDivisor_one he hm]

end GenusCharDef

end Conjectures.MathEncyclopedia.TunnellConverseOdd
