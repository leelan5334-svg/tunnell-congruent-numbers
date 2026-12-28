import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GenusChar

/-!
# Hilbert 90, `2`-Torsion, and Gauss's Genus Orthogonality Theorem for `QuadRing n`

Importing `GenusChar`, this file proves:
1. Hilbert's Theorem 90 without fractions: every `2`-torsion class in `ClassGroup (QuadRing n)`
   is represented by a self-conjugate nonzero integral ideal `J = starIdeal J`.
2. Every self-conjugate ideal factors as `(m) * ramProdD S`, and `ramProdD S` is principal
   if and only if `S = ∅` or `S = principalRamSet n`, giving
   `Fintype.card (classGroupTwoTorsion n) = 2 ^ ((quadDisc n).primeFactors.card - 1)`.
3. Nontriviality of every nontrivial genus character via CRT and Dirichlet's theorem on primes
   in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`), yielding Gauss's Genus
   Theorem (`mem_sq_iff_forall_genusChar_eq_one`) and complete genus character orthogonality
   (`sum_genusChar_eq_ind_sq`).
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open scoped nonZeroDivisors

/-! ### Section 1: Hilbert 90 Without Fractions and Exact `2`-Torsion Cardinality -/

section TwoTorsion

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

/-- The `2`-torsion subgroup `Pic(QuadRing n)[2]`. -/
def classGroupTwoTorsion (n : ℕ) [Fact (IsTunnellN n)] : Subgroup (ClassGroup (QuadRing n)) where
  carrier := { C | C ^ 2 = 1 }
  mul_mem' := fun ha hb => by change (_ * _) ^ 2 = 1; rw [mul_pow, ha, hb, mul_one]
  one_mem' := one_pow 2
  inv_mem' := fun ha => by change _⁻¹ ^ 2 = 1; rw [inv_pow, ha, inv_one]

/-- Hilbert's Theorem 90 without fractions: every `2`-torsion class in `ClassGroup (QuadRing n)`
is represented by a self-conjugate nonzero integral ideal `J = starIdeal J`. -/
theorem exists_selfConj_rep_of_sq_eq_one {C : ClassGroup (QuadRing n)} (hC : C ^ 2 = 1) :
    ∃ J : (Ideal (QuadRing n))⁰, ClassGroup.mk0 J = C ∧
      starIdeal (J : Ideal (QuadRing n)) = J := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  have hI_ne : (I : Ideal (QuadRing n)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have hI2_princ : ((I : Ideal (QuadRing n)) ^ 2).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem I.2 2)]
    have hsub : (⟨(I : Ideal (QuadRing n)) ^ 2, pow_mem I.2 2⟩ : (Ideal (QuadRing n))⁰) = I ^ 2 :=
      Subtype.ext (by simp)
    rw [hsub, map_pow]; exact hC
  obtain ⟨γ, hγ⟩ := hI2_princ
  have hγ_span : (I : Ideal (QuadRing n)) ^ 2 = Ideal.span ({γ} : Set (QuadRing n)) := hγ
  set a := Ideal.absNorm (I : Ideal (QuadRing n))
  have hγ_norm : γ.norm = (a : ℤ) ^ 2 := by
    have h1 := congrArg Ideal.absNorm hγ_span
    rw [map_pow, absNorm_span_singleton_quadRing] at h1
    have h3 : (γ.norm.natAbs : ℤ) = γ.norm := Int.natAbs_of_nonneg (quadRing_norm_nonneg γ)
    rw [← h3, ← h1]; push_cast; rfl
  have hγ_star : γ * star γ = ((a : QuadRing n)) ^ 2 := by
    ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, sq,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      have hne := quadRing_norm_eq γ
      linarith
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, sq,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      ring
  by_cases hsum : γ + (a : QuadRing n) = 0
  · refine ⟨I, rfl, ?_⟩
    have hγ_eq : γ = -(a : QuadRing n) := eq_neg_of_add_eq_zero_left hsum
    have hmul : (I : Ideal (QuadRing n)) * (I : Ideal (QuadRing n)) =
        (I : Ideal (QuadRing n)) * starIdeal (I : Ideal (QuadRing n)) := by
      rw [← sq, hγ_span, hγ_eq, Ideal.span_singleton_neg, mul_starIdeal _ hI_ne]
    exact (mul_left_cancel₀ hI_ne hmul).symm
  · set β := γ + (a : QuadRing n)
    have hβ_ne : β ≠ 0 := hsum
    have hsβ_ne : star β ≠ 0 := by
      intro h; have := congrArg star h; rw [star_star, star_zero] at this; exact hβ_ne this
    have hspan_sβ_ne : Ideal.span ({star β} : Set (QuadRing n)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hsβ_ne
    let J : Ideal (QuadRing n) := Ideal.span ({star β} : Set (QuadRing n)) * (I : Ideal (QuadRing n))
    have hJ_ne : J ≠ ⊥ := mul_ne_zero hspan_sβ_ne hI_ne
    refine ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩, ?_, ?_⟩
    · have hJ_eq : (⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩ : (Ideal (QuadRing n))⁰) =
          ⟨Ideal.span ({star β} : Set (QuadRing n)), mem_nonZeroDivisors_of_ne_zero hspan_sβ_ne⟩ * I := rfl
      rw [hJ_eq, map_mul]
      have hprinc : ClassGroup.mk0 ⟨Ideal.span ({star β} : Set (QuadRing n)),
          mem_nonZeroDivisors_of_ne_zero hspan_sβ_ne⟩ = 1 :=
        (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨star β, rfl⟩⟩
      rw [hprinc, one_mul]
    · have hst_mul : star β * γ = (a : QuadRing n) * β := by
        have hst_a : star (a : QuadRing n) = (a : QuadRing n) := by ext <;> simp
        dsimp only [β]
        rw [star_add, hst_a, add_mul, mul_comm (star γ) γ, hγ_star]
        ring
      have hJI : J * (I : Ideal (QuadRing n)) = starIdeal J * (I : Ideal (QuadRing n)) := by
        calc J * (I : Ideal (QuadRing n))
            = Ideal.span ({star β} : Set (QuadRing n)) * (I : Ideal (QuadRing n)) ^ 2 := by
                dsimp only [J]; rw [mul_assoc, sq]
          _ = Ideal.span ({star β} : Set (QuadRing n)) * Ideal.span ({γ} : Set (QuadRing n)) := by
                rw [hγ_span]
          _ = Ideal.span ({star β * γ} : Set (QuadRing n)) := Ideal.span_singleton_mul_span_singleton _ _
          _ = Ideal.span ({β * (a : QuadRing n)} : Set (QuadRing n)) := by rw [hst_mul, mul_comm]
          _ = Ideal.span ({β} : Set (QuadRing n)) * Ideal.span ({(a : QuadRing n)} : Set (QuadRing n)) :=
                (Ideal.span_singleton_mul_span_singleton _ _).symm
          _ = Ideal.span ({β} : Set (QuadRing n)) * (starIdeal (I : Ideal (QuadRing n)) * (I : Ideal (QuadRing n))) := by
                rw [mul_comm (starIdeal _), mul_starIdeal _ hI_ne]
          _ = (Ideal.span ({β} : Set (QuadRing n)) * starIdeal (I : Ideal (QuadRing n))) * (I : Ideal (QuadRing n)) := by
                rw [mul_assoc]
          _ = starIdeal J * (I : Ideal (QuadRing n)) := by
                dsimp only [J]; rw [starIdeal_mul, starIdeal_span_singleton, star_star]
      exact (mul_right_cancel₀ hI_ne hJI).symm

/-- Product of `ramPrimeD p` over a subset `S ⊆ (quadDisc n).primeFactors`. -/
noncomputable def ramProdD (S : Finset ℕ) (hS : S ⊆ (quadDisc n).primeFactors) : Ideal (QuadRing n) :=
  ∏ p ∈ S.attach,
    ramPrimeD (n := n) p.1 (Nat.prime_of_mem_primeFactors (hS p.2))
      (Nat.dvd_of_mem_primeFactors (hS p.2))

lemma absNorm_ramProdD (S : Finset ℕ) (hS : S ⊆ (quadDisc n).primeFactors) :
    Ideal.absNorm (ramProdD (n := n) S hS) = ∏ p ∈ S, p := by
  unfold ramProdD
  rw [map_prod]
  have h1 : ∀ x : {p // p ∈ S},
      Ideal.absNorm (ramPrimeD (n := n) x.1 (Nat.prime_of_mem_primeFactors (hS x.2))
        (Nat.dvd_of_mem_primeFactors (hS x.2))) = x.1 := fun x => (ramPrimeD_spec _ _).2.1
  simp_rw [h1]
  exact Finset.prod_attach S (fun p => p)

lemma ramProdD_ne_bot (S : Finset ℕ) (hS : S ⊆ (quadDisc n).primeFactors) :
    ramProdD (n := n) S hS ≠ ⊥ := by
  intro h
  have := congrArg Ideal.absNorm h
  rw [absNorm_ramProdD, Ideal.absNorm_bot] at this
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hS hp)).pos
  omega

lemma ramProdD_empty : ramProdD (n := n) ∅ (Finset.empty_subset _) = ⊤ := by
  simp [ramProdD]

lemma ramProdD_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S)
    (hS : insert p S ⊆ (quadDisc n).primeFactors) :
    ramProdD (n := n) (insert p S) hS =
      ramPrimeD (n := n) p (Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S)))
        (Nat.dvd_of_mem_primeFactors (hS (Finset.mem_insert_self p S))) *
      ramProdD (n := n) S ((Finset.subset_insert p S).trans hS) := by
  unfold ramProdD
  let f : ℕ → Ideal (QuadRing n) := fun q =>
    if hq : q ∈ (quadDisc n).primeFactors then
      ramPrimeD (n := n) q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    else ⊤
  have hrew : ∀ (T : Finset ℕ) (hT : T ⊆ (quadDisc n).primeFactors),
      ∏ x ∈ T.attach,
        ramPrimeD (n := n) x.1 (Nat.prime_of_mem_primeFactors (hT x.2))
          (Nat.dvd_of_mem_primeFactors (hT x.2)) = ∏ q ∈ T, f q := by
    intro T hT
    rw [← Finset.prod_attach T f]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [f, hT x.2, ↓reduceDIte]
  rw [hrew (insert p S) hS, hrew S ((Finset.subset_insert p S).trans hS), Finset.prod_insert hp]
  simp only [f, hS (Finset.mem_insert_self p S), ↓reduceDIte]

/-- Every self-conjugate nonzero ideal of `QuadRing n` equals `(m) * ramProdD S` for some
positive `m` and `S ⊆ (quadDisc n).primeFactors`. -/
lemma exists_selfConj_factor :
    ∀ {J : Ideal (QuadRing n)}, J ≠ ⊥ → starIdeal J = J →
      ∃ (m : ℕ) (S : Finset ℕ) (hS : S ⊆ (quadDisc n).primeFactors),
        0 < m ∧ J = Ideal.span ({(m : QuadRing n)} : Set (QuadRing n)) * ramProdD (n := n) S hS := by
  intro J
  generalize hk : Ideal.absNorm J = k
  induction k using Nat.strong_induction_on generalizing J with
  | h k ih =>
    intro hJ hst
    by_cases hk1 : k = 1
    · rw [hk1] at hk
      have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hk
      refine ⟨1, ∅, Finset.empty_subset _, by norm_num, ?_⟩
      rw [htop, ramProdD_empty, Ideal.mul_top, Nat.cast_one, Ideal.span_singleton_one]
    · have hJ_ne_top : J ≠ ⊤ := fun h => hk1 (by rw [← hk, h, Ideal.absNorm_top])
      obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hJ_ne_top
      obtain ⟨p, e, he, hpP, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
      rcases prime_splitting_quadRing (n := n) hp with
        ⟨hk0, P₀, hP0max, hP0norm, _, hP0st, hP0uniq⟩ |
        ⟨_, P₁, P₂, hne12, hP1max, hP2max, _, _, hP12mul, hP1st, hP12uniq⟩ |
        ⟨_, _, hspan_norm, hPuniq⟩
      · have hP_eq : P = P₀ := hP0uniq P hPmax hpP
        rw [hP_eq] at hJP hpP
        have hpdvdD : p ∣ quadDisc n := by
          by_cases hp2 : p = 2
          · subst hp2; rw [kron_two] at hk0; unfold kronTwo at hk0
            by_contra hnot
            have hne0 : (-(quadDisc n : ℤ)) % 2 ≠ 0 := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)] at hk0
            split_ifs at hk0; omega
          · have : Fact p.Prime := ⟨hp⟩
            rw [kron_prime_odd _ hp hp2, ← jacobiSym.legendreSym.to_jacobiSym,
              legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk0
            exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hk0)
        have hP0_ram : P₀ = ramPrimeD (n := n) p hp hpdvdD :=
          (ramPrimeD_spec hp hpdvdD).2.2.2.2 P₀ hP0max hpP
        obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr hJP
        have hP0_ne : P₀ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int P₀
        have hJ'_ne : J' ≠ ⊥ := fun h => hJ (by rw [hJ', h, Ideal.mul_bot])
        have hJ'_st : starIdeal J' = J' := by
          have h1 : P₀ * starIdeal J' = P₀ * J' := by
            calc P₀ * starIdeal J' = starIdeal P₀ * starIdeal J' := by rw [hP0st]
              _ = starIdeal (P₀ * J') := (starIdeal_mul _ _).symm
              _ = starIdeal J := by rw [← hJ']
              _ = J := hst
              _ = P₀ * J' := hJ'
          exact mul_left_cancel₀ hP0_ne h1
        have hJ'_lt : Ideal.absNorm J' < k := by
          have hmul : k = p * Ideal.absNorm J' := by rw [← hk, hJ', map_mul, hP0norm]
          have hJ'pos : 0 < Ideal.absNorm J' := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ'_ne)
          have := hp.one_lt; nlinarith
        obtain ⟨m', S', hS', hm'_pos, hJ'_eq⟩ := ih (Ideal.absNorm J') hJ'_lt rfl hJ'_ne hJ'_st
        have hp_memD : p ∈ (quadDisc n).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hpdvdD, (quadDisc_pos hnFact.out).ne'⟩
        by_cases hpS : p ∈ S'
        · refine ⟨p * m', S'.erase p, (Finset.erase_subset p S').trans hS', mul_pos hp.pos hm'_pos, ?_⟩
          have hS'_eq : insert p (S'.erase p) = S' := Finset.insert_erase hpS
          have hram_split : ramProdD (n := n) S' hS' =
              ramPrimeD (n := n) p hp hpdvdD *
                ramProdD (n := n) (S'.erase p) ((Finset.erase_subset p S').trans hS') := by
            have h1 := ramProdD_insert (n := n) (Finset.notMem_erase p S') (hS'_eq.symm ▸ hS')
            have h2 : ramProdD (n := n) (insert p (S'.erase p)) (hS'_eq.symm ▸ hS') =
                ramProdD (n := n) S' hS' := by congr 1
            rw [← h2, h1]
          rw [hJ', hJ'_eq, hram_split, hP0_ram]
          calc ramPrimeD p hp hpdvdD * (Ideal.span {(m' : QuadRing n)} *
                (ramPrimeD p hp hpdvdD * ramProdD (S'.erase p) _))
              = Ideal.span {(m' : QuadRing n)} * (ramPrimeD p hp hpdvdD) ^ 2 * ramProdD (S'.erase p) _ := by
                  rw [sq]; ring
            _ = Ideal.span {(m' : QuadRing n)} * Ideal.span {(p : QuadRing n)} * ramProdD (S'.erase p) _ := by
                  rw [(ramPrimeD_spec hp hpdvdD).2.2.1]
            _ = Ideal.span {((p * m' : ℕ) : QuadRing n)} * ramProdD (S'.erase p) _ := by
                  rw [Ideal.span_singleton_mul_span_singleton, mul_comm (m' : QuadRing n), ← Nat.cast_mul]
        · refine ⟨m', insert p S', Finset.insert_subset hp_memD hS', hm'_pos, ?_⟩
          rw [hJ', hJ'_eq, ramProdD_insert hpS (Finset.insert_subset hp_memD hS'), hP0_ram]
          ring
      · have hcop12 : IsCoprime P₁ P₂ := by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_contra hne_top
          exact hne12 (hP1max.eq_of_le hne_top le_sup_left |>.trans (hP2max.eq_of_le hne_top le_sup_right).symm)
        have hP2st : starIdeal P₂ = P₁ := by rw [← hP1st, starIdeal_starIdeal]
        have hle_both : J ≤ P₁ ⊓ P₂ := by
          rcases hP12uniq P hPmax hpP with hP1 | hP2
          · rw [hP1] at hJP
            refine le_inf hJP ?_
            have := Ideal.map_mono (f := (QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := quadA n) (b := quadB n) :
              QuadRing n →+* QuadRing n)) hJP
            change starIdeal J ≤ starIdeal P₁ at this
            rwa [hst, hP1st] at this
          · rw [hP2] at hJP
            refine le_inf ?_ hJP
            have := Ideal.map_mono (f := (QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := quadA n) (b := quadB n) :
              QuadRing n →+* QuadRing n)) hJP
            change starIdeal J ≤ starIdeal P₂ at this
            rwa [hst, hP2st] at this
        rw [← Ideal.mul_eq_inf_of_isCoprime hcop12, hP12mul] at hle_both
        obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr hle_both
        have hsp_ne : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
        have hJ'_ne : J' ≠ ⊥ := fun h => hJ (by rw [hJ', h, Ideal.mul_bot])
        have hJ'_st : starIdeal J' = J' := by
          have h1 : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * starIdeal J' =
              Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * J' := by
            calc Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * starIdeal J'
                = starIdeal (Ideal.span ({(p : QuadRing n)} : Set (QuadRing n))) * starIdeal J' := by
                    rw [starIdeal_span_natCast]
              _ = starIdeal (Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * J') :=
                    (starIdeal_mul _ _).symm
              _ = starIdeal J := by rw [← hJ']
              _ = J := hst
              _ = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * J' := hJ'
          exact mul_left_cancel₀ hsp_ne h1
        have hJ'_lt : Ideal.absNorm J' < k := by
          have hmul : k = p ^ 2 * Ideal.absNorm J' := by
            rw [← hk, hJ', map_mul, absNorm_span_natCast_quadRing]
          have hJ'pos : 0 < Ideal.absNorm J' := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ'_ne)
          have hp2 : 1 < p ^ 2 := by nlinarith [hp.one_lt]
          nlinarith
        obtain ⟨m', S', hS', hm'_pos, hJ'_eq⟩ := ih (Ideal.absNorm J') hJ'_lt rfl hJ'_ne hJ'_st
        refine ⟨p * m', S', hS', mul_pos hp.pos hm'_pos, ?_⟩
        rw [hJ', hJ'_eq, ← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul]
      · have hP_eq := hPuniq P hPmax hpP
        subst hP_eq
        obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr hJP
        have hsp_ne : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
        have hJ'_ne : J' ≠ ⊥ := fun h => hJ (by rw [hJ', h, Ideal.mul_bot])
        have hJ'_st : starIdeal J' = J' := by
          have h1 : Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * starIdeal J' =
              Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * J' := by
            calc Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * starIdeal J'
                = starIdeal (Ideal.span ({(p : QuadRing n)} : Set (QuadRing n))) * starIdeal J' := by
                    rw [starIdeal_span_natCast]
              _ = starIdeal (Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * J') :=
                    (starIdeal_mul _ _).symm
              _ = starIdeal J := by rw [← hJ']
              _ = J := hst
              _ = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) * J' := hJ'
          exact mul_left_cancel₀ hsp_ne h1
        have hJ'_lt : Ideal.absNorm J' < k := by
          have hmul : k = p ^ 2 * Ideal.absNorm J' := by
            rw [← hk, hJ', map_mul, hspan_norm]
          have hJ'pos : 0 < Ideal.absNorm J' := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ'_ne)
          have hp2 : 1 < p ^ 2 := by nlinarith [hp.one_lt]
          nlinarith
        obtain ⟨m', S', hS', hm'_pos, hJ'_eq⟩ := ih (Ideal.absNorm J') hJ'_lt rfl hJ'_ne hJ'_st
        refine ⟨p * m', S', hS', mul_pos hp.pos hm'_pos, ?_⟩
        rw [hJ', hJ'_eq, ← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul]

/-- The unique nonempty subset `S₀ ⊆ (quadDisc n).primeFactors` whose ramified prime product
is principal: `{2}` for `n = 1`, and `n.primeFactors` for `n > 1`. -/
def principalRamSet (n : ℕ) : Finset ℕ :=
  if n = 1 then {2} else n.primeFactors

lemma principalRamSet_subset : principalRamSet n ⊆ (quadDisc n).primeFactors := by
  unfold principalRamSet
  split_ifs with h1
  · subst h1; intro p hp; simp at hp; subst hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by simp [quadDisc], by simp [quadDisc]⟩
  · intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, hp.2.1.trans ?_, (quadDisc_pos hnFact.out).ne'⟩
    unfold quadDisc; split_ifs; exact dvd_rfl; exact dvd_mul_left n 4

lemma principalRamSet_nonempty : (principalRamSet n).Nonempty := by
  unfold principalRamSet
  split_ifs with h1
  · exact Finset.singleton_nonempty 2
  · have hn2 : 2 ≤ n := by have := hnFact.out.pos; omega
    exact Nat.nonempty_primeFactors.mpr (by omega)

private lemma prod_primeFactors_eq_of_subset {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (heq : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have hmem : ∀ A B : Finset ℕ, (∀ p ∈ A, p.Prime) → (∀ p ∈ B, p.Prime) →
      (∏ p ∈ A, p) = (∏ p ∈ B, p) → A ⊆ B := by
    intro A B hA hB hAB p hpA
    have hp : p.Prime := hA p hpA
    have hdvd : p ∣ ∏ q ∈ B, q := hAB ▸ Finset.dvd_prod_of_mem _ hpA
    obtain ⟨q, hqB, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have heq_pq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hB q hqB)).mp hpq
    exact heq_pq ▸ hqB
  exact Finset.Subset.antisymm (hmem S T hS hT heq) (hmem T S hT hS heq.symm)

private lemma le_ramProdD_of_forall_ramPrimeD {J : Ideal (QuadRing n)}
    (S : Finset ℕ) (hS : S ⊆ (quadDisc n).primeFactors)
    (hJ : ∀ p (hp : p ∈ S), J ≤ ramPrimeD (n := n) p (Nat.prime_of_mem_primeFactors (hS hp))
      (Nat.dvd_of_mem_primeFactors (hS hp))) :
    J ≤ ramProdD (n := n) S hS := by
  induction S using Finset.induction_on with
  | empty => rw [ramProdD_empty]; exact le_top
  | @insert p S hp ih =>
    rw [ramProdD_insert hp hS]
    have h1 : J ≤ ramPrimeD (n := n) p (Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S)))
        (Nat.dvd_of_mem_primeFactors (hS (Finset.mem_insert_self p S))) :=
      hJ p (Finset.mem_insert_self p S)
    have h2 : J ≤ ramProdD (n := n) S ((Finset.subset_insert p S).trans hS) :=
      ih ((Finset.subset_insert p S).trans hS) fun q hq => hJ q (Finset.mem_insert_of_mem hq)
    let Pp := ramPrimeD (n := n) p (Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S)))
      (Nat.dvd_of_mem_primeFactors (hS (Finset.mem_insert_self p S)))
    let Ps := ramProdD (n := n) S ((Finset.subset_insert p S).trans hS)
    have hcop : IsCoprime Pp Ps := by
      rw [Ideal.isCoprime_iff_sup_eq]
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S))
      have hnp : Ideal.absNorm Pp = p := (ramPrimeD_spec _ _).2.1
      have hns : Ideal.absNorm Ps = ∏ q ∈ S, q := absNorm_ramProdD S _
      have hcop_nat : p.Coprime (∏ q ∈ S, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_of_mem hq))
        exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h => hp (h ▸ hq))
      have hd1 : Ideal.absNorm (Pp ⊔ Ps) ∣ p := hnp ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_left
      have hd2 : Ideal.absNorm (Pp ⊔ Ps) ∣ ∏ q ∈ S, q := hns ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_right
      exact Ideal.absNorm_eq_one_iff.mp (Nat.dvd_one.mp (hcop_nat.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    change J ≤ Pp * Ps
    rw [Ideal.mul_eq_inf_of_isCoprime hcop]
    exact le_inf h1 h2

lemma ramProdD_principalRamSet_isPrincipal :
    (ramProdD (n := n) (principalRamSet n) (principalRamSet_subset (n := n))).IsPrincipal := by
  by_cases hn1 : n = 1
  · subst hn1
    have hle : Ideal.span ({(⟨1, 1⟩ : QuadRing 1)} : Set (QuadRing 1)) ≤
        ramProdD (n := 1) (principalRamSet 1) (principalRamSet_subset (n := 1)) := by
      refine le_ramProdD_of_forall_ramPrimeD _ _ fun p hp => ?_
      have hp2 : p = 2 := by simpa [principalRamSet] using hp
      subst hp2
      rw [Ideal.span_singleton_le_iff_mem]
      let P2 := ramPrimeD (n := 1) 2 Nat.prime_two (by decide)
      have hPmax : P2.IsMaximal := (ramPrimeD_spec (n := 1) Nat.prime_two (by decide)).1
      have hPsq : P2 ^ 2 = Ideal.span ({((2 : ℕ) : QuadRing 1)} : Set (QuadRing 1)) :=
        (ramPrimeD_spec (n := 1) Nat.prime_two (by decide)).2.2.1
      have h2mem : ((2 : ℕ) : QuadRing 1) ∈ P2 := by
        have : P2 ^ 2 ≤ P2 := by rw [sq]; exact Ideal.mul_le_left
        rw [hPsq] at this; exact this (Ideal.subset_span rfl)
      have hsq : (⟨1, 1⟩ : QuadRing 1) * ⟨1, 1⟩ = ((2 : ℕ) : QuadRing 1) * ⟨0, 1⟩ := by
        ext
        · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_natCast]
          simp [quadA]
        · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_natCast]
          simp [quadB]
      have hmem2 : (⟨1, 1⟩ : QuadRing 1) * ⟨1, 1⟩ ∈ P2 := by
        rw [hsq]; exact Ideal.mul_mem_right _ _ h2mem
      exact (hPmax.isPrime.mem_or_mem hmem2).elim id id
    have hnorm : Ideal.absNorm (Ideal.span ({(⟨1, 1⟩ : QuadRing 1)} : Set (QuadRing 1))) =
        Ideal.absNorm (ramProdD (n := 1) (principalRamSet 1) (principalRamSet_subset (n := 1))) := by
      rw [absNorm_span_singleton_quadRing, absNorm_ramProdD, quadRing_norm_eq]
      simp [principalRamSet, quadA, quadB]
    have heq := eq_of_le_of_absNorm_eq hle (ramProdD_ne_bot _ _) hnorm
    rw [← heq]; exact ⟨⟨⟨1, 1⟩, rfl⟩⟩
  · by_cases h3 : n % 8 = 3
    · have hodd : oddPart n = n := by simp [oddPart]; omega
      have hS_eq : principalRamSet n = (oddPart n).primeFactors := by
        simp [principalRamSet, hn1, hodd]
      have hram_eq : ramProdD (n := n) (principalRamSet n) (principalRamSet_subset (n := n)) =
          ramOddIdeal (n := n) := by
        unfold ramProdD ramOddIdeal ramPrime
        refine Finset.prod_bij (fun x _ => ⟨x.1, hS_eq ▸ x.2⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun x _ y _ h => Subtype.ext (Subtype.mk.inj h))
          (fun y _ => ⟨⟨y.1, hS_eq.symm ▸ y.2⟩, Finset.mem_attach _ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hram_eq, ramOddIdeal_eq_explicit]
      simp only [h3, ↓reduceIte]
      exact ⟨⟨2 * QuadraticAlgebra.omega - 1, rfl⟩⟩
    · -- Both n % 8 = 1 (n > 1) and n % 8 = 2: generator is ω
      have hle : Ideal.span ({(QuadraticAlgebra.omega : QuadRing n)} : Set (QuadRing n)) ≤
          ramProdD (n := n) (principalRamSet n) (principalRamSet_subset (n := n)) := by
        refine le_ramProdD_of_forall_ramPrimeD _ _ fun p hp => ?_
        have hpmem : p ∈ n.primeFactors := by simpa [principalRamSet, hn1] using hp
        have hp_prime := Nat.prime_of_mem_primeFactors hpmem
        have hpn := Nat.dvd_of_mem_primeFactors hpmem
        rw [Ideal.span_singleton_le_iff_mem]
        let Pp := ramPrimeD (n := n) p hp_prime (Nat.dvd_of_mem_primeFactors (principalRamSet_subset hp))
        have hPmax : Pp.IsMaximal := (ramPrimeD_spec (n := n) hp_prime _).1
        have hPsq : Pp ^ 2 = Ideal.span ({(p : QuadRing n)} : Set (QuadRing n)) :=
          (ramPrimeD_spec (n := n) hp_prime _).2.2.1
        have hpmemP : (p : QuadRing n) ∈ Pp := by
          have : Pp ^ 2 ≤ Pp := by rw [sq]; exact Ideal.mul_le_left
          rw [hPsq] at this; exact this (Ideal.subset_span rfl)
        obtain ⟨k, hk⟩ := hpn
        have hn_cast : (n : QuadRing n) = (p : QuadRing n) * (k : QuadRing n) := by exact_mod_cast hk
        have hw2 : (QuadraticAlgebra.omega : QuadRing n) * QuadraticAlgebra.omega = -(n : QuadRing n) := by
          ext
          · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]
            simp only [QuadraticAlgebra.omega, quadA, h3, ↓reduceIte]; ring
          · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_natCast]
            simp only [QuadraticAlgebra.omega, quadB, h3, ↓reduceIte]; ring
        have hmem2 : (QuadraticAlgebra.omega : QuadRing n) * QuadraticAlgebra.omega ∈ Pp := by
          rw [hw2, hn_cast]; exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hpmemP)
        exact (hPmax.isPrime.mem_or_mem hmem2).elim id id
      have hnorm : Ideal.absNorm (Ideal.span ({(QuadraticAlgebra.omega : QuadRing n)} : Set (QuadRing n))) =
          Ideal.absNorm (ramProdD (n := n) (principalRamSet n) (principalRamSet_subset (n := n))) := by
        rw [absNorm_span_singleton_quadRing, absNorm_ramProdD, quadRing_norm_eq]
        simp only [principalRamSet, hn1, ↓reduceIte, QuadraticAlgebra.omega, quadA, quadB, h3]
        rw [Nat.prod_primeFactors_of_squarefree hnFact.out.1]
        have : (0 : ℤ) ^ 2 + 0 * 0 * 1 - -(n : ℤ) * 1 ^ 2 = (n : ℤ) := by ring
        rw [this]; exact Int.natAbs_natCast n
      have heq := eq_of_le_of_absNorm_eq hle (ramProdD_ne_bot _ _) hnorm
      rw [← heq]; exact ⟨⟨QuadraticAlgebra.omega, rfl⟩⟩

private lemma one_le_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have : x ≤ -1 ∨ 1 ≤ x := by omega
  rcases this with h | h <;> nlinarith

private lemma not_two_eq_odd_mul_sq {k : ℕ} (hk : Odd k) (y : ℤ) :
    (2 : ℤ) ≠ (k : ℤ) * y ^ 2 := by
  intro heq
  rcases hk with ⟨s, rfl⟩
  rcases Int.even_or_odd y with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h4 : (4 : ℤ) * (((2 * s + 1 : ℕ) : ℤ) * t ^ 2) = 2 := by
      calc (4 : ℤ) * (((2 * s + 1 : ℕ) : ℤ) * t ^ 2)
          = ((2 * s + 1 : ℕ) : ℤ) * (t + t) ^ 2 := by ring
        _ = 2 := heq.symm
    omega
  · have h2 : (2 : ℤ) * (4 * (s : ℤ) * t ^ 2 + 4 * (s : ℤ) * t + (s : ℤ) + 2 * t ^ 2 + 2 * t) + 1 = 2 := by
      have hcast : ((2 * s + 1 : ℕ) : ℤ) = 2 * (s : ℤ) + 1 := by push_cast; ring
      rw [hcast] at heq
      calc (2 : ℤ) * (4 * (s : ℤ) * t ^ 2 + 4 * (s : ℤ) * t + (s : ℤ) + 2 * t ^ 2 + 2 * t) + 1
          = (2 * (s : ℤ) + 1) * (2 * t + 1) ^ 2 := by ring
        _ = 2 := heq.symm
    omega

/-- Exact characterization of which products of distinct ramified primes are principal:
ONLY `S = ∅` and `S = principalRamSet n`! -/
theorem ramProdD_isPrincipal_iff (S : Finset ℕ) (hS : S ⊆ (quadDisc n).primeFactors) :
    (ramProdD (n := n) S hS).IsPrincipal ↔ S = ∅ ∨ S = principalRamSet n := by
  constructor
  · rintro ⟨⟨γ, hγ⟩⟩
    have hγ_span : ramProdD (n := n) S hS = Ideal.span ({γ} : Set (QuadRing n)) := hγ
    set mS := ∏ p ∈ S, p
    have hmS_eq : Ideal.absNorm (ramProdD (n := n) S hS) = mS := absNorm_ramProdD S hS
    have hnorm : γ.norm = (mS : ℤ) := by
      have h1 := congrArg Ideal.absNorm hγ_span
      rw [hmS_eq, absNorm_span_singleton_quadRing] at h1
      rw [← Int.natAbs_of_nonneg (quadRing_norm_nonneg γ), ← h1]
    have hS_primes : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
    have hmS_sf : Squarefree mS := by
      have hprod_sf : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert p T hp ih =>
          intro hT
          rw [Finset.prod_insert hp]
          have hp_prime := hT p (Finset.mem_insert_self p T)
          have hT_sf := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
          have hcop : p.Coprime (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp_prime (hT q (Finset.mem_insert_of_mem hq))).mpr
                (fun h => hp (h ▸ hq))
          exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hT_sf⟩
      exact hprod_sf S hS_primes
    have hmS_pos : 0 < mS := Finset.prod_pos fun p hp => (hS_primes p hp).pos
    rcases hnFact.out.2 with h1 | h2 | h3
    · -- n % 8 = 1: D = 4n, b = 0, mS = x^2 + n * y^2
      have hnorm_xy : (mS : ℤ) = γ.re ^ 2 + (n : ℤ) * γ.im ^ 2 := by
        have hq := quadRing_norm_eq γ
        rw [hnorm] at hq
        simp only [quadA, quadB, show n % 8 ≠ 3 by omega, ↓reduceIte] at hq
        linarith
      have hS_sub_2n : S ⊆ insert 2 n.primeFactors := by
        intro p hp
        have hmem := hS hp
        rw [Nat.mem_primeFactors] at hmem
        have hD : quadDisc n = 4 * n := by simp [quadDisc]; omega
        rw [hD] at hmem
        rcases hmem.1.dvd_mul.mp hmem.2.1 with hp4 | hpn
        · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hmem.1 Nat.prime_two).mp
            (hmem.1.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4))
          exact Finset.mem_insert.mpr (Or.inl this)
        · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hmem.1, hpn, hnFact.out.ne_zero⟩)
      let S_odd := S.erase 2
      have hSodd_sub : S_odd ⊆ n.primeFactors := by
        intro p hp
        rcases Finset.mem_insert.mp (hS_sub_2n (Finset.mem_of_mem_erase hp)) with rfl | hmem
        · exact absurd (Finset.ne_of_mem_erase hp) (by simp)
        · exact hmem
      set m_odd := ∏ p ∈ S_odd, p
      have hm_odd_dvd_n : m_odd ∣ n := by
        have h1' : m_odd ∣ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hSodd_sub
        rwa [Nat.prod_primeFactors_of_squarefree hnFact.out.1] at h1'
      obtain ⟨k, hk⟩ := hm_odd_dvd_n
      have hk_pos : 0 < k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; exact hnFact.out.ne_zero hk
      have hm_odd_pos : 0 < m_odd := Finset.prod_pos fun p hp => (hS_primes p (Finset.mem_of_mem_erase hp)).pos
      have hm_odd_sf : Squarefree m_odd :=
        hmS_sf.squarefree_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 S))
      have hm_odd_odd : Odd m_odd := Odd.of_dvd_nat (by rw [Nat.odd_iff]; omega) ⟨k, hk⟩
      have hk_odd : Odd k := (Nat.odd_mul.mp (hk.symm ▸ (show Odd n by rw [Nat.odd_iff]; omega))).2
      have hmS_split : mS = (if 2 ∈ S then 2 else 1) * m_odd := by
        dsimp only [mS, m_odd, S_odd]
        split_ifs with h2S
        · exact (Finset.mul_prod_erase S _ h2S).symm
        · rw [one_mul, Finset.erase_eq_of_notMem h2S]
      have hm_odd_dvd_re : (m_odd : ℤ) ∣ γ.re := by
        refine dvd_int_of_squarefree_forall_prime hm_odd_sf fun p hp hpm => ?_
        have hpn : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (hpm.trans ⟨k, hk⟩)
        have hpmS : (p : ℤ) ∣ (mS : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hpm.trans (hmS_split ▸ dvd_mul_left m_odd _))
        have hpre2 : (p : ℤ) ∣ γ.re ^ 2 := by
          have : γ.re ^ 2 = (mS : ℤ) - (n : ℤ) * γ.im ^ 2 := by linarith
          rw [this]; exact dvd_sub hpmS (dvd_mul_of_dvd_left hpn _)
        exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpre2
      obtain ⟨x', hx'⟩ := hm_odd_dvd_re
      have heq_red : (if 2 ∈ S then (2 : ℤ) else 1) = (m_odd : ℤ) * x' ^ 2 + (k : ℤ) * γ.im ^ 2 := by
        have hmul : (m_odd : ℤ) * (if 2 ∈ S then (2 : ℤ) else 1) =
            (m_odd : ℤ) * ((m_odd : ℤ) * x' ^ 2 + (k : ℤ) * γ.im ^ 2) := by
          have h1' : (mS : ℤ) = (if 2 ∈ S then (2 : ℤ) else 1) * (m_odd : ℤ) := by
            split_ifs at hmS_split ⊢ <;> exact_mod_cast hmS_split
          have h2' : (n : ℤ) = (m_odd : ℤ) * (k : ℤ) := by exact_mod_cast hk
          calc (m_odd : ℤ) * (if 2 ∈ S then (2 : ℤ) else 1) = (mS : ℤ) := by rw [h1']; ring
            _ = γ.re ^ 2 + (n : ℤ) * γ.im ^ 2 := hnorm_xy
            _ = ((m_odd : ℤ) * x') ^ 2 + ((m_odd : ℤ) * (k : ℤ)) * γ.im ^ 2 := by rw [hx', h2']
            _ = (m_odd : ℤ) * ((m_odd : ℤ) * x' ^ 2 + (k : ℤ) * γ.im ^ 2) := by ring
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm_odd_pos.ne') hmul
      by_cases h2S : 2 ∈ S
      · simp only [h2S, ↓reduceIte] at heq_red
        have hx'ne : x' ≠ 0 := by
          intro h0; rw [h0] at heq_red
          exact not_two_eq_odd_mul_sq hk_odd γ.im (by linarith)
        have hy_ne : γ.im ≠ 0 := by
          intro h0; rw [h0] at heq_red
          exact not_two_eq_odd_mul_sq hm_odd_odd x' (by linarith)
        have hx2 : 1 ≤ x' ^ 2 := one_le_sq_of_ne_zero hx'ne
        have hy2 : 1 ≤ γ.im ^ 2 := one_le_sq_of_ne_zero hy_ne
        have hm_odd_1 : m_odd = 1 := by nlinarith
        have hk_1 : k = 1 := by nlinarith
        have hn1 : n = 1 := by rw [hk, hm_odd_1, hk_1]
        right
        have hSodd_empty : S_odd = ∅ :=
          prod_primeFactors_eq_of_subset (fun p hp => hS_primes p (Finset.mem_of_mem_erase hp))
            (by simp) (by simpa [m_odd] using hm_odd_1)
        have hS_eq : S = {2} :=
          (Finset.insert_erase h2S).symm.trans (by rw [show S.erase 2 = ∅ from hSodd_empty]; rfl)
        simp [principalRamSet, hn1, hS_eq]
      · simp only [h2S, ↓reduceIte] at heq_red
        have hS_eq_Sodd : S = S_odd := (Finset.erase_eq_of_notMem h2S).symm
        by_cases hy0 : γ.im = 0
        · rw [hy0] at heq_red
          have hx'ne : x' ≠ 0 := by intro h0; rw [h0] at heq_red; norm_num at heq_red
          have hx2 : 1 ≤ x' ^ 2 := one_le_sq_of_ne_zero hx'ne
          have hm1 : m_odd = 1 := by nlinarith
          left
          rw [hS_eq_Sodd]
          exact prod_primeFactors_eq_of_subset (fun p hp => hS_primes p (Finset.mem_of_mem_erase hp))
            (by simp) (by simpa [m_odd] using hm1)
        · have hy2 : 1 ≤ γ.im ^ 2 := one_le_sq_of_ne_zero hy0
          have hk1 : k = 1 := by nlinarith [sq_nonneg x']
          have hm_n : m_odd = n := by rw [hk, hk1, mul_one]
          have hS_eq_n : S = n.primeFactors := by
            rw [hS_eq_Sodd]
            exact prod_primeFactors_eq_of_subset (fun p hp => hS_primes p (Finset.mem_of_mem_erase hp))
              (fun p hp => Nat.prime_of_mem_primeFactors hp)
              (by simpa [m_odd, Nat.prod_primeFactors_of_squarefree hnFact.out.1] using hm_n)
          by_cases hn1 : n = 1
          · left; rw [hS_eq_n, hn1]; simp
          · right; simp [principalRamSet, hn1, hS_eq_n]
    · -- n % 8 = 2: D = 4n, b = 0, D.primeFactors = n.primeFactors
      have hnorm_xy : (mS : ℤ) = γ.re ^ 2 + (n : ℤ) * γ.im ^ 2 := by
        have hq := quadRing_norm_eq γ
        rw [hnorm] at hq
        simp only [quadA, quadB, show n % 8 ≠ 3 by omega, ↓reduceIte] at hq
        linarith
      have hS_sub_n : S ⊆ n.primeFactors := by
        intro p hp
        have hmem := hS hp
        rw [Nat.mem_primeFactors] at hmem ⊢
        have hD : quadDisc n = 4 * n := by simp [quadDisc]; omega
        rw [hD] at hmem
        rcases hmem.1.dvd_mul.mp hmem.2.1 with hp4 | hpn
        · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hmem.1 Nat.prime_two).mp
            (hmem.1.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4))
          exact ⟨hmem.1, hp2 ▸ (show 2 ∣ n by omega), hnFact.out.ne_zero⟩
        · exact ⟨hmem.1, hpn, hnFact.out.ne_zero⟩
      have hmS_dvd_n : mS ∣ n := by
        have := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hS_sub_n
        rwa [Nat.prod_primeFactors_of_squarefree hnFact.out.1] at this
      obtain ⟨k, hk⟩ := hmS_dvd_n
      have hk_pos : 0 < k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; exact hnFact.out.ne_zero hk
      have hmS_dvd_re : (mS : ℤ) ∣ γ.re := by
        refine dvd_int_of_squarefree_forall_prime hmS_sf fun p hp hpm => ?_
        have hpn : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (hpm.trans ⟨k, hk⟩)
        have hpre2 : (p : ℤ) ∣ γ.re ^ 2 := by
          have : γ.re ^ 2 = (mS : ℤ) - (n : ℤ) * γ.im ^ 2 := by linarith
          rw [this]; exact dvd_sub (Int.natCast_dvd_natCast.mpr hpm) (dvd_mul_of_dvd_left hpn _)
        exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpre2
      obtain ⟨x', hx'⟩ := hmS_dvd_re
      have heq_red : (1 : ℤ) = (mS : ℤ) * x' ^ 2 + (k : ℤ) * γ.im ^ 2 := by
        have hmul : (mS : ℤ) * 1 = (mS : ℤ) * ((mS : ℤ) * x' ^ 2 + (k : ℤ) * γ.im ^ 2) := by
          have h2' : (n : ℤ) = (mS : ℤ) * (k : ℤ) := by exact_mod_cast hk
          calc (mS : ℤ) * 1 = (mS : ℤ) := mul_one _
            _ = γ.re ^ 2 + (n : ℤ) * γ.im ^ 2 := hnorm_xy
            _ = ((mS : ℤ) * x') ^ 2 + ((mS : ℤ) * (k : ℤ)) * γ.im ^ 2 := by rw [hx', h2']
            _ = (mS : ℤ) * ((mS : ℤ) * x' ^ 2 + (k : ℤ) * γ.im ^ 2) := by ring
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hmS_pos.ne') hmul
      by_cases hy0 : γ.im = 0
      · rw [hy0] at heq_red
        have hx'ne : x' ≠ 0 := by intro h0; rw [h0] at heq_red; norm_num at heq_red
        have hx2 : 1 ≤ x' ^ 2 := one_le_sq_of_ne_zero hx'ne
        have hm1 : mS = 1 := by nlinarith
        left
        exact prod_primeFactors_eq_of_subset hS_primes (by simp) (by simpa [mS] using hm1)
      · have hy2 : 1 ≤ γ.im ^ 2 := one_le_sq_of_ne_zero hy0
        have hk1 : k = 1 := by nlinarith [sq_nonneg x']
        have hm_n : mS = n := by rw [hk, hk1, mul_one]
        have hn1 : n ≠ 1 := by omega
        right
        simp only [principalRamSet, hn1, ↓reduceIte]
        exact prod_primeFactors_eq_of_subset hS_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (by simpa [mS, Nat.prod_primeFactors_of_squarefree hnFact.out.1] using hm_n)
    · -- n % 8 = 3: D = n, 4 = mS * u'^2 + k * v^2 with mS, k odd
      have hD : quadDisc n = n := by simp [quadDisc, h3]
      have hS_sub_n : S ⊆ n.primeFactors := by rwa [hD] at hS
      have hmS_dvd_n : mS ∣ n := by
        have := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hS_sub_n
        rwa [Nat.prod_primeFactors_of_squarefree hnFact.out.1] at this
      obtain ⟨k, hk⟩ := hmS_dvd_n
      have hk_pos : 0 < k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; exact hnFact.out.ne_zero hk
      have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
      have hmS_odd : Odd mS := Odd.of_dvd_nat hn_odd ⟨k, hk⟩
      have hk_odd : Odd k := (Nat.odd_mul.mp (hk.symm ▸ hn_odd)).2
      have h4 := quadRing_four_mul_norm γ
      rw [hnorm, hD] at h4
      set u := 2 * γ.re + quadB n * γ.im
      have hmS_dvd_u : (mS : ℤ) ∣ u := by
        refine dvd_int_of_squarefree_forall_prime hmS_sf fun p hp hpm => ?_
        have hpn : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (hpm.trans ⟨k, hk⟩)
        have hpu2 : (p : ℤ) ∣ u ^ 2 := by
          have : u ^ 2 = 4 * (mS : ℤ) - (n : ℤ) * γ.im ^ 2 := by linarith
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpm) 4)
            (dvd_mul_of_dvd_left hpn _)
        exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpu2
      obtain ⟨u', hu'⟩ := hmS_dvd_u
      have heq_red : (4 : ℤ) = (mS : ℤ) * u' ^ 2 + (k : ℤ) * γ.im ^ 2 := by
        have hmul : (mS : ℤ) * 4 = (mS : ℤ) * ((mS : ℤ) * u' ^ 2 + (k : ℤ) * γ.im ^ 2) := by
          have h2' : (n : ℤ) = (mS : ℤ) * (k : ℤ) := by exact_mod_cast hk
          calc (mS : ℤ) * 4 = 4 * (mS : ℤ) := mul_comm _ _
            _ = u ^ 2 + (n : ℤ) * γ.im ^ 2 := h4
            _ = ((mS : ℤ) * u') ^ 2 + ((mS : ℤ) * (k : ℤ)) * γ.im ^ 2 := by rw [hu', h2']
            _ = (mS : ℤ) * ((mS : ℤ) * u' ^ 2 + (k : ℤ) * γ.im ^ 2) := by ring
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hmS_pos.ne') hmul
      have hmS_or_k : mS = 1 ∨ k = 1 := by
        by_cases hu0 : u' = 0
        · rw [hu0] at heq_red
          have hk_dvd4 : k ∣ 4 := by
            have hZ : (k : ℤ) ∣ (4 : ℤ) := ⟨γ.im ^ 2, by linarith⟩
            exact Int.natCast_dvd_natCast.mp hZ
          have hk_le : k ≤ 4 := Nat.le_of_dvd (by norm_num) hk_dvd4
          rcases hk_odd with ⟨t, ht⟩
          have : k = 1 ∨ k = 3 := by omega
          rcases this with rfl | h3k
          · exact Or.inr rfl
          · exfalso; rw [h3k] at hk_dvd4; norm_num at hk_dvd4
        · by_cases hy0 : γ.im = 0
          · rw [hy0] at heq_red
            have hm_dvd4 : mS ∣ 4 := by
              have hZ : (mS : ℤ) ∣ (4 : ℤ) := ⟨u' ^ 2, by linarith⟩
              exact Int.natCast_dvd_natCast.mp hZ
            have hm_le : mS ≤ 4 := Nat.le_of_dvd (by norm_num) hm_dvd4
            rcases hmS_odd with ⟨t, ht⟩
            have : mS = 1 ∨ mS = 3 := by omega
            rcases this with h1m | h3m
            · exact Or.inl h1m
            · exfalso; rw [h3m] at hm_dvd4; norm_num at hm_dvd4
          · have hu2 : 1 ≤ u' ^ 2 := one_le_sq_of_ne_zero hu0
            have hy2 : 1 ≤ γ.im ^ 2 := one_le_sq_of_ne_zero hy0
            have hsum_le : mS + k ≤ 4 := by nlinarith
            rcases hmS_odd with ⟨a, ha⟩
            rcases hk_odd with ⟨b, hb⟩
            omega
      rcases hmS_or_k with hm1 | hk1
      · left
        exact prod_primeFactors_eq_of_subset hS_primes (by simp) (by simpa [mS] using hm1)
      · right
        have hm_n : mS = n := by rw [hk, hk1, mul_one]
        have hn1 : n ≠ 1 := by omega
        simp only [principalRamSet, hn1, ↓reduceIte]
        exact prod_primeFactors_eq_of_subset hS_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (by simpa [mS, Nat.prod_primeFactors_of_squarefree hnFact.out.1] using hm_n)
  · rintro (rfl | rfl)
    · rw [ramProdD_empty]; exact ⟨⟨1, by simp⟩⟩
    · exact ramProdD_principalRamSet_isPrincipal

/-- Exact cardinality of the `2`-torsion subgroup of `ClassGroup (QuadRing n)`:
`|Pic[2]| = 2 ^ ((quadDisc n).primeFactors.card - 1)`. -/
theorem card_classGroup_twoTorsion :
    Nat.card (classGroupTwoTorsion n) = 2 ^ ((quadDisc n).primeFactors.card - 1) := by
  classical
  let P := { p : ℕ // p ∈ (quadDisc n).primeFactors }
  let G := P → Multiplicative (ZMod 2)
  let T := classGroupTwoTorsion n
  let clP : P → ClassGroup (QuadRing n) := fun p =>
    ClassGroup.mk0 ⟨ramPrimeD (n := n) p.1 (Nat.prime_of_mem_primeFactors p.2)
        (Nat.dvd_of_mem_primeFactors p.2),
      mem_nonZeroDivisors_of_ne_zero (by
        have := (ramPrimeD_spec (n := n) (Nat.prime_of_mem_primeFactors p.2)
          (Nat.dvd_of_mem_primeFactors p.2)).1
        exact Ideal.IsMaximal.ne_bot_of_isIntegral_int _)⟩
  have hclP_sq : ∀ p : P, clP p ^ 2 = 1 := by
    intro p
    change (ClassGroup.mk0 _) ^ 2 = 1
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    change ((ramPrimeD (n := n) p.1 (Nat.prime_of_mem_primeFactors p.2)
      (Nat.dvd_of_mem_primeFactors p.2)) ^ 2).IsPrincipal
    rw [(ramPrimeD_spec (n := n) (Nat.prime_of_mem_primeFactors p.2)
      (Nat.dvd_of_mem_primeFactors p.2)).2.2.1]
    exact ⟨⟨(p.1 : QuadRing n), rfl⟩⟩
  let φFun : G → ClassGroup (QuadRing n) := fun v =>
    ∏ p : P, if Multiplicative.toAdd (v p) = 1 then clP p else 1
  have hφ_sq : ∀ v : G, φFun v ^ 2 = 1 := by
    intro v
    dsimp only [φFun]
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun p _ => ?_
    split_ifs
    · exact hclP_sq p
    · exact one_pow 2
  have hZ2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  let φ : G →* T :=
    { toFun := fun v => ⟨φFun v, hφ_sq v⟩
      map_one' := by
        apply Subtype.ext
        change (∏ p : P, if Multiplicative.toAdd ((1 : G) p) = 1 then clP p else 1) = 1
        refine Finset.prod_eq_one fun p _ => ?_
        have h0 : Multiplicative.toAdd ((1 : G) p) = (0 : ZMod 2) := rfl
        rw [h0]; simp
      map_mul' := fun v w => by
        apply Subtype.ext
        change (∏ p : P, if Multiplicative.toAdd ((v * w) p) = 1 then clP p else 1) =
          (∏ p : P, if Multiplicative.toAdd (v p) = 1 then clP p else 1) *
          (∏ p : P, if Multiplicative.toAdd (w p) = 1 then clP p else 1)
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        have hadd : Multiplicative.toAdd ((v * w) p) =
            Multiplicative.toAdd (v p) + Multiplicative.toAdd (w p) := rfl
        rw [hadd]
        rcases hZ2_cases (Multiplicative.toAdd (v p)) with ha | ha <;>
          rcases hZ2_cases (Multiplicative.toAdd (w p)) with hb | hb <;>
          rw [ha, hb]
        · simp
        · simp
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          rw [h11]
          simp [← sq, hclP_sq p] }
  let supp : G → Finset ℕ := fun v =>
    ((Finset.univ : Finset P).filter (fun p => Multiplicative.toAdd (v p) = 1)).image Subtype.val
  have hsupp_sub : ∀ v : G, supp v ⊆ (quadDisc n).primeFactors := by
    intro v p hp
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
    exact q.2
  have hφ_eq_ramProdD : ∀ v : G,
      (φ v).1 = ClassGroup.mk0 ⟨ramProdD (n := n) (supp v) (hsupp_sub v),
        mem_nonZeroDivisors_of_ne_zero (ramProdD_ne_bot _ _)⟩ := by
    intro v
    change (∏ p : P, if Multiplicative.toAdd (v p) = 1 then clP p else 1) = _
    rw [← Finset.prod_filter]
    unfold ramProdD
    have hprod_mk0 : ClassGroup.mk0 ⟨∏ x ∈ (supp v).attach,
        ramPrimeD (n := n) x.1 (Nat.prime_of_mem_primeFactors (hsupp_sub v x.2))
          (Nat.dvd_of_mem_primeFactors (hsupp_sub v x.2)),
        mem_nonZeroDivisors_of_ne_zero (ramProdD_ne_bot (supp v) (hsupp_sub v))⟩ =
      ∏ x ∈ (supp v).attach, clP ⟨x.1, hsupp_sub v x.2⟩ := by
      have heq_sub : (⟨∏ x ∈ (supp v).attach,
          ramPrimeD (n := n) x.1 (Nat.prime_of_mem_primeFactors (hsupp_sub v x.2))
            (Nat.dvd_of_mem_primeFactors (hsupp_sub v x.2)),
          mem_nonZeroDivisors_of_ne_zero (ramProdD_ne_bot (supp v) (hsupp_sub v))⟩ : (Ideal (QuadRing n))⁰) =
        ∏ x ∈ (supp v).attach,
          ⟨ramPrimeD (n := n) x.1 (Nat.prime_of_mem_primeFactors (hsupp_sub v x.2))
            (Nat.dvd_of_mem_primeFactors (hsupp_sub v x.2)),
            mem_nonZeroDivisors_of_ne_zero (by
              have := (ramPrimeD_spec (n := n) (Nat.prime_of_mem_primeFactors (hsupp_sub v x.2))
                (Nat.dvd_of_mem_primeFactors (hsupp_sub v x.2))).1
              exact Ideal.IsMaximal.ne_bot_of_isIntegral_int _)⟩ := by
        apply Subtype.ext; simp
      rw [heq_sub, map_prod]
    rw [hprod_mk0]
    refine Finset.prod_bij (fun p hp => ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun p₁ _ p₂ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun x _ => by
        rcases Finset.mem_image.mp x.2 with ⟨p, hp, hpx⟩
        exact ⟨p, hp, Subtype.ext hpx⟩)
      (fun _ _ => rfl)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨C, hC⟩
    obtain ⟨J, hJC, hJst⟩ := exists_selfConj_rep_of_sq_eq_one hC
    obtain ⟨m, S, hS, hm_pos, hJ_eq⟩ := exists_selfConj_factor (nonZeroDivisors.coe_ne_zero J) hJst
    let v : G := fun p => Multiplicative.ofAdd (if p.1 ∈ S then (1 : ZMod 2) else 0)
    have hsupp_v : supp v = S := by
      ext q
      simp only [supp, v, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, toAdd_ofAdd]
      constructor
      · rintro ⟨p, hp, rfl⟩; by_contra hnot; simp [hnot] at hp
      · intro hq; exact ⟨⟨q, hS hq⟩, by simp [hq], rfl⟩
    refine ⟨v, Subtype.ext ?_⟩
    change (φ v).1 = C
    rw [hφ_eq_ramProdD v, ← hJC]
    have hsp_ne : Ideal.span ({(m : QuadRing n)} : Set (QuadRing n)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hm_pos.ne'
    have hJ_sub : J = ⟨Ideal.span ({(m : QuadRing n)} : Set (QuadRing n)),
        mem_nonZeroDivisors_of_ne_zero hsp_ne⟩ *
        ⟨ramProdD (n := n) S hS, mem_nonZeroDivisors_of_ne_zero (ramProdD_ne_bot S hS)⟩ :=
      Subtype.ext hJ_eq
    rw [hJ_sub, map_mul]
    have hprinc : ClassGroup.mk0 ⟨Ideal.span ({(m : QuadRing n)} : Set (QuadRing n)),
        mem_nonZeroDivisors_of_ne_zero hsp_ne⟩ = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨(m : QuadRing n), rfl⟩⟩
    rw [hprinc, one_mul]
    congr 1; apply Subtype.ext; change ramProdD (supp v) (hsupp_sub v) = ramProdD S hS
    congr 1
  let v₀ : G := fun p => Multiplicative.ofAdd (if p.1 ∈ principalRamSet n then (1 : ZMod 2) else 0)
  have hv₀_ne_one : v₀ ≠ 1 := by
    intro h
    obtain ⟨p, hp⟩ := principalRamSet_nonempty (n := n)
    have hpD := principalRamSet_subset hp
    have := congrFun h ⟨p, hpD⟩
    have h1 : Multiplicative.toAdd (v₀ ⟨p, hpD⟩) = (1 : ZMod 2) := by simp [v₀, hp]
    have h0 : Multiplicative.toAdd ((1 : G) ⟨p, hpD⟩) = (0 : ZMod 2) := rfl
    rw [this, h0] at h1
    exact absurd h1 (by decide)
  have hker_eq : (φ.ker : Set G) = {1, v₀} := by
    ext v
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hiff : φ v = 1 ↔ (ramProdD (n := n) (supp v) (hsupp_sub v)).IsPrincipal := by
      rw [Subtype.ext_iff, hφ_eq_ramProdD v]
      exact ClassGroup.mk0_eq_one_iff _
    rw [hiff, ramProdD_isPrincipal_iff]
    constructor
    · rintro (h0 | hS0)
      · left
        funext p
        have hnot : p.1 ∉ supp v := by rw [h0]; simp
        have hvp : Multiplicative.toAdd (v p) ≠ 1 := fun h1 =>
          hnot (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
        rcases hZ2_cases (Multiplicative.toAdd (v p)) with h0' | h1'
        · exact Multiplicative.toAdd.injective h0'
        · exact absurd h1' hvp
      · right
        funext p
        apply Multiplicative.toAdd.injective
        simp only [v₀, toAdd_ofAdd]
        by_cases hp : p.1 ∈ principalRamSet n
        · simp only [hp, ↓reduceIte]
          rw [← hS0] at hp
          rcases Finset.mem_image.mp hp with ⟨q, hq, hqp⟩
          have hqp' : q = p := Subtype.ext hqp
          subst hqp'
          exact (Finset.mem_filter.mp hq).2
        · simp only [hp, ↓reduceIte]
          have hnot : p.1 ∉ supp v := by rwa [hS0]
          have hvp : Multiplicative.toAdd (v p) ≠ 1 := fun h1 =>
            hnot (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
          rcases hZ2_cases (Multiplicative.toAdd (v p)) with h0' | h1'
          · exact h0'
          · exact absurd h1' hvp
    · rintro (rfl | rfl)
      · left
        ext q
        simp only [supp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_exists, not_and]
        intro p hp
        have : Multiplicative.toAdd ((1 : G) p) = (0 : ZMod 2) := rfl
        rw [this] at hp; exact absurd hp (by decide)
      · right
        ext q
        simp only [supp, v₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, toAdd_ofAdd]
        constructor
        · rintro ⟨p, hp, rfl⟩; by_contra hnot; simp [hnot] at hp
        · intro hq; exact ⟨⟨q, principalRamSet_subset hq⟩, by simp [hq], rfl⟩
  have hker_card : Nat.card φ.ker = 2 := by
    have hcard_eq : Nat.card φ.ker = Set.ncard (φ.ker : Set G) := by
      rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card]
      simp [Nat.card_eq_fintype_card]
    rw [hcard_eq, hker_eq, Set.ncard_pair hv₀_ne_one.symm]
  have heq_quot := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hcard_G : Nat.card G = 2 ^ (quadDisc n).primeFactors.card := by
    rw [Nat.card_eq_fintype_card]
    simp only [G, P, Fintype.card_pi, Finset.prod_const]
    have hZ2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    simp [hZ2]
  have hcard_T : Nat.card (G ⧸ φ.ker) = Nat.card T := Nat.card_congr heq_quot.toEquiv
  rw [hcard_G, hcard_T, hker_card] at hlag
  have hpos_pf : 1 ≤ (quadDisc n).primeFactors.card := by
    have hD3 := quadDisc_ge_three hnFact.out
    exact Finset.Nonempty.card_pos (Nat.nonempty_primeFactors.mpr (by omega))
  have hpow : 2 ^ (quadDisc n).primeFactors.card = 2 ^ ((quadDisc n).primeFactors.card - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hpos_pf]
  rw [hpow] at hlag
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) hlag.symm

lemma twoTorsion_card_mul_cOrd :
    (if n % 8 = 3 then 2 else 1) * Nat.card (classGroupTwoTorsion n) =
      2 ^ (oddPart n).primeFactors.card := by
  rw [card_classGroup_twoTorsion]
  rcases hnFact.out.2 with h1 | h2 | h3
  · have hD : quadDisc n = 4 * n := by simp [quadDisc]; omega
    have hodd : oddPart n = n := by simp [oddPart]; omega
    have hpf : (quadDisc n).primeFactors = insert 2 n.primeFactors := by
      rw [hD, Nat.primeFactors_mul (by norm_num) hnFact.out.ne_zero]
      have h4 : (4 : ℕ).primeFactors = {2} := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 (by norm_num), Nat.prime_two.primeFactors]
      rw [h4, Finset.singleton_union]
    have h2not : 2 ∉ n.primeFactors := by
      rw [Nat.mem_primeFactors]; rintro ⟨_, h2n, _⟩; omega
    rw [ite_eq_right_iff.mpr (fun h => by omega), one_mul, hpf, hodd,
      Finset.card_insert_of_notMem h2not, Nat.add_sub_cancel]
  · have hD : quadDisc n = 4 * n := by simp [quadDisc]; omega
    have hodd : oddPart n = n / 2 := by simp [oddPart]; omega
    have hn_eq : n = 2 * oddPart n := by rw [hodd]; omega
    have hpf : (quadDisc n).primeFactors = insert 2 (oddPart n).primeFactors := by
      conv_lhs => rw [hD, hn_eq, ← mul_assoc, show (4 * 2 : ℕ) = 2 ^ 3 by norm_num]
      rw [Nat.primeFactors_mul (by norm_num) (oddPart_pos hnFact.out).ne',
        Nat.primeFactors_pow 2 (by norm_num), Nat.prime_two.primeFactors, Finset.singleton_union]
    have h2not : 2 ∉ (oddPart n).primeFactors := by
      rw [Nat.mem_primeFactors]; rintro ⟨_, h2o, _⟩
      have := Nat.odd_iff.mp (oddPart_odd hnFact.out); omega
    rw [ite_eq_right_iff.mpr (fun h => by omega), one_mul, hpf,
      Finset.card_insert_of_notMem h2not, Nat.add_sub_cancel]
  · have hD : quadDisc n = n := by simp [quadDisc, h3]
    have hodd : oddPart n = n := by simp [oddPart]; omega
    have hpos : 1 ≤ n.primeFactors.card := by
      have : 2 ≤ n := by omega
      exact Finset.Nonempty.card_pos (Nat.nonempty_primeFactors.mpr (by omega))
    rw [ite_eq_left_iff.mpr (fun h => absurd h3 h), hD, hodd, mul_comm, ← pow_succ,
      Nat.sub_add_cancel hpos]

lemma isSquare_class_card_sq_fibers {C : ClassGroup (QuadRing n)}
    (hC : ∃ X : ClassGroup (QuadRing n), X ^ 2 = C) :
    Set.ncard { X : ClassGroup (QuadRing n) | X ^ 2 = C } =
      Nat.card (classGroupTwoTorsion n) := by
  obtain ⟨X₀, rfl⟩ := hC
  rw [← Set.ncard_univ (α := classGroupTwoTorsion n)]
  symm
  refine Set.ncard_congr (fun (T : classGroupTwoTorsion n) _ => X₀ * T.1) ?_ ?_ ?_
  · rintro ⟨T, hT⟩ _
    change (X₀ * T) ^ 2 = X₀ ^ 2
    rw [mul_pow, show T ^ 2 = 1 from hT, mul_one]
  · rintro ⟨T₁, _⟩ ⟨T₂, _⟩ _ _ heq
    exact Subtype.ext (mul_left_cancel heq)
  · intro X hX
    change X ^ 2 = X₀ ^ 2 at hX
    refine ⟨⟨X₀⁻¹ * X, ?_⟩, Set.mem_univ _, by simp⟩
    change (X₀⁻¹ * X) ^ 2 = 1
    rw [mul_pow, inv_pow, hX, inv_mul_cancel]

end TwoTorsion

/-! ### Section 2: Dirichlet Nontriviality and Gauss's Genus Orthogonality Theorem -/

section GenusOrthogonality

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

private lemma jacobiSym_prod_primes (q : ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    jacobiSym q (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym q p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      jacobiSym.mul_right' _ (hs p (Finset.mem_insert_self p s)).ne_zero
        (Finset.prod_pos fun x hx => (hs x (Finset.mem_insert_of_mem hx)).pos).ne',
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

/-- Every odd prime `p` admits a quadratic nonresidue `r : ℕ` coprime to `p`. -/
private lemma exists_jacobiSym_eq_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r : ℕ, r.Coprime p ∧ jacobiSym (r : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
    { toFun := fun u => u ^ 2
      map_one' := one_pow 2
      map_mul' := fun a b => mul_pow a b 2 }
  have hnot_inj : ¬Function.Injective sqHom := by
    intro hinj
    have h1m1 : sqHom 1 = sqHom (-1) := by simp [sqHom]
    have heq : (1 : (ZMod p)ˣ) = -1 := hinj h1m1
    have hval : (1 : ZMod p) = -1 := congrArg Units.val heq
    have h2z : (2 : ZMod p) = 0 := by linear_combination hval
    have hpdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    have := Nat.le_of_dvd (by norm_num) hpdvd
    have := hp.two_le; omega
  have hnot_surj : ¬Function.Surjective sqHom :=
    fun hsurj => hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  have hnot_sq : ¬IsSquare (u.val : ZMod p) := by
    rintro ⟨x, hx⟩
    have hxne : x ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hx; exact u.ne_zero hx
    exact hu (Units.mk0 x hxne) (Units.ext (by simp [sqHom, sq, hx]))
  have hleg : legendreSym p (u.val.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simpa [ZMod.natCast_zmod_val] using hnot_sq
  refine ⟨u.val.val, ?_, ?_⟩
  · have hpos : 0 < u.val.val := Nat.pos_of_ne_zero fun h0 =>
      u.ne_zero ((ZMod.val_eq_zero u.val).mp h0)
    have hlt : u.val.val < p := ZMod.val_lt u.val
    exact (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hpos hd; omega).symm
  · rw [← jacobiSym.legendreSym.to_jacobiSym]; exact hleg

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one] at hb ⊢
  rw [Nat.ModEq.gcd_eq h, hb]

/-- Simultaneous CRT congruence mod `8` and mod each distinct odd prime in `s`. -/
private lemma exists_crt_eight_odd_primes (r8 : ℕ) (hr8 : Odd r8) (f : ℕ → ℕ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ (f p).Coprime p) :
    ∃ a : ℕ, a ≡ r8 [MOD 8] ∧ (∀ p ∈ s, a ≡ f p [MOD p]) ∧
      a.Coprime (8 * ∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨r8, Nat.ModEq.refl _, by simp, ?_⟩
    rw [Finset.prod_empty, mul_one]
    have hcop2 : r8.Coprime 2 := Nat.coprime_two_right.mpr hr8
    simpa using hcop2.pow_right 3
  | @insert p s hp ih =>
    have hp_info := hs p (Finset.mem_insert_self p s)
    have hs_info : ∀ q ∈ s, q.Prime ∧ q ≠ 2 ∧ (f q).Coprime q :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨a₀, ha8, has, hacop⟩ := ih hs_info
    set M := 8 * ∏ q ∈ s, q
    have hMp : M.Coprime p := by
      have h8p : (8 : ℕ).Coprime p := by
        have h2p : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp_info.1).mpr hp_info.2.1.symm
        simpa using h2p.pow_left 3
      have hsp : (∏ q ∈ s, q).Coprime p :=
        Nat.Coprime.prod_left fun q hq =>
          (Nat.coprime_primes (hs_info q hq).1 hp_info.1).mpr (fun h => hp (h ▸ hq))
      exact h8p.mul_left hsp
    obtain ⟨a, haM, hap⟩ := Nat.chineseRemainder hMp a₀ (f p)
    refine ⟨a, ?_, ?_, ?_⟩
    · exact (haM.of_dvd (dvd_mul_right 8 _)).trans ha8
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact hap
      · exact (haM.of_dvd ((Finset.dvd_prod_of_mem _ hqs).trans (dvd_mul_left _ 8))).trans (has q hqs)
    · rw [Finset.prod_insert hp, show 8 * (p * ∏ q ∈ s, q) = M * p by dsimp only [M]; ring]
      exact (coprime_of_modEq haM hacop).mul_right (coprime_of_modEq hap hp_info.2.2)

/-- Every nontrivial divisor `e ∣ oddPart n` (`e > 1`, and `e < n` when `n % 8 = 3`) produces
a genuinely nontrivial genus character `genusChar n e he ≠ 1`. -/
theorem exists_genusChar_eq_neg_one {e : ℕ} (he : e ∣ oddPart n) (he1 : 1 < e)
    (hne_all : n % 8 ≠ 3 ∨ e < oddPart n) :
    ∃ C : ClassGroup (QuadRing n), genusChar n e he C = -1 := by
  have hodd_pos := oddPart_pos hnFact.out
  have hodd_sf := oddPart_squarefree hnFact.out
  have he_odd := odd_of_dvd_oddPart he
  have hpf_e : e.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr he1
  obtain ⟨p₁, hp₁_mem⟩ := hpf_e
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
  have hp₁_dvd : p₁ ∣ e := Nat.dvd_of_mem_primeFactors hp₁_mem
  have hp₁_ne2 : p₁ ≠ 2 := by rcases Odd.of_dvd_nat he_odd hp₁_dvd with ⟨k, rfl⟩; omega
  obtain ⟨r₁, hr₁_cop, hr₁_neg⟩ := exists_jacobiSym_eq_neg_one hp₁ hp₁_ne2
  have hmod_choice : ∃ (r8 : ℕ) (f : ℕ → ℕ),
      Odd r8 ∧
      (∀ p ∈ (oddPart n).primeFactors, p.Prime ∧ p ≠ 2 ∧ (f p).Coprime p) ∧
      (∀ q : ℕ, q.Prime → q > 2 * quadDisc n →
        q ≡ r8 [MOD 8] → (∀ p ∈ (oddPart n).primeFactors, q ≡ f p [MOD p]) →
        kron (signedOdd e) q = -1 ∧ kron (-(quadDisc n : ℤ) / signedOdd e) q = -1) := by
    rcases hnFact.out.2 with h1 | h2 | h3
    · let f : ℕ → ℕ := fun p => if p = p₁ then r₁ else 1
      refine ⟨3, f, ⟨1, rfl⟩, ?_, ?_⟩
      · intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hp_odd := Odd.of_dvd_nat (oddPart_odd hnFact.out) (Nat.dvd_of_mem_primeFactors hp)
        have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
        refine ⟨hp', hp2, ?_⟩
        dsimp only [f]; split_ifs with hpp
        · subst hpp; exact hr₁_cop
        · exact Nat.coprime_one_left p
      · intro q hq hq_gt hq8 hqp
        have hq2 : q ≠ 2 := by have := quadDisc_ge_three hnFact.out; omega
        have hq_odd : Odd q := hq.odd_of_ne_two hq2
        have hkron_e : kron (signedOdd e) q = -1 := by
          rw [kron_signedOdd_eq_jacobiSym he_odd hq.ne_zero,
            ← Nat.prod_primeFactors_of_squarefree (squarefree_of_dvd_oddPart he),
            jacobiSym_prod_primes _ _ fun p hp => Nat.prime_of_mem_primeFactors hp,
            ← Finset.mul_prod_erase _ _ hp₁_mem]
          have h1' : jacobiSym (q : ℤ) p₁ = -1 := by
            have hm := hqp p₁ (Nat.primeFactors_mono he hodd_pos.ne' hp₁_mem)
            have hmod : (q : ℤ) ≡ (r₁ : ℤ) [ZMOD (p₁ : ℤ)] := by
              simpa [f] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, hr₁_neg]
          have hrest : ∏ p ∈ e.primeFactors.erase p₁, jacobiSym (q : ℤ) p = 1 := by
            refine Finset.prod_eq_one fun p hp => ?_
            have hne : p ≠ p₁ := Finset.ne_of_mem_erase hp
            have hm := hqp p (Nat.primeFactors_mono he hodd_pos.ne' (Finset.mem_of_mem_erase hp))
            have hmod : (q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
              simpa [f, hne] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          rw [h1', hrest, mul_one]
        have hkron_d2 : kron (-(quadDisc n : ℤ) / signedOdd e) q = -1 := by
          have hne3 : n % 8 ≠ 3 := by omega
          rw [d2_eq_explicit he, ite_eq_right_iff.mpr (fun h => absurd h hne3),
            ite_eq_left_iff.mpr (fun h => absurd h1 h),
            kron_mul_left _ _ hq.ne_zero, kron_prime_odd _ hq hq2]
          have hq4 : q % 4 = 3 := hq8.of_dvd (show 4 ∣ 8 by norm_num)
          have hneg4 : jacobiSym (-4) q = -1 := by
            rw [show (-4 : ℤ) = (-1) * 4 by ring, jacobiSym.mul_left, jacobiSym_four_eq_one hq_odd,
              mul_one, jacobiSym.at_neg_one hq_odd]
            have hqz : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hq4]; rfl
            rw [hqz]; rfl
          have hq_div_odd : Odd (oddPart n / e) :=
            Odd.of_dvd_nat (oddPart_odd hnFact.out) (Nat.div_dvd_of_dvd he)
          have hq_div : kron (signedOdd (oddPart n / e)) q = 1 := by
            rw [kron_signedOdd_eq_jacobiSym hq_div_odd hq.ne_zero,
              ← Nat.prod_primeFactors_of_squarefree (hodd_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd he)),
              jacobiSym_prod_primes _ _ fun p hp => Nat.prime_of_mem_primeFactors hp]
            refine Finset.prod_eq_one fun p hp => ?_
            have hne : p ≠ p₁ := by
              intro hpeq; subst hpeq
              have hp1_sq : p * p ∣ oddPart n := by
                rw [← Nat.mul_div_cancel' he]
                exact mul_dvd_mul hp₁_dvd (Nat.dvd_of_mem_primeFactors hp)
              exact hp₁.not_isUnit (hodd_sf p hp1_sq)
            have hm := hqp p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd he) hodd_pos.ne' hp)
            have hmod : (q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
              simpa [f, hne] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          rw [hneg4, hq_div]; ring
        exact ⟨hkron_e, hkron_d2⟩
    · let f : ℕ → ℕ := fun p => if p = p₁ then r₁ else 1
      refine ⟨5, f, ⟨2, rfl⟩, ?_, ?_⟩
      · intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hp_odd := Odd.of_dvd_nat (oddPart_odd hnFact.out) (Nat.dvd_of_mem_primeFactors hp)
        have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
        refine ⟨hp', hp2, ?_⟩
        dsimp only [f]; split_ifs with hpp
        · subst hpp; exact hr₁_cop
        · exact Nat.coprime_one_left p
      · intro q hq hq_gt hq8 hqp
        have hq2 : q ≠ 2 := by have := quadDisc_ge_three hnFact.out; omega
        have hq_odd : Odd q := hq.odd_of_ne_two hq2
        have hkron_e : kron (signedOdd e) q = -1 := by
          rw [kron_signedOdd_eq_jacobiSym he_odd hq.ne_zero,
            ← Nat.prod_primeFactors_of_squarefree (squarefree_of_dvd_oddPart he),
            jacobiSym_prod_primes _ _ fun p hp => Nat.prime_of_mem_primeFactors hp,
            ← Finset.mul_prod_erase _ _ hp₁_mem]
          have h1' : jacobiSym (q : ℤ) p₁ = -1 := by
            have hm := hqp p₁ (Nat.primeFactors_mono he hodd_pos.ne' hp₁_mem)
            have hmod : (q : ℤ) ≡ (r₁ : ℤ) [ZMOD (p₁ : ℤ)] := by
              simpa [f] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, hr₁_neg]
          have hrest : ∏ p ∈ e.primeFactors.erase p₁, jacobiSym (q : ℤ) p = 1 := by
            refine Finset.prod_eq_one fun p hp => ?_
            have hne : p ≠ p₁ := Finset.ne_of_mem_erase hp
            have hm := hqp p (Nat.primeFactors_mono he hodd_pos.ne' (Finset.mem_of_mem_erase hp))
            have hmod : (q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
              simpa [f, hne] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          rw [h1', hrest, mul_one]
        have hkron_d2 : kron (-(quadDisc n : ℤ) / signedOdd e) q = -1 := by
          have hne3 : n % 8 ≠ 3 := by omega
          have hne1 : n % 8 ≠ 1 := by omega
          rw [d2_eq_explicit he, ite_eq_right_iff.mpr (fun h => absurd h hne3),
            ite_eq_right_iff.mpr (fun h => absurd h hne1),
            kron_mul_left _ _ hq.ne_zero, kron_prime_odd _ hq hq2]
          have hq8_val : q % 8 = 5 := hq8
          have hq4_val : q % 4 = 1 := by omega
          have hneg8 : jacobiSym (-8) q = -1 := by
            rw [show (-8 : ℤ) = (-1) * (4 * 2) by ring, jacobiSym.mul_left, jacobiSym.mul_left,
              jacobiSym_four_eq_one hq_odd, one_mul, jacobiSym.at_neg_one hq_odd,
              jacobiSym.at_two hq_odd]
            have hqz4 : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hq4_val]; rfl
            have hqz8 : (q : ZMod 8) = 5 := by rw [← ZMod.natCast_mod, hq8_val]; rfl
            rw [hqz4, hqz8]; decide
          have hq_div_odd : Odd (oddPart n / e) :=
            Odd.of_dvd_nat (oddPart_odd hnFact.out) (Nat.div_dvd_of_dvd he)
          have hq_div : kron (signedOdd (oddPart n / e)) q = 1 := by
            rw [kron_signedOdd_eq_jacobiSym hq_div_odd hq.ne_zero,
              ← Nat.prod_primeFactors_of_squarefree (hodd_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd he)),
              jacobiSym_prod_primes _ _ fun p hp => Nat.prime_of_mem_primeFactors hp]
            refine Finset.prod_eq_one fun p hp => ?_
            have hne : p ≠ p₁ := by
              intro hpeq; subst hpeq
              have hp1_sq : p * p ∣ oddPart n := by
                rw [← Nat.mul_div_cancel' he]
                exact mul_dvd_mul hp₁_dvd (Nat.dvd_of_mem_primeFactors hp)
              exact hp₁.not_isUnit (hodd_sf p hp1_sq)
            have hm := hqp p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd he) hodd_pos.ne' hp)
            have hmod : (q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
              simpa [f, hne] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          rw [hneg8, hq_div]; ring
        exact ⟨hkron_e, hkron_d2⟩
    · have he_lt : e < oddPart n := hne_all.resolve_left (not_not.mpr h3)
      have hdiv_gt1 : 1 < oddPart n / e := by
        have := Nat.mul_div_cancel' he
        have := pos_of_dvd_oddPart he
        nlinarith
      obtain ⟨p₂, hp₂_mem⟩ := Nat.nonempty_primeFactors.mpr hdiv_gt1
      have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
      have hp₂_dvd : p₂ ∣ oddPart n / e := Nat.dvd_of_mem_primeFactors hp₂_mem
      have hdiv_odd : Odd (oddPart n / e) := Odd.of_dvd_nat (oddPart_odd hnFact.out) (Nat.div_dvd_of_dvd he)
      have hp₂_ne2 : p₂ ≠ 2 := by rcases Odd.of_dvd_nat hdiv_odd hp₂_dvd with ⟨k, rfl⟩; omega
      have hp₁₂ : p₁ ≠ p₂ := by
        intro heq; subst heq
        have : p₁ * p₁ ∣ oddPart n := by rw [← Nat.mul_div_cancel' he]; exact mul_dvd_mul hp₁_dvd hp₂_dvd
        exact hp₁.not_isUnit (hodd_sf p₁ this)
      obtain ⟨r₂, hr₂_cop, hr₂_neg⟩ := exists_jacobiSym_eq_neg_one hp₂ hp₂_ne2
      let f : ℕ → ℕ := fun p => if p = p₁ then r₁ else if p = p₂ then r₂ else 1
      refine ⟨1, f, ⟨0, rfl⟩, ?_, ?_⟩
      · intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hp_odd := Odd.of_dvd_nat (oddPart_odd hnFact.out) (Nat.dvd_of_mem_primeFactors hp)
        have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
        refine ⟨hp', hp2, ?_⟩
        dsimp only [f]; split_ifs with h1' h2'
        · subst h1'; exact hr₁_cop
        · subst h2'; exact hr₂_cop
        · exact Nat.coprime_one_left p
      · intro q hq _ _ hqp
        have hp₂_not_e : p₂ ∉ e.primeFactors := by
          intro hmem
          have : p₂ * p₂ ∣ oddPart n := by
            rw [← Nat.mul_div_cancel' he]
            exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors hmem) hp₂_dvd
          exact hp₂.not_isUnit (hodd_sf p₂ this)
        have hp₁_not_div : p₁ ∉ (oddPart n / e).primeFactors := by
          intro hmem
          have : p₁ * p₁ ∣ oddPart n := by
            rw [← Nat.mul_div_cancel' he]
            exact mul_dvd_mul hp₁_dvd (Nat.dvd_of_mem_primeFactors hmem)
          exact hp₁.not_isUnit (hodd_sf p₁ this)
        have hkron_e : kron (signedOdd e) q = -1 := by
          rw [kron_signedOdd_eq_jacobiSym he_odd hq.ne_zero,
            ← Nat.prod_primeFactors_of_squarefree (squarefree_of_dvd_oddPart he),
            jacobiSym_prod_primes _ _ fun p hp => Nat.prime_of_mem_primeFactors hp,
            ← Finset.mul_prod_erase _ _ hp₁_mem]
          have h1' : jacobiSym (q : ℤ) p₁ = -1 := by
            have hm := hqp p₁ (Nat.primeFactors_mono he hodd_pos.ne' hp₁_mem)
            have hmod : (q : ℤ) ≡ (r₁ : ℤ) [ZMOD (p₁ : ℤ)] := by
              simpa [f] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, hr₁_neg]
          have hrest : ∏ p ∈ e.primeFactors.erase p₁, jacobiSym (q : ℤ) p = 1 := by
            refine Finset.prod_eq_one fun p hp => ?_
            have hne1 : p ≠ p₁ := Finset.ne_of_mem_erase hp
            have hne2 : p ≠ p₂ := fun h => hp₂_not_e (h ▸ Finset.mem_of_mem_erase hp)
            have hm := hqp p (Nat.primeFactors_mono he hodd_pos.ne' (Finset.mem_of_mem_erase hp))
            have hmod : (q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
              simpa [f, hne1, hne2] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          rw [h1', hrest, mul_one]
        have hkron_d2 : kron (-(quadDisc n : ℤ) / signedOdd e) q = -1 := by
          rw [d2_eq_explicit he, ite_eq_left_iff.mpr (fun h => absurd h3 h),
            kron_signedOdd_eq_jacobiSym hdiv_odd hq.ne_zero,
            ← Nat.prod_primeFactors_of_squarefree (hodd_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd he)),
            jacobiSym_prod_primes _ _ fun p hp => Nat.prime_of_mem_primeFactors hp,
            ← Finset.mul_prod_erase _ _ hp₂_mem]
          have h2' : jacobiSym (q : ℤ) p₂ = -1 := by
            have hm := hqp p₂ (Nat.primeFactors_mono (Nat.div_dvd_of_dvd he) hodd_pos.ne' hp₂_mem)
            have hmod : (q : ℤ) ≡ (r₂ : ℤ) [ZMOD (p₂ : ℤ)] := by
              simpa [f, hp₁₂.symm] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, hr₂_neg]
          have hrest : ∏ p ∈ (oddPart n / e).primeFactors.erase p₂, jacobiSym (q : ℤ) p = 1 := by
            refine Finset.prod_eq_one fun p hp => ?_
            have hne2 : p ≠ p₂ := Finset.ne_of_mem_erase hp
            have hne1 : p ≠ p₁ := fun h => hp₁_not_div (h ▸ Finset.mem_of_mem_erase hp)
            have hm := hqp p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd he) hodd_pos.ne' (Finset.mem_of_mem_erase hp))
            have hmod : (q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
              simpa [f, hne1, hne2] using Int.natCast_modEq_iff.mpr hm
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          rw [h2', hrest, mul_one]
        exact ⟨hkron_e, hkron_d2⟩
  obtain ⟨r8, f, hr8, hf_ok, hkron_ok⟩ := hmod_choice
  obtain ⟨a, ha8, haf, hacop⟩ := exists_crt_eight_odd_primes r8 hr8 f (oddPart n).primeFactors hf_ok
  have hM_eq : 8 * ∏ p ∈ (oddPart n).primeFactors, p = 8 * oddPart n := by
    rw [Nat.prod_primeFactors_of_squarefree hodd_sf]
  rw [hM_eq] at hacop
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * quadDisc n)
      (q := 8 * oddPart n) (a := a) (by omega) hacop
  have hq8 : q ≡ r8 [MOD 8] :=
    (hq_mod.of_dvd (dvd_mul_right 8 (oddPart n))).trans ha8
  have hqp : ∀ p ∈ (oddPart n).primeFactors, q ≡ f p [MOD p] := fun p hp =>
    (hq_mod.of_dvd ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left (oddPart n) 8))).trans (haf p hp)
  obtain ⟨hk1, hk2⟩ := hkron_ok q hq_prime hq_gt hq8 hqp
  have hkD : kron (-(quadDisc n : ℤ)) q = 1 := by
    rw [← signedOdd_mul_d2 he, kron_mul_left _ _ hq_prime.ne_zero, hk1, hk2]; norm_num
  rcases prime_splitting_quadRing (n := n) hq_prime with
    ⟨h0, _⟩ | ⟨_, P₁, _, _, hP1max, _, hP1norm, _, _, _, _⟩ | ⟨hm1, _⟩
  · omega
  · have : P₁.IsMaximal := hP1max
    refine ⟨ClassGroup.mk0 ⟨P₁, mem_nonZeroDivisors_of_ne_zero (Ideal.IsMaximal.ne_bot_of_isIntegral_int P₁)⟩, ?_⟩
    apply Units.ext
    change ((genusChar n e he (ClassGroup.mk0 ⟨P₁, _⟩) : ℤˣ) : ℤ) = -1
    rw [genusChar_mk0_val, hP1norm, tildeChi_prime hq_prime]
    have hq_not_e : ¬(q ∣ e) := by
      intro hqe
      have hle : q ≤ e := Nat.le_of_dvd (pos_of_dvd_oddPart he) hqe
      have hleD : e ≤ quadDisc n := Nat.le_of_dvd (quadDisc_pos hnFact.out) (dvd_quadDisc_of_dvd_oddPart he)
      omega
    simp [tildeChiPrime, hq_not_e, hk1]
  · omega

/-- In any finite commutative group `A` of exponent dividing `2`,
`Nat.card (A →* ℤˣ) = Nat.card A` and characters separate every `a ≠ 1`. -/
private lemma finite_exp2_hom_unitsInt {A : Type*} [CommGroup A] [Finite A]
    (h2 : ∀ a : A, a ^ 2 = 1) :
    Finite (A →* ℤˣ) ∧ Nat.card (A →* ℤˣ) = Nat.card A ∧
    ∀ a : A, a ≠ 1 → ∃ χ : A →* ℤˣ, χ a ≠ 1 := by
  classical
  have hZ2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  let _ : SMul (ZMod 2) (Additive A) := ⟨fun c x => if c = 0 then 0 else x⟩
  let _ : Module (ZMod 2) (Additive A) :=
    Module.ofMinimalAxioms
      (fun c x y => by
        change (if c = 0 then 0 else x + y) = (if c = 0 then 0 else x) + (if c = 0 then 0 else y)
        rcases hZ2 c with rfl | rfl <;> simp)
      (fun c d x => by
        change (if c + d = 0 then 0 else x) = (if c = 0 then 0 else x) + (if d = 0 then 0 else x)
        rcases hZ2 c with rfl | rfl <;> rcases hZ2 d with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          have hxx : x + x = 0 := by
            change Additive.ofMul (Additive.toMul x * Additive.toMul x) = Additive.ofMul 1
            rw [← sq, h2]
          simp [h11, hxx])
      (fun c d x => by
        change (if c * d = 0 then 0 else x) = (if c = 0 then 0 else if d = 0 then 0 else x)
        rcases hZ2 c with rfl | rfl <;> rcases hZ2 d with rfl | rfl <;> simp)
      (fun x => by change (if (1 : ZMod 2) = 0 then 0 else x) = x; simp)
  let _ : Finite (Additive A) := Finite.of_equiv A Additive.ofMul
  let _ : Module.Finite (ZMod 2) (Additive A) := Module.Finite.of_finite
  let b := Module.Free.chooseBasis (ZMod 2) (Additive A)
  let equivHom : (A →* ℤˣ) ≃ (Additive A →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun χ =>
        { toFun := fun x => if χ (Additive.toMul x) = 1 then 0 else 1
          map_add' := fun x y => by
            change (if χ (Additive.toMul x * Additive.toMul y) = 1 then (0 : ZMod 2) else 1) =
              (if χ (Additive.toMul x) = 1 then 0 else 1) + (if χ (Additive.toMul y) = 1 then 0 else 1)
            rw [map_mul]
            rcases Int.units_eq_one_or (χ (Additive.toMul x)) with hx | hx <;>
              rcases Int.units_eq_one_or (χ (Additive.toMul y)) with hy | hy <;>
              rw [hx, hy] <;> decide
          map_smul' := fun c x => by
            change (if χ (Additive.toMul (if c = 0 then 0 else x)) = 1 then (0 : ZMod 2) else 1) =
              c * (if χ (Additive.toMul x) = 1 then 0 else 1)
            rcases hZ2 c with rfl | rfl
            · simp
            · simp }
      invFun := fun L =>
        { toFun := fun a => if L (Additive.ofMul a) = 0 then 1 else -1
          map_one' := by
            change (if L (0 : Additive A) = 0 then (1 : ℤˣ) else -1) = 1
            simp
          map_mul' := fun a b => by
            have hadd : L (Additive.ofMul (a * b)) = L (Additive.ofMul a) + L (Additive.ofMul b) :=
              L.map_add (Additive.ofMul a) (Additive.ofMul b)
            rw [hadd]
            rcases hZ2 (L (Additive.ofMul a)) with hu | hu <;>
              rcases hZ2 (L (Additive.ofMul b)) with hv | hv <;>
              rw [hu, hv] <;> decide }
      left_inv := fun χ => by
        ext a
        dsimp only
        rcases Int.units_eq_one_or (χ a) with h | h <;> simp [h]
      right_inv := fun L => by
        ext x
        change (if (if L x = 0 then (1 : ℤˣ) else -1) = 1 then (0 : ZMod 2) else 1) = L x
        rcases hZ2 (L x) with hc | hc <;> rw [hc] <;> decide }
  let equivDual : (Additive A →ₗ[ZMod 2] ZMod 2) ≃
      (Module.Free.ChooseBasisIndex (ZMod 2) (Additive A) → ZMod 2) :=
    (b.constr (ZMod 2)).symm.toEquiv
  let equivSpace : Additive A ≃ (Module.Free.ChooseBasisIndex (ZMod 2) (Additive A) → ZMod 2) :=
    b.equivFun.toEquiv
  have hfinHom : Finite (A →* ℤˣ) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  refine ⟨hfinHom, ?_, ?_⟩
  · calc Nat.card (A →* ℤˣ)
        = Nat.card (Additive A →ₗ[ZMod 2] ZMod 2) := Nat.card_congr equivHom
      _ = Nat.card (Module.Free.ChooseBasisIndex (ZMod 2) (Additive A) → ZMod 2) :=
            Nat.card_congr equivDual
      _ = Nat.card (Additive A) := (Nat.card_congr equivSpace).symm
      _ = Nat.card A := (Nat.card_congr Additive.ofMul).symm
  · intro a ha
    have hx : Additive.ofMul a ≠ (0 : Additive A) := fun h => ha (Additive.ofMul.injective h)
    have hne : b.equivFun (Additive.ofMul a) ≠ 0 := fun h => hx (b.equivFun.injective (by simpa using h))
    have hex : ∃ i, b.equivFun (Additive.ofMul a) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    let L : Additive A →ₗ[ZMod 2] ZMod 2 := b.coord i
    refine ⟨equivHom.symm L, ?_⟩
    change (if L (Additive.ofMul a) = 0 then (1 : ℤˣ) else -1) ≠ 1
    have hLi : L (Additive.ofMul a) ≠ 0 := hi
    simp [hLi]

private lemma genus_square_kernel {G : Type*} [CommGroup G] (u : G →* G)
    (hu : ∀ x, u x = x ^ 2) (f : G →* ℤˣ) : u.range ≤ f.ker := by
  rintro _ ⟨x,rfl⟩
  change f (u x) = 1
  rw [hu,map_pow]
  rcases Int.units_eq_one_or (f x) with h|h <;> simp [h]

set_option maxHeartbeats 900000 in
/-- Gauss's Genus Theorem: an ideal class `C` is a square in `ClassGroup (QuadRing n)` if and only
if every genus character `genusChar n e he` evaluates to `1` on `C`. -/
theorem mem_sq_iff_forall_genusChar_eq_one (C : ClassGroup (QuadRing n)) :
    (∃ X : ClassGroup (QuadRing n), X ^ 2 = C) ↔
      ∀ (e : ℕ) (he : e ∣ oddPart n), genusChar n e he C = 1 := by
  classical
  constructor
  · rintro ⟨X, rfl⟩ e he
    rw [map_pow]
    rcases Int.units_eq_one_or (genusChar n e he X) with h | h <;> simp [h]
  · intro hall
    let sqHom : ClassGroup (QuadRing n) →* ClassGroup (QuadRing n) :=
      { toFun := fun X => X ^ 2
        map_one' := one_pow 2
        map_mul' := fun X Y => mul_pow X Y 2 }
    let Q := ClassGroup (QuadRing n) ⧸ sqHom.range
    have hQ2 : ∀ q : Q, q ^ 2 = 1 := by
      intro q
      obtain ⟨(X : ClassGroup (QuadRing n)), rfl⟩ := QuotientGroup.mk_surjective (s := sqHom.range) q
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff (X ^ 2)).mpr ⟨X, rfl⟩
    have hcard_Q : Nat.card Q = Nat.card (classGroupTwoTorsion n) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.range
      have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
      have heq_im := QuotientGroup.quotientKerEquivRange sqHom
      have h3 : Nat.card (ClassGroup (QuadRing n) ⧸ sqHom.ker) = Nat.card sqHom.range :=
        Nat.card_congr heq_im.toEquiv
      have hker_eq : Nat.card sqHom.ker = Nat.card (classGroupTwoTorsion n) :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      rw [h3] at h2
      have hpos : 0 < Nat.card sqHom.range := Nat.card_pos
      have hmul : Nat.card Q * Nat.card sqHom.range = Nat.card sqHom.range * Nat.card sqHom.ker :=
        h1.symm.trans h2
      rw [mul_comm (Nat.card sqHom.range)] at hmul
      exact (Nat.eq_of_mul_eq_mul_right hpos hmul).trans hker_eq
    let P := { p : ℕ // p ∈ (oddPart n).primeFactors }
    let V := P → Multiplicative (ZMod 2)
    let eOf : V → ℕ := fun v =>
      ∏ p ∈ (Finset.univ : Finset P).filter (fun p => Multiplicative.toAdd (v p) = 1), p.1
    have heOf_dvd : ∀ v : V, eOf v ∣ oddPart n := by
      intro v
      have hsub : ((Finset.univ : Finset P).filter (fun p => Multiplicative.toAdd (v p) = 1)).image Subtype.val ⊆
          (oddPart n).primeFactors := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩; exact p.2
      have heq : eOf v = ∏ q ∈ ((Finset.univ : Finset P).filter (fun p => Multiplicative.toAdd (v p) = 1)).image Subtype.val, q := by
        dsimp only [eOf]
        rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
      rw [heq]
      have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
      rwa [Nat.prod_primeFactors_of_squarefree (oddPart_squarefree hnFact.out)] at hd
    let liftChar : ∀ v : V, Q →* ℤˣ := fun v =>
      QuotientGroup.lift sqHom.range (genusChar n (eOf v) (heOf_dvd v))
        (genus_square_kernel sqHom (fun _ => rfl) _)
    have hZ2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    let ψ : V →* (Q →* ℤˣ) :=
      { toFun := liftChar
        map_one' := by
          ext X
          change ((genusChar n (eOf 1) (heOf_dvd 1) X : ℤˣ) : ℤ) = 1
          have he1 : eOf 1 = 1 := by
            dsimp only [eOf]
            refine Finset.prod_eq_one fun p hp => ?_
            rw [Finset.mem_filter] at hp
            have h0 : Multiplicative.toAdd ((1 : V) p) = (0 : ZMod 2) := rfl
            rw [h0] at hp; exact absurd hp.2 (by decide)
          have hch : genusChar n (eOf 1) (heOf_dvd 1) = genusChar n 1 (one_dvd _) := by congr 1
          rw [hch, genusChar_one_eq_one]; rfl
        map_mul' := fun v w => by
          ext X
          change ((genusChar n (eOf (v * w)) (heOf_dvd (v * w)) X : ℤˣ) : ℤ) =
            ((genusChar n (eOf v) (heOf_dvd v) X : ℤˣ) : ℤ) *
            ((genusChar n (eOf w) (heOf_dvd w) X : ℤˣ) : ℤ)
          let Sv := (Finset.univ : Finset P).filter (fun p => Multiplicative.toAdd (v p) = 1)
          let Sw := (Finset.univ : Finset P).filter (fun p => Multiplicative.toAdd (w p) = 1)
          let Svw := (Finset.univ : Finset P).filter (fun p => Multiplicative.toAdd ((v * w) p) = 1)
          have hSvw_eq : Svw = symmDiff Sv Sw := by
            ext p
            simp only [Svw, Sv, Sw, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
            have hadd : Multiplicative.toAdd ((v * w) p) =
                Multiplicative.toAdd (v p) + Multiplicative.toAdd (w p) := rfl
            rw [hadd]
            rcases hZ2 (Multiplicative.toAdd (v p)) with ha | ha <;>
              rcases hZ2 (Multiplicative.toAdd (w p)) with hb | hb <;>
              rw [ha, hb] <;> decide
          have hgcd_eq : (eOf v).gcd (eOf w) = ∏ p ∈ Sv ∩ Sw, p.1 := by
            have hprod_cop : ∀ A B : Finset P, Disjoint A B →
                (∏ p ∈ A, p.1).Coprime (∏ p ∈ B, p.1) := by
              intro A B hdisj
              refine Nat.Coprime.prod_left fun a ha => Nat.Coprime.prod_right fun b hb => ?_
              have hne : a.1 ≠ b.1 := fun h =>
                Finset.disjoint_left.mp hdisj ha (by convert hb; exact Subtype.ext h)
              exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors a.2)
                (Nat.prime_of_mem_primeFactors b.2)).mpr hne
            have hdisj_v : Disjoint (Sv ∩ Sw) (Sv \ Sw) :=
              Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2
            have hunion_v : (Sv ∩ Sw) ∪ (Sv \ Sw) = Sv := by ext x; simp; tauto
            have hdisj_w : Disjoint (Sv ∩ Sw) (Sw \ Sv) :=
              Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).1
            have hunion_w : (Sv ∩ Sw) ∪ (Sw \ Sv) = Sw := by ext x; simp; tauto
            have hdisj_vw : Disjoint (Sv \ Sw) (Sw \ Sv) :=
              Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
            have hv_split : eOf v = (∏ p ∈ Sv ∩ Sw, p.1) * (∏ p ∈ Sv \ Sw, p.1) := by
              dsimp only [eOf]; rw [← Finset.prod_union hdisj_v, hunion_v]
            have hw_split : eOf w = (∏ p ∈ Sv ∩ Sw, p.1) * (∏ p ∈ Sw \ Sv, p.1) := by
              dsimp only [eOf]; rw [← Finset.prod_union hdisj_w, hunion_w]
            rw [hv_split, hw_split, Nat.gcd_mul_left,
              (hprod_cop (Sv \ Sw) (Sw \ Sv) hdisj_vw).gcd_eq_one, mul_one]
          have he_sym_eq : eOf (v * w) = eOf v * eOf w / ((eOf v).gcd (eOf w)) ^ 2 := by
            have hmul : eOf v * eOf w = eOf (v * w) * ((eOf v).gcd (eOf w)) ^ 2 := by
              have hdisj_v : Disjoint (Sv ∩ Sw) (Sv \ Sw) :=
                Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2
              have hunion_v : (Sv ∩ Sw) ∪ (Sv \ Sw) = Sv := by ext x; simp; tauto
              have hdisj_w : Disjoint (Sv ∩ Sw) (Sw \ Sv) :=
                Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).1
              have hunion_w : (Sv ∩ Sw) ∪ (Sw \ Sv) = Sw := by ext x; simp; tauto
              have hdisj_vw : Disjoint (Sv \ Sw) (Sw \ Sv) :=
                Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
              have hv_split : eOf v = (∏ p ∈ Sv ∩ Sw, p.1) * (∏ p ∈ Sv \ Sw, p.1) := by
                dsimp only [eOf]; rw [← Finset.prod_union hdisj_v, hunion_v]
              have hw_split : eOf w = (∏ p ∈ Sv ∩ Sw, p.1) * (∏ p ∈ Sw \ Sv, p.1) := by
                dsimp only [eOf]; rw [← Finset.prod_union hdisj_w, hunion_w]
              have hvw_split : eOf (v * w) = (∏ p ∈ Sv \ Sw, p.1) * (∏ p ∈ Sw \ Sv, p.1) := by
                dsimp only [eOf]
                rw [show (Finset.univ.filter fun p => Multiplicative.toAdd ((v * w) p) = 1) =
                    (Sv \ Sw) ∪ (Sw \ Sv) by rw [← Finset.symmDiff_def]; exact hSvw_eq,
                  Finset.prod_union hdisj_vw]
              rw [hgcd_eq, hv_split, hw_split, hvw_split]; ring
            have hpos : 0 < ((eOf v).gcd (eOf w)) ^ 2 := by
              rw [hgcd_eq]; exact pow_pos (Finset.prod_pos fun p _ => (Nat.prime_of_mem_primeFactors p.2).pos) 2
            rw [hmul, Nat.mul_div_cancel _ hpos]
          have hsym := genusChar_symmDiff_mul (n := n) (heOf_dvd v) (heOf_dvd w) (he_sym_eq ▸ heOf_dvd (v * w))
          have hch : genusChar n (eOf (v * w)) (heOf_dvd (v * w)) =
              genusChar n (eOf v) (heOf_dvd v) * genusChar n (eOf w) (heOf_dvd w) := by
            rw [← hsym]; congr 1
          rw [hch]; rfl }
    let v_all : V := fun _ => Multiplicative.ofAdd (1 : ZMod 2)
    have hker_card : Nat.card ψ.ker = if n % 8 = 3 then 2 else 1 := by
      have hker_iff : ∀ v : V, v ∈ ψ.ker ↔ eOf v = 1 ∨ (n % 8 = 3 ∧ eOf v = oddPart n) := by
        intro v
        rw [MonoidHom.mem_ker]
        constructor
        · intro hv
          by_contra hnot
          push Not at hnot
          have he_gt1 : 1 < eOf v := by
            have := pos_of_dvd_oddPart (heOf_dvd v); omega
          have hne_all : n % 8 ≠ 3 ∨ eOf v < oddPart n := by
            by_cases h3 : n % 8 = 3
            · right
              have hle := Nat.le_of_dvd (oddPart_pos hnFact.out) (heOf_dvd v)
              have hne := hnot.2 h3
              omega
            · left; exact h3
          obtain ⟨D, hD⟩ := exists_genusChar_eq_neg_one (heOf_dvd v) he_gt1 hne_all
          have h1 : ψ v (QuotientGroup.mk D) = 1 := by rw [hv]; rfl
          change genusChar n (eOf v) (heOf_dvd v) D = 1 at h1
          rw [hD] at h1
          exact absurd h1 (by decide)
        · rintro (h1 | ⟨h3, hall'⟩)
          · ext X
            change ((genusChar n (eOf v) (heOf_dvd v) X : ℤˣ) : ℤ) = 1
            have : genusChar n (eOf v) (heOf_dvd v) = genusChar n 1 (one_dvd _) := by congr 1
            rw [this, genusChar_one_eq_one]; rfl
          · ext X
            change ((genusChar n (eOf v) (heOf_dvd v) X : ℤˣ) : ℤ) = 1
            have hdiv := genusChar_div_eq_of_mod_three h3 (one_dvd (oddPart n))
            simp only [Nat.div_one] at hdiv
            have : genusChar n (eOf v) (heOf_dvd v) = genusChar n (oddPart n) dvd_rfl := by congr 1
            rw [this, hdiv, genusChar_one_eq_one]; rfl
      have hv_eq_one_iff : ∀ v : V, eOf v = 1 ↔ v = 1 := by
        intro v
        constructor
        · intro he1
          funext p
          apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd (v p) = 0
          rcases hZ2 (Multiplicative.toAdd (v p)) with h0 | h1
          · exact h0
          · exfalso
            have hdvd : p.1 ∣ eOf v := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            rw [he1] at hdvd
            exact (Nat.prime_of_mem_primeFactors p.2).ne_one (Nat.dvd_one.mp hdvd)
        · rintro rfl
          dsimp only [eOf]
          refine Finset.prod_eq_one fun p hp => ?_
          rw [Finset.mem_filter] at hp
          have h0 : Multiplicative.toAdd ((1 : V) p) = (0 : ZMod 2) := rfl
          rw [h0] at hp; exact absurd hp.2 (by decide)
      have hv_eq_all_iff : ∀ v : V, eOf v = oddPart n ↔ v = v_all := by
        intro v
        constructor
        · intro heall
          funext p
          apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd (v p) = 1
          by_contra hne
          have hnot : p ∉ (Finset.univ : Finset P).filter (fun q => Multiplicative.toAdd (v q) = 1) := by
            simp [hne]
          have hcop : p.1.Coprime (eOf v) := by
            dsimp only [eOf]
            refine Nat.Coprime.prod_right fun q hq => ?_
            have hne_pq : p.1 ≠ q.1 := fun h => hnot (by convert hq; exact Subtype.ext h)
            exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
              (Nat.prime_of_mem_primeFactors q.2)).mpr hne_pq
          rw [heall] at hcop
          exact (Nat.prime_of_mem_primeFactors p.2).not_isUnit
            (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors p.2))))
        · rintro rfl
          dsimp only [eOf, v_all]
          simp only [toAdd_ofAdd, Finset.filter_true]
          rw [Finset.prod_coe_sort (oddPart n).primeFactors (fun p => p)]
          exact Nat.prod_primeFactors_of_squarefree (oddPart_squarefree hnFact.out)
      have hcard_ker : Nat.card ψ.ker = Set.ncard (ψ.ker : Set V) := by
        rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card]
        simp [Nat.card_eq_fintype_card]
      rw [hcard_ker]
      split_ifs with h3
      · have hset : (ψ.ker : Set V) = {1, v_all} := by
          ext v; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, hker_iff,
            h3, true_and, hv_eq_one_iff, hv_eq_all_iff]
        have hne : (1 : V) ≠ v_all := by
          intro h
          have hodd_gt1 : 1 < oddPart n := by unfold oddPart; split_ifs <;> omega
          obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hodd_gt1
          have := congrFun h ⟨p, hp⟩
          have h0 : Multiplicative.toAdd ((1 : V) ⟨p, hp⟩) = (0 : ZMod 2) := rfl
          have h1 : Multiplicative.toAdd (v_all ⟨p, hp⟩) = (1 : ZMod 2) := rfl
          rw [this, h1] at h0; exact absurd h0 (by decide)
        rw [hset, Set.ncard_pair hne]
      · have hset : (ψ.ker : Set V) = {1} := by
          ext v; simp only [SetLike.mem_coe, Set.mem_singleton_iff, hker_iff, h3, false_and,
            or_false, hv_eq_one_iff]
        rw [hset, Set.ncard_singleton]
    obtain ⟨hfinHom, hdual_card, hdual_sep⟩ := finite_exp2_hom_unitsInt hQ2
    have hcard_V : Nat.card V = 2 ^ (oddPart n).primeFactors.card := by
      rw [Nat.card_eq_fintype_card]
      simp only [V, P, Fintype.card_pi, Finset.prod_const]
      have hZ2' : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      simp [hZ2']
    have hcard_range : Nat.card ψ.range = Nat.card (Q →* ℤˣ) := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
      have heq := QuotientGroup.quotientKerEquivRange ψ
      have hq : Nat.card (V ⧸ ψ.ker) = Nat.card ψ.range := Nat.card_congr heq.toEquiv
      rw [hq, hcard_V, hker_card] at hlag
      rw [hdual_card, hcard_Q]
      have h2t := twoTorsion_card_mul_cOrd (n := n)
      rw [← h2t] at hlag
      have hcpos : 0 < (if n % 8 = 3 then 2 else 1) := by split_ifs <;> norm_num
      exact Nat.eq_of_mul_eq_mul_right hcpos (by linarith)
    have hψ_surj : Function.Surjective ψ := by
      have htop : ψ.range = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_range
      intro χ
      have hmem : χ ∈ ψ.range := by rw [htop]; trivial
      exact hmem
    by_contra hnot_sq
    have hq_ne : (QuotientGroup.mk C : Q) ≠ 1 := by
      intro h1; exact hnot_sq ((QuotientGroup.eq_one_iff C).mp h1)
    obtain ⟨χ, hχ⟩ := hdual_sep (QuotientGroup.mk C) hq_ne
    obtain ⟨v, rfl⟩ := hψ_surj χ
    exact hχ (hall (eOf v) (heOf_dvd v))

open Classical in
/-- Exact genus character orthogonality on `ClassGroup (QuadRing n)`:
`∑_{e ∣ oddPart n} χ_e(C) = 2^{ω(oddPart n)}` if `C ∈ Pic^2`, and `0` otherwise. -/
theorem sum_genusChar_eq_ind_sq (C : ClassGroup (QuadRing n)) :
    ∑ e ∈ (oddPart n).divisors.attach,
      ((genusChar n e.1 (Nat.dvd_of_mem_divisors e.2) C : ℤˣ) : ℤ) =
      if ∃ X : ClassGroup (QuadRing n), X ^ 2 = C then
        (2 ^ (oddPart n).primeFactors.card : ℤ)
      else 0 := by
  have hdiv_card : (oddPart n).divisors.card = 2 ^ (oddPart n).primeFactors.card := by
    have hsf := oddPart_squarefree hnFact.out
    have hpos := oddPart_pos hnFact.out
    have hbij : (oddPart n).divisors = (oddPart n).primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨hd, _⟩
        refine ⟨d.primeFactors, Nat.primeFactors_mono hd hpos.ne',
          Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hd)⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨?_, hpos.ne'⟩
        have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs
        rwa [Nat.prod_primeFactors_of_squarefree hsf] at h1
    rw [hbij, Finset.card_image_of_injOn, Finset.card_powerset]
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    exact prod_primeFactors_eq_of_subset
      (fun p hp => Nat.prime_of_mem_primeFactors (hs₁ hp))
      (fun p hp => Nat.prime_of_mem_primeFactors (hs₂ hp)) heq
  split_ifs with hsq
  · have h1 : ∀ x ∈ (oddPart n).divisors.attach,
        ((genusChar n x.1 (Nat.dvd_of_mem_divisors x.2) C : ℤˣ) : ℤ) = 1 := fun x _ => by
      rw [(mem_sq_iff_forall_genusChar_eq_one C).mp hsq x.1 (Nat.dvd_of_mem_divisors x.2)]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, hdiv_card]
    simp
  · have hnot := (mem_sq_iff_forall_genusChar_eq_one C).not.mp hsq
    push Not at hnot
    obtain ⟨e₀, he₀, hne1⟩ := hnot
    have he₀_neg : ((genusChar n e₀ he₀ C : ℤˣ) : ℤ) = -1 := by
      rcases Int.units_eq_one_or (genusChar n e₀ he₀ C) with h1 | hm1
      · exact absurd h1 hne1
      · rw [hm1]; rfl
    let symOp : ℕ → ℕ := fun e => e₀ * e / (e₀.gcd e) ^ 2
    have hsym_dvd : ∀ e, e ∣ oddPart n → symOp e ∣ oddPart n := by
      intro e he
      set g := e₀.gcd e
      have hg0 : g ∣ e₀ := Nat.gcd_dvd_left e₀ e
      have hge : g ∣ e := Nat.gcd_dvd_right e₀ e
      have h1 : symOp e = (e₀ / g) * (e / g) := by
        have hmul : e₀ * e = (e₀ / g) * (e / g) * g ^ 2 := by
          calc e₀ * e = (e₀ / g * g) * (e / g * g) := by
                rw [Nat.div_mul_cancel hg0, Nat.div_mul_cancel hge]
            _ = (e₀ / g) * (e / g) * g ^ 2 := by ring
        have hgpos : 0 < g ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos hg0 (pos_of_dvd_oddPart he₀)) 2
        dsimp only [symOp]; rw [hmul, Nat.mul_div_cancel _ hgpos]
      rw [h1]
      have hcop : (e₀ / g).Coprime (e / g) := Nat.coprime_div_gcd_div_gcd
        (Nat.pos_of_dvd_of_pos hg0 (pos_of_dvd_oddPart he₀))
      exact hcop.mul_dvd_of_dvd_of_dvd ((Nat.div_dvd_of_dvd hg0).trans he₀)
        ((Nat.div_dvd_of_dvd hge).trans he)
    have hsym_invol : ∀ e, e ∣ oddPart n → symOp (symOp e) = e := by
      intro e he
      set g := e₀.gcd e
      have hg0 : g ∣ e₀ := Nat.gcd_dvd_left e₀ e
      have hge : g ∣ e := Nat.gcd_dvd_right e₀ e
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg0 (pos_of_dvd_oddPart he₀)
      have hsym_eq : symOp e = (e₀ / g) * (e / g) := by
        have hmul : e₀ * e = (e₀ / g) * (e / g) * g ^ 2 := by
          calc e₀ * e = (e₀ / g * g) * (e / g * g) := by
                rw [Nat.div_mul_cancel hg0, Nat.div_mul_cancel hge]
            _ = (e₀ / g) * (e / g) * g ^ 2 := by ring
        dsimp only [symOp]; rw [hmul, Nat.mul_div_cancel _ (pow_pos hg_pos 2)]
      have hgcd2 : e₀.gcd (symOp e) = e₀ / g := by
        rw [hsym_eq]
        have he0_split : e₀ = (e₀ / g) * g := (Nat.div_mul_cancel hg0).symm
        nth_rw 1 [he0_split]
        rw [Nat.gcd_mul_left]
        have hcop_g_eg : g.Coprime (e / g) := by
          refine Nat.coprime_of_dvd fun p hp hpg hpeg => ?_
          have hpsq : p * p ∣ e := by rw [← Nat.mul_div_cancel' hge]; exact mul_dvd_mul hpg hpeg
          exact hp.not_isUnit (squarefree_of_dvd_oddPart he p hpsq)
        rw [hcop_g_eg.gcd_eq_one, mul_one]
      rw [show symOp (symOp e) = e₀ * symOp e / (e₀.gcd (symOp e)) ^ 2 from rfl, hgcd2, hsym_eq]
      have hmul2 : e₀ * ((e₀ / g) * (e / g)) = e * (e₀ / g) ^ 2 := by
        calc e₀ * ((e₀ / g) * (e / g)) = ((e₀ / g) * g) * ((e₀ / g) * (e / g)) := by
              rw [Nat.div_mul_cancel hg0]
          _ = (g * (e / g)) * (e₀ / g) ^ 2 := by ring
          _ = e * (e₀ / g) ^ 2 := by rw [Nat.mul_div_cancel' hge]
      have hdpos : 0 < (e₀ / g) ^ 2 := pow_pos (Nat.div_pos (Nat.le_of_dvd (pos_of_dvd_oddPart he₀) hg0) hg_pos) 2
      rw [hmul2, Nat.mul_div_cancel _ hdpos]
    set S := ∑ e ∈ (oddPart n).divisors.attach,
      ((genusChar n e.1 (Nat.dvd_of_mem_divisors e.2) C : ℤˣ) : ℤ)
    have hS_neg : S = -S := by
      have hbij : S = ∑ e ∈ (oddPart n).divisors.attach,
          ((genusChar n (symOp e.1) (hsym_dvd e.1 (Nat.dvd_of_mem_divisors e.2)) C : ℤˣ) : ℤ) := by
        dsimp only [S]
        refine Finset.sum_bij (fun x _ => ⟨symOp x.1, Nat.mem_divisors.mpr
            ⟨hsym_dvd x.1 (Nat.dvd_of_mem_divisors x.2), (oddPart_pos hnFact.out).ne'⟩⟩)
          (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
        · intro x _ y _ h
          have hv : symOp x.1 = symOp y.1 := Subtype.mk.inj h
          have hx := hsym_invol x.1 (Nat.dvd_of_mem_divisors x.2)
          have hy := hsym_invol y.1 (Nat.dvd_of_mem_divisors y.2)
          exact Subtype.ext (by rw [← hx, hv, hy])
        · intro y _
          refine ⟨⟨symOp y.1, Nat.mem_divisors.mpr
              ⟨hsym_dvd y.1 (Nat.dvd_of_mem_divisors y.2), (oddPart_pos hnFact.out).ne'⟩⟩,
            Finset.mem_attach _ _, Subtype.ext (hsym_invol y.1 (Nat.dvd_of_mem_divisors y.2))⟩
        · intro x _
          have hch : genusChar n x.1 (Nat.dvd_of_mem_divisors x.2) =
              genusChar n (symOp (symOp x.1))
                (hsym_dvd (symOp x.1) (hsym_dvd x.1 (Nat.dvd_of_mem_divisors x.2))) := by
            congr 1; exact (hsym_invol x.1 (Nat.dvd_of_mem_divisors x.2)).symm
          rw [hch]
      nth_rw 1 [hbij]
      have hflip : ∀ x ∈ (oddPart n).divisors.attach,
          ((genusChar n (symOp x.1) (hsym_dvd x.1 (Nat.dvd_of_mem_divisors x.2)) C : ℤˣ) : ℤ) =
            -((genusChar n x.1 (Nat.dvd_of_mem_divisors x.2) C : ℤˣ) : ℤ) := by
        intro x _
        have hmul := genusChar_symmDiff_mul (n := n) he₀ (Nat.dvd_of_mem_divisors x.2)
          (hsym_dvd x.1 (Nat.dvd_of_mem_divisors x.2))
        have hv := congrArg (fun f : ClassGroup (QuadRing n) →* ℤˣ => ((f C : ℤˣ) : ℤ)) hmul
        change ((genusChar n (symOp x.1) (hsym_dvd x.1 (Nat.dvd_of_mem_divisors x.2)) C : ℤˣ) : ℤ) =
          ((genusChar n e₀ he₀ C : ℤˣ) : ℤ) * ((genusChar n x.1 (Nat.dvd_of_mem_divisors x.2) C : ℤˣ) : ℤ) at hv
        rw [hv, he₀_neg]; ring
      rw [Finset.sum_congr rfl hflip, Finset.sum_neg_distrib]
    linarith

end GenusOrthogonality

end Conjectures.MathEncyclopedia.TunnellConverseOdd
