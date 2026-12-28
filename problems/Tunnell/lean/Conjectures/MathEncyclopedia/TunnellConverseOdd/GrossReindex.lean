import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossTrace

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Reindex the arithmetic trace by the two actual norms. Multiplying both norms
by a divisor of the odd ramification product preserves the product of their
twisted representation numbers. This accounts for common factors, including
the prime 5 when it divides the discriminant.
-/

section RamifiedNorms

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

lemma rDivisor_one_as_sum (D m : ℕ) :
    rDivisor D 1 m = ∑ j ∈ m.divisors, kron (-(D : ℤ)) j := by
  unfold rDivisor
  conv_rhs => rw [← Nat.sum_div_divisors m (kron (-(D : ℤ)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [kron_one_left (Nat.pos_of_mem_divisors hj).ne', one_mul, Int.ediv_one]

lemma rDivisor_one_mul_ramified {e t : ℕ} (he : e ∣ oddPart n) (ht : 0 < t) :
    rDivisor (quadDisc n) 1 (e * t) = rDivisor (quadDisc n) 1 t := by
  have he0 := (pos_of_dvd_oddPart he).ne'
  rw [rDivisor_one_as_sum, rDivisor_one_as_sum]
  symm
  refine Finset.sum_subset (Nat.divisors_subset_of_dvd (mul_ne_zero he0 ht.ne')
    (dvd_mul_left t e)) ?_
  intro j hj hjt
  apply Classical.byContradiction
  intro hne
  have hj0 := (Nat.pos_of_mem_divisors hj).ne'
  have hcop : j.Coprime e := by
    refine Nat.coprime_of_dvd fun p hp hpj hpe => ?_
    have hpodd := Odd.of_dvd_nat (odd_of_dvd_oddPart he) hpe
    have hp2 : p ≠ 2 := by rcases hpodd with ⟨a,rfl⟩; omega
    have hpD := hpe.trans (dvd_quadDisc_of_dvd_oddPart he)
    have hzero : kron (-(quadDisc n : ℤ)) p = 0 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [kron_prime_odd _ hp hp2, ← jacobiSym.legendreSym.to_jacobiSym,
        legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hpD)
    obtain ⟨r,rfl⟩ := hpj
    have hr : r ≠ 0 := right_ne_zero_of_mul hj0
    exact hne (by rw [kron_mul _ hp.ne_zero hr, hzero, zero_mul])
  exact hjt (Nat.mem_divisors.mpr
    ⟨hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hj), ht.ne'⟩)

/-- Both occurrences of the local sign cancel even if the arguments share
further ramified prime factors. -/
lemma rDivisor_pair_mul_ramified {e f a b : ℕ}
    (he : e ∣ oddPart n) (hf : f ∣ oddPart n) (ha : 0 < a) (hb : 0 < b) :
    rDivisor (quadDisc n) (signedOdd f) (e * a) *
      rDivisor (quadDisc n) (signedOdd f) (e * b) =
    rDivisor (quadDisc n) (signedOdd f) a * rDivisor (quadDisc n) (signedOdd f) b := by
  have he0 := pos_of_dvd_oddPart he
  rw [rDivisor_eq_tildeChi_mul_rDivisor_one hf (Nat.mul_pos he0 ha),
    rDivisor_eq_tildeChi_mul_rDivisor_one hf (Nat.mul_pos he0 hb),
    rDivisor_eq_tildeChi_mul_rDivisor_one hf ha, rDivisor_eq_tildeChi_mul_rDivisor_one hf hb,
    rDivisor_one_mul_ramified he ha, rDivisor_one_mul_ramified he hb,
    tildeChi_mul f he0.ne' ha.ne', tildeChi_mul f he0.ne' hb.ne']
  calc
    _ = tildeChi n f e ^ 2 * (tildeChi n f a * rDivisor (quadDisc n) 1 a *
        (tildeChi n f b * rDivisor (quadDisc n) 1 b)) := by ring
    _ = _ := by rw [tildeChi_sq_eq_one hf he0.ne', one_mul]

end RamifiedNorms

/-- The term with a fixed genus character and two integral norms. -/
def grossKernel (k : OrderKind) (n a b e : ℕ) : ℤ :=
  grossSgn k e * rDivisor (quadDisc n) (signedOdd e) a *
    rDivisor (quadDisc n) (signedOdd e) b

/-- The character indices surviving in a fixed pair of norm shells. -/
def grossWeight (k : OrderKind) (n a b : ℕ) : ℤ :=
  ∑ e ∈ ((oddPart n).gcd b).divisors, grossKernel k n a b e

section SumReindex

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)] {k : OrderKind}

lemma grossConvolution_eq_filter (k : OrderKind) (m : ℕ) {e : ℕ} (he : e ∣ oddPart n) :
    grossConvolution k n m e =
    ∑ b ∈ (grossRange k (m * oddPart n)).filter (fun b => e ∣ b),
      grossKernel k n (m * oddPart n - kScale k * b) b e := by
  have he0 := pos_of_dvd_oddPart he
  have hscale : m * oddPart n = e * (m * (oddPart n / e)) := by
    rw [mul_left_comm e m, Nat.mul_div_cancel' he]
  have hmem : ∀ b : ℕ, e * b ∈ grossRange k (m * oddPart n) ↔
      b ∈ grossRange k (m * (oddPart n / e)) := by
    intro b
    rw [mem_grossRange, mem_grossRange, hscale, mul_left_comm (kScale k) e,
      Nat.mul_lt_mul_left he0, Nat.mul_pos_iff_of_pos_left he0]
  unfold grossConvolution
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun b _ => e * b) ?_ ?_ ?_ ?_
  · exact fun b hb => Finset.mem_filter.mpr ⟨(hmem b).mpr hb, dvd_mul_right e b⟩
  · exact fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left he0 hab
  · intro b hb
    obtain ⟨hb₁,r,hbr⟩ := Finset.mem_filter.mp hb
    subst b
    exact ⟨r,(hmem r).mp hb₁,rfl⟩
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_grossRange.mp hb
    rw [grossKernel, hscale, mul_left_comm (kScale k) e, ← Nat.mul_sub, mul_assoc,
      rDivisor_pair_mul_ramified he he (Nat.sub_pos_of_lt hb₂) hb₁]

theorem grossOffDiagonal_eq_sum_norms (k : OrderKind) (n m : ℕ) [hn : Fact (IsTunnellN n)] :
    grossOffDiagonal k n m =
      ∑ b ∈ grossRange k (m * oddPart n), grossWeight k n (m * oddPart n - kScale k * b) b := by
  classical
  have hd := (oddPart_pos hn.out).ne'
  unfold grossOffDiagonal
  calc
    _ = ∑ e ∈ (oddPart n).divisors, ∑ b ∈ grossRange k (m * oddPart n),
        if e ∣ b then grossKernel k n (m * oddPart n - kScale k * b) b e else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [grossConvolution_eq_filter k m (Nat.dvd_of_mem_divisors he), Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hg := (Nat.gcd_pos_of_pos_left b (oddPart_pos hn.out)).ne'
      have H : ((oddPart n).divisors.filter fun e => e ∣ b) =
          ((oddPart n).gcd b).divisors := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hd, hg,
          ne_eq, not_false_eq_true, and_true]
      rw [← Finset.sum_filter, H, grossWeight]

end SumReindex

end Conjectures.MathEncyclopedia.TunnellConverseOdd
