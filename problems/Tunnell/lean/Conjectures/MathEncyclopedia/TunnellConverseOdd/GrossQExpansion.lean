import Conjectures.MathEncyclopedia.TunnellConverseOdd.EisensteinW1
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossReindex

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
At every odd index the arithmetic Gross trace is the coefficient of an
explicit sum of products of two genus series. The second series is dilated
by the scale of the order. The extraction operator retains multiples of
the complementary divisor and divides their indices by it.
-/

open scoped Classical

noncomputable def w1Product (k : OrderKind) (n e : ℕ) [Fact (IsTunnellN n)] : PowerSeries ℚ :=
  w1Series n e * PowerSeries.expand (kScale k) (kScale_pos k).ne' (w1Series n e)

noncomputable def extractMultiples {R : Type} [Semiring R] (d : ℕ)
    (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun m => PowerSeries.coeff (m * d) f

noncomputable def grossSeries (k : OrderKind) (n : ℕ) [Fact (IsTunnellN n)] : PowerSeries ℚ :=
  ∑ e ∈ (oddPart n).divisors, (grossSgn k e : ℚ) •
    extractMultiples (oddPart n / e) (w1Product k n e)

section Coefficients

variable {k : OrderKind} {n : ℕ} [hn : Fact (IsTunnellN n)] {m t e : ℕ}

lemma grossScale_even (k : OrderKind) : Even (kScale k) := by cases k <;> decide

lemma w1Product_sum (k : OrderKind) (n e : ℕ) [Fact (IsTunnellN n)] (ht : Odd t) :
    PowerSeries.coeff t (w1Product k n e) =
      ∑ b ∈ insert 0 (grossRange k t), w1Coeff n e (t - kScale k * b) * w1Coeff n e b := by
  have ht0 : 0 < t := by obtain ⟨r,hr⟩ := ht; omega
  rw [w1Product,PowerSeries.coeff_mul]
  simp only [w1Series_coeff,PowerSeries.coeff_expand,mul_ite,mul_zero,← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun b _ => (t - kScale k * b,kScale k * b)) ?_ ?_ ?_ ?_
  · intro b hb
    have hlt : kScale k * b < t := by
      rw [Finset.mem_insert,mem_grossRange] at hb
      rcases hb with rfl|h
      · simpa using ht0
      · exact h.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hlt.le),
      dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (kScale_pos k) (congrArg Prod.snd h)
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hy⟩ := Finset.mem_filter.mp h
    change kScale k ∣ y at hy
    obtain ⟨b,rfl⟩ := hy
    have he : x + kScale k * b = t := Finset.mem_antidiagonal.mp hxy
    have hlt : kScale k * b < t := by
      have hne : kScale k * b ≠ t := fun h =>
        Nat.not_even_iff_odd.mpr ht (h ▸ (grossScale_even k).mul_right b)
      omega
    exact ⟨b,by rw [Finset.mem_insert,mem_grossRange]; omega,
      Prod.ext (show t - kScale k * b = x by omega) rfl⟩
  · intro b _
    dsimp only
    rw [Nat.mul_div_cancel_left _ (kScale_pos k)]

lemma w1Product_coeff (k : OrderKind) (n e : ℕ) [Fact (IsTunnellN n)] (ht : Odd t) :
    PowerSeries.coeff t (w1Product k n e) =
      (rDivisor (quadDisc n) (signedOdd e) t : ℚ) * w1Constant n e +
        ∑ b ∈ grossRange k t, (rDivisor (quadDisc n) (signedOdd e) (t - kScale k * b) : ℚ) *
          (rDivisor (quadDisc n) (signedOdd e) b : ℚ) := by
  have ht0 : 0 < t := by obtain ⟨r,hr⟩ := ht; omega
  have hz : 0 ∉ grossRange k t := by simp [mem_grossRange]
  rw [w1Product_sum k n e ht, Finset.sum_insert hz,mul_zero,Nat.sub_zero,
    w1Coeff_zero,w1Coeff_pos n e ht0]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨hbp,hlt⟩ := mem_grossRange.mp hb
  rw [w1Coeff_pos n e hbp,w1Coeff_pos n e (Nat.sub_pos_of_lt hlt)]

lemma w1_trivial_sign (h : OrderMatches k n) (he : e ∣ oddPart n) (ht : W1Trivial n e) :
    grossSgn k e = 1 := by
  obtain ⟨i,α,hα⟩ := embSet_exists_basepoint h
  rw [← genusChar_jClass_eq_grossSgn h hα he,(w1_genus_trivial he).mpr ht]
  rfl

lemma w1_trivial_count (h : OrderMatches k n) :
    ∑ e ∈ (oddPart n).divisors, (if W1Trivial n e then (1 : ℚ) else 0) = (cOrd k : ℚ) := by
  have hd := (oddPart_pos hn.out).ne'
  have h1 : 1 ∈ (oddPart n).divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hd⟩
  have hD : oddPart n ∈ (oddPart n).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hd⟩
  rw [cOrd_eq_ite h]
  by_cases h3 : n % 8 = 3
  · have hne : oddPart n ≠ 1 := by unfold oddPart; split <;> omega
    have hf : (oddPart n).divisors.filter (W1Trivial n) = {1,oddPart n} := by
      ext e
      simp only [Finset.mem_filter,W1Trivial,h3,true_and,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun a => a.2,fun a => ⟨by rcases a with rfl|rfl <;> assumption,a⟩⟩
    rw [Finset.sum_boole,hf,ite_eq_left h3]
    simp [hne.symm]
  · have hf : (oddPart n).divisors.filter (W1Trivial n) = {1} := by
      ext e
      simp only [Finset.mem_filter,W1Trivial,h3,false_and,or_false,Finset.mem_singleton]
      exact ⟨fun a => a.2,by rintro rfl; exact ⟨h1,rfl⟩⟩
    rw [Finset.sum_boole,hf,ite_eq_right h3]
    simp

end Coefficients

section TraceSeries

open scoped Classical

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] {e m : ℕ}

lemma w1Product_extracted (h : OrderMatches k n) (he : e ∣ oddPart n) (hm : Odd m) :
    (grossSgn k e : ℚ) * PowerSeries.coeff (m * (oddPart n / e)) (w1Product k n e) =
      (if W1Trivial n e then (1 : ℚ) else 0) *
        (w1Mass n * (rDivisor (quadDisc n) 1 m : ℚ)) + (grossConvolution k n m e : ℚ) := by
  have hmp : 0 < m := by obtain ⟨s,hs⟩ := hm; omega
  have hf := Nat.div_dvd_of_dvd he
  have hodd := hm.mul (odd_of_dvd_oddPart hf)
  rw [w1Product_coeff k n e hodd,mul_add]
  congr 1
  · by_cases ht : W1Trivial n e
    · have hp := Nat.mul_pos hmp (pos_of_dvd_oddPart hf)
      rw [w1Constant,ite_eq_left ht,ite_eq_left ht,w1_trivial_sign h he ht,Int.cast_one,
        one_mul,one_mul,w1_trivial_coeff he ht hp,mul_comm m,rDivisor_one_mul_ramified hf hmp,
        mul_comm]
    · rw [w1Constant,ite_eq_right ht,ite_eq_right ht,zero_mul,mul_zero,mul_zero]
  · simp only [grossConvolution,Int.cast_mul,Int.cast_sum]

theorem grossSeries_coeff (h : OrderMatches k n) (hm : Odd m) :
    PowerSeries.coeff m (grossSeries k n) = grossTrace k n m := by
  rw [grossSeries,map_sum]
  calc
    _ = ∑ e ∈ (oddPart n).divisors,
        ((if W1Trivial n e then (1 : ℚ) else 0) *
          (w1Mass n * (rDivisor (quadDisc n) 1 m : ℚ)) + (grossConvolution k n m e : ℚ)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_smul,smul_eq_mul,extractMultiples,PowerSeries.coeff_mk]
      exact w1Product_extracted h (Nat.dvd_of_mem_divisors he) hm
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,w1_trivial_count h,← Int.cast_sum]
      unfold grossTrace grossDiagonal grossOffDiagonal w1Mass
      ring

end TraceSeries

end Conjectures.MathEncyclopedia.TunnellConverseOdd
