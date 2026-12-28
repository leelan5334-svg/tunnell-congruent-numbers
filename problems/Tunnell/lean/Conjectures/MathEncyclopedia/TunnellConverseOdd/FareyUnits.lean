import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyAverage

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Separate the units in the enlarged grid from the multiples of p.
There is no coprimality hypothesis between p and the original modulus.
-/

namespace Farey

def unitRange (N : ℕ) := (Finset.range N).filter fun i => i.Coprime N

def unitAverage (n N : ℕ) (F : ℚ → ℚ) :=
  ∑ i ∈ unitRange N, (discChar n i : ℚ)*F (fr i N)

lemma mem_unitRange {N i : ℕ} :
    i ∈ unitRange N ↔ i ∈ Finset.range N ∧ IsCoprime (i:ℤ) (N:ℤ) := by
  rw [unitRange,Finset.mem_filter,coprime_cast]

section
variable {n : ℕ}

lemma average_eq_unit (n : ℕ) [Fact (IsTunnellN n)] (F : ℚ → ℚ) :
    average n (quadDisc n) F = unitAverage n (quadDisc n) F := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i hi h
  have hd : discChar n i = 0 := by
    by_contra he
    exact h (mem_unitRange.mpr ⟨hi,discChar_coprime he⟩)
  rw [hd,Int.cast_zero,zero_mul]

lemma avg_multiples {p : ℕ} (hp : 0 < p) (F : ℚ → ℚ) :
    (∑ i ∈ Finset.range (p*quadDisc n) with p ∣ i,
      (discChar n i : ℚ)*F (fr i (p*quadDisc n))) = (discChar n p : ℚ)*average n (quadDisc n) F := by
  rw [average,Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun i => p*i) (fun i => i/p) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hp),dvd_mul_right _ _⟩
  · intro i hi
    rw [Finset.mem_range,Nat.div_lt_iff_lt_mul hp,mul_comm]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · intro i _
    exact Nat.mul_div_cancel_left _ hp
  · intro i hi
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
  · intro i _
    rw [Nat.cast_mul,fr_mul (by omega : (p:ℤ) ≠ 0),discChar_mul,Int.cast_mul,mul_assoc]

lemma average_prime_lift [Fact (IsTunnellN n)] {p : ℕ} (hp : p.Prime) (F : ℚ → ℚ) :
    average n (p*quadDisc n) F =
      unitAverage n (p*quadDisc n) F + (discChar n p : ℚ)*average n (quadDisc n) F := by
  rw [← avg_multiples hp.pos,add_comm]
  unfold average
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => p ∣ i)]
  congr 1
  symm
  unfold unitAverage
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨ht,h⟩ := Finset.mem_filter.mp hi
    have hcop := (Nat.coprime_mul_iff_right.mp h).1
    exact Finset.mem_filter.mpr ⟨ht,hp.coprime_iff_not_dvd.mp hcop.symm⟩
  · intro i hi hu
    obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hi
    have h : discChar n i = 0 := by
      by_contra h
      have hc := coprime_cast.mp (discChar_coprime h)
      exact hu (Finset.mem_filter.mpr ⟨hi,
        (hp.coprime_iff_not_dvd.mpr hp').symm.mul_right hc⟩)
    simp only [h,Int.cast_zero,zero_mul]

end

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
