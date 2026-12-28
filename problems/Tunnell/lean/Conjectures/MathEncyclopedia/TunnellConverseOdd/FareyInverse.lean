import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyUnits
import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyBernoulli

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Inversion of 32 times the numerator on the units of an odd grid.
The same weighted identity holds on the even grids of interest because
both the inverse correction and the character at 32 vanish there.
-/

namespace Farey

def invIndex (N i : ℕ) := residue N (Int.gcdA (32*i) N)

lemma invIndex_spec {N i : ℕ} (hN : 0 < N) (ho : (N:ℤ) % 2 = 1)
    (hi : i ∈ unitRange N) :
    32*(i:ℤ)*invIndex N i ≡ 1 [ZMOD (N:ℤ)] := by
  have hc := (odd32_coprime ho).symm.mul_left (mem_unitRange.mp hi).2
  apply ((residue_congr hN _).mul_left _).trans
  exact (Int.modEq_iff_dvd.mpr (mul_gcdA_sub hc)).symm

lemma invIndex_mem {N i : ℕ} (hN : 0 < N) (ho : (N:ℤ) % 2 = 1)
    (hi : i ∈ unitRange N) : invIndex N i ∈ unitRange N := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (invIndex_spec hN ho hi)
  exact mem_unitRange.mpr ⟨residue_mem hN _,32*i,z,by linear_combination -hz⟩

lemma invIndex_twice {N i : ℕ} (hN : 0 < N) (ho : (N:ℤ) % 2 = 1)
    (hi : i ∈ unitRange N) : invIndex N (invIndex N i) = i := by
  have hj := invIndex_mem hN ho hi
  have hh := invIndex_spec hN ho hi
  rw [mul_right_comm] at hh
  have ht := (invIndex_spec hN ho hj).trans hh.symm
  have hc := (odd32_coprime ho).symm.mul_left (mem_unitRange.mp hj).2
  apply range_congr_eq (residue_mem hN _) (mem_unitRange.mp hi).1
  rw [Int.modEq_iff_dvd]
  apply hc.symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact Int.modEq_iff_dvd.mp ht

lemma invIndex_correction {N i : ℕ} (hN : 0 < N) (ho : (N:ℤ) % 2 = 1)
    (hi : i ∈ unitRange N) : correction (fr i N) = bern (fr (invIndex N i) N) := by
  have hp : (0:ℤ) < N := by omega
  rw [correction_fr hp (mem_unitRange.mp hi).2,ite_eq_left ho,bern_fr _ hp]
  exact invSaw_eq (Int.modEq_iff_dvd.mp (invIndex_spec hN ho hi).symm)

section
variable {n N : ℕ} [hn : Fact (IsTunnellN n)]

lemma invIndex_weight (hd : quadDisc n ∣ N) (hN : 0 < N) (ho : (N:ℤ) % 2 = 1)
    {i : ℕ} (hi : i ∈ unitRange N) :
    discChar n i = discChar n 32 * discChar n (invIndex N i) := by
  have H := discChar_congr (n := n) ((invIndex_spec hN ho hi).of_dvd (by exact_mod_cast hd))
  rw [discChar_mul,discChar_mul,discChar_one] at H
  rcases discChar_values n i with h|h|h <;> rw [h] at H ⊢ <;> ring_nf at H ⊢ <;> omega

lemma unit_correction_odd (hd : quadDisc n ∣ N) (hN : 0 < N) (ho : (N:ℤ) % 2 = 1) :
    unitAverage n N correction = (discChar n 32 : ℚ) * unitAverage n N bern := by
  rw [unitAverage,unitAverage,Finset.mul_sum]
  refine Finset.sum_nbij' (invIndex N) (invIndex N) (fun _ => invIndex_mem hN ho)
    (fun _ => invIndex_mem hN ho) (fun _ => invIndex_twice hN ho)
    (fun _ => invIndex_twice hN ho) ?_
  intro i hi
  rw [invIndex_correction hN ho hi,invIndex_weight hd hN ho hi,Int.cast_mul,mul_assoc]

lemma unit_correction_lift {m : ℕ} (hm : Odd m) :
    unitAverage n (m*quadDisc n) correction =
      (discChar n 32 : ℚ) * unitAverage n (m*quadDisc n) bern := by
  have hpos := Nat.mul_pos hm.pos (quadDisc_pos hn.out)
  have hodd := Nat.odd_iff.mp (hm.mul (oddPart_odd hn.out))
  have he : m*quadDisc n = twoPart n*(m*oddPart n) := by
    rw [quadDisc_eq_twoPart_mul hn.out,mul_left_comm]
  by_cases ho : ((m*quadDisc n:ℕ):ℤ) % 2 = 1
  · exact unit_correction_odd (dvd_mul_left _ m) hpos ho
  have hne : n % 8 ≠ 3 := by
    intro hh
    rw [twoPart,ite_eq_left hh,one_mul] at he
    omega
  have hz : discChar n 32 = 0 := by
    rw [discChar,twoChar,ite_eq_right hne]
    split <;> norm_num [ZMod.χ₄_int_eq_if_mod_four,ZMod.χ₈'_int_eq_if_mod_eight]
  have h32 : ¬ 32 ∣ ((m*quadDisc n:ℕ):ℤ) := by
    rcases twoPart_cases n with h|h|h <;> rw [h] at he <;> omega
  rw [hz,Int.cast_zero,zero_mul,unitAverage]
  apply Finset.sum_eq_zero
  intro i hi
  rw [correction_fr (by omega) (mem_unitRange.mp hi).2,ite_eq_right ho,ite_eq_right h32,mul_zero]

lemma average_correction (n : ℕ) [Fact (IsTunnellN n)] :
    average n (quadDisc n) correction = (discChar n 32 : ℚ) * average n (quadDisc n) bern := by
  rw [average_eq_unit,average_eq_unit]
  simpa only [one_mul] using unit_correction_lift (n := n) (m := 1) (by decide)

theorem average_correction_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    average n (p*quadDisc n) correction =
      (discChar n 32 : ℚ) * average n (quadDisc n) bern := by
  rw [average_prime_lift hp,unit_correction_lift ho,average_correction]
  have H := average_prime_lift (n := n) hp bern
  rw [average_bern_lift hp.pos] at H
  linear_combination -(discChar n 32 : ℚ) * H

end
end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
