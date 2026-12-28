import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyTrace

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
At fixed denominator the two cusp functions on reduced numerators
depend only on the numerator modulo four. A multiplier that is 1 modulo
four and has character -1 kills both averages. The exception n=1
cannot satisfy the original ternary count.
-/

namespace Farey

def BoundaryStable (F : ℚ → ℤ) : Prop :=
  ∀ {a b q : ℤ}, 0 < q → IsCoprime a q → IsCoprime b q →
    (4 ∣ q → 4 ∣ b-a) → F (fr a q) = F (fr b q)

theorem stable_four : BoundaryStable boundary4 := by
  intro a b q hp ha hb h
  obtain ⟨ha',hq⟩ := fr_num_den hp ha
  obtain ⟨hb',hq'⟩ := fr_num_den hp hb
  unfold boundary4
  rw [ha',hb',hq,hq']
  by_cases hd : 4 ∣ q
  · have ht : 16 ∣ b*q-a*q := by rw [← sub_mul]; exact mul_dvd_mul (h hd) hd
    have hc : a*q % 16 = b*q % 16 := by omega
    unfold cusp4
    rw [hc]
  simp only [ite_eq_right hd]

theorem stable_eight : BoundaryStable boundary8 := by
  intro a b q hp ha hb h
  obtain ⟨ha',hq⟩ := fr_num_den hp ha
  obtain ⟨hb',hq'⟩ := fr_num_den hp hb
  unfold boundary8
  rw [ha',hb',hq,hq']
  by_cases hd : 8 ∣ q
  · have ht : 32 ∣ b*q-a*q := by rw [← sub_mul]; exact mul_dvd_mul (h (by omega)) hd
    have hc : a*q % 32 = b*q % 32 := by omega
    unfold cusp8
    rw [hc]
  simp only [ite_eq_right hd]

lemma BoundaryStable.periodic {F : ℚ → ℤ} (hf : BoundaryStable F) : Function.Periodic F 1 := by
  intro x
  have hp : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  have hh := rat_reduced x
  have H := hf hp (hh.add_mul_right_left 1) hh (by intro h; omega)
  rw [fr_add hp.ne',fr_self,Int.cast_one] at H
  exact H

lemma BoundaryStable.sum_zero {F : ℚ → ℤ} (hf : BoundaryStable F)
    {n : ℕ} [hn : Fact (IsTunnellN n)] (h : n ≠ 1) : average n (quadDisc n) F = 0 := by
  obtain ⟨u,hu,h4⟩ := discChar_boundary_multiplier h
  have hc := discChar_coprime (n := n) (a := u) (by rw [hu]; decide)
  have hN := quadDisc_pos hn.out
  have H := average_mul (dvd_refl (quadDisc n)) hN hc hf.periodic
  have hh : average n (quadDisc n) (fun x => F (u*x)) = average n (quadDisc n) F := by
    apply average_congr_units
    intro i _ hi
    have he : fr (u*i) (quadDisc n) = (u:ℚ)*fr i (quadDisc n) := by
      rw [fr,fr,Int.cast_mul,mul_div_assoc]
    rw [← he]
    apply hf (by omega) (hc.mul_left hi) hi
    intro _
    rw [show (i:ℤ)-u*i = -(u-1)*i by ring]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr h4) _
  rw [hh,hu,Int.cast_id,neg_one_mul] at H
  omega

lemma oddSet_one {t : ℤ} (ht : 2 ≤ t) :
    tunnellOddSet 1 t = ({(0,1,0),(0,-1,0)} : Set (ℤ × ℤ × ℤ)) := by
  ext ⟨x,y,z⟩
  simp only [tunnellOddSet,Set.mem_ofPred_eq,Nat.cast_one,one_mul,Set.mem_insert_iff,
    Set.mem_singleton_iff,Prod.mk.injEq]
  constructor
  · intro H
    have hx : x^2 < 1 := by nlinarith [sq_nonneg y,mul_nonneg (show 0 ≤ t by omega) (sq_nonneg z)]
    have hz : z^2 < 1 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have hx' : x = 0 := by nlinarith
    have hz' : z = 0 := by nlinarith
    subst x z
    have hy : y = 1 ∨ y = -1 := by
      apply (mul_eq_zero.mp (show (y-1)*(y+1) = 0 by nlinarith)).imp <;> intro <;> omega
    rcases hy with rfl|rfl <;> simp
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> ring

theorem counts_ne_one {n : ℕ} (h : TunnellCounts n) : n ≠ 1 := by
  rintro rfl
  have H := (tunnellCounts_odd (by decide : Odd 1)).mp h
  rw [oddSet_one (by decide),oddSet_one (by decide),Set.ncard_pair (by decide)] at H
  omega

lemma average_complex_mul (n N : ℕ) (f : ℚ → ℂ) (z : ℂ) :
    average n N (fun x => f x * z) = average n N f * z := by
  simp only [average,Finset.sum_mul,mul_assoc]

lemma average_complex_int (n N : ℕ) (f : ℚ → ℤ) :
    average n N (fun x => (f x : ℂ)) = ((average n N f : ℤ) : ℂ) := by
  simp only [average,Int.cast_sum,Int.cast_mul,Int.cast_id]

lemma average_complex_rat (n N : ℕ) (f : ℚ → ℚ) :
    average n N (fun x => (f x : ℂ)) = ((average n N f : ℚ) : ℂ) := by
  simp only [average,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]

theorem Symbol32.average_eq {n : ℕ} [Fact (IsTunnellN n)] (h : n ≠ 1)
    {J : ℚ → ℂ} (hj : Symbol32 J) :
    2 * average n (quadDisc n) J =
      ((average n (quadDisc n) (periodCandidate 5) : ℚ) : ℂ) * μ J 3 := by
  have H := congrArg (average n (quadDisc n)) (funext (hj.decompose candidate5))
  rw [average_scale,average_add,average_add,average_complex_mul,average_complex_mul,
    average_complex_mul,average_complex_rat,average_complex_int,average_complex_int,
    stable_four.sum_zero h,stable_eight.sum_zero h,Int.cast_zero,zero_mul,zero_mul,add_zero,add_zero] at H
  exact H

theorem Symbol32.zero_of_grid {n : ℕ} [Fact (IsTunnellN n)] {k : OrderKind}
    (hm : OrderMatches k n) (h₁ : GridOne k n) (h₅ : GridPrime k n 5) (h₁₃ : GridPrime k n 13)
    (hz : GrossZero k n) {J : ℚ → ℂ} (hj : Symbol32 J) :
    average n (quadDisc n) J = 0 := by
  have H := hj.average_eq (counts_ne_one ((grossZero_iff_counts hm).mp hz))
  rw [weighted_period_zero hm h₁ h₅ h₁₃ hz,Rat.cast_zero,zero_mul] at H
  exact (mul_eq_zero.mp H).resolve_left (by norm_num)

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
