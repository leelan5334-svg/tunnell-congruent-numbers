import Conjectures.MathEncyclopedia.TunnellConverseOdd.ManinPeriods

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The periodic first Bernoulli function, with value zero at integers,
and the inverse-numerator correction at the two extreme cusp classes.
-/

namespace Farey

def mark (q a : ℤ) : ℚ := if q ∣ a then 1 else 0
def saw (q a : ℤ) : ℚ := fr (a % q) q - 1/2 + mark q a / 2

def bern (x : ℚ) : ℚ := if Int.fract x = 0 then 0 else Int.fract x - 1/2

lemma mark_congr {q a b : ℤ} (h : a ≡ b [ZMOD q]) : mark q a = mark q b := by
  simp only [mark,h.dvd_iff]

lemma saw_congr {q a b : ℤ} (h : a ≡ b [ZMOD q]) : saw q a = saw q b := by
  rw [saw,saw,mark_congr h,show a % q = b % q from h]

lemma saw_of_dvd {q a : ℤ} (h : q ∣ a) : saw q a = 0 := by
  norm_num [saw,mark,h,Int.emod_eq_zero_of_dvd h]

lemma saw_neg {q : ℤ} (hq : 0 < q) (a : ℤ) : saw q (-a) = -saw q a := by
  by_cases h : q ∣ a
  · rw [saw_of_dvd h,saw_of_dvd (dvd_neg.mpr h),neg_zero]
  have hn : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [saw,mark,fr,Int.neg_emod,dvd_neg,ite_eq_right h,Int.natCast_natAbs,
    abs_of_pos hq,Int.cast_sub,sub_div,div_self hn]
  ring

lemma bern_fr (a : ℤ) {q : ℤ} (hq : 0 < q) : bern (fr a q) = saw q a := by
  have hh : Int.fract (fr a q) = fr (a % q) q := by
    have hp : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
    have he := Int.fract_div_intCast_eq_div_intCast_mod (k := ℚ) (m := a) (n := q.toNat)
    rw [hp,← Int.cast_natCast,hp] at he
    exact he
  unfold bern
  rw [hh]
  by_cases h : q ∣ a
  · rw [saw_of_dvd h,Int.emod_eq_zero_of_dvd h,fr_zero,ite_eq_left rfl]
  have hz : fr (a % q) q ≠ 0 := by
    apply div_ne_zero
    · exact_mod_cast (show a % q ≠ 0 from fun he => h (Int.dvd_of_emod_eq_zero he))
    · exact_mod_cast hq.ne'
  rw [ite_eq_right hz,saw,mark,ite_eq_right h]
  ring

lemma bern_neg (x : ℚ) : bern (-x) = -bern x := by
  have hq : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  rw [← fr_self x,← fr_neg,bern_fr _ hq,bern_fr _ hq,saw_neg hq]

lemma bern_periodic (x : ℚ) (z : ℤ) : bern (x+z) = bern x := by
  simp only [bern,Int.fract_add_intCast]

lemma saw_div {q : ℤ} (hq : 0 < q) (a : ℤ) :
    saw q a = fr a q - ((a / q : ℤ) : ℚ) - 1/2 + mark q a / 2 := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hh : a % q = a - a/q*q := by have := Int.emod_add_ediv_mul a q; omega
  rw [saw,hh,fr,Int.cast_sub,Int.cast_mul,sub_div,mul_div_cancel_right₀ _ hq']
  rfl

def upper (q a : ℤ) : ℤ := -((-a) / q)

lemma lt_upper {q : ℤ} (hq : 0 < q) (z a : ℤ) : z < upper q a ↔ z*q < a := by
  rw [upper,← neg_lt_neg_iff,neg_neg,← not_le,Int.le_ediv_iff_mul_le hq,neg_mul]
  omega

lemma upper_eq {q : ℤ} (hq : 0 < q) (a : ℤ) :
    (upper q a : ℚ) = fr a q - saw q a + (1-mark q a)/2 := by
  have hh := saw_div hq (-a)
  rw [fr_neg,saw_neg hq,show mark q (-a) = mark q a by simp [mark]] at hh
  rw [upper,Int.cast_neg]
  linear_combination -hh

def invSaw (q a : ℤ) := saw q (Int.gcdA a q)

lemma mul_gcdA_sub {q a : ℤ} (h : IsCoprime a q) : q ∣ a*Int.gcdA a q-1 := by
  have H := Int.gcd_eq_gcd_ab a q
  rw [Int.isCoprime_iff_gcd_eq_one.mp h,Nat.cast_one] at H
  exact ⟨-Int.gcdB a q,by linear_combination -H⟩

lemma invSaw_eq {q a u : ℤ} (h : q ∣ a*u-1) : invSaw q a = saw q u := by
  obtain ⟨v,hv⟩ := h
  have hc : IsCoprime a q := ⟨u,-v,by linear_combination hv⟩
  obtain ⟨w,hw⟩ := mul_gcdA_sub hc
  apply saw_congr
  rw [Int.modEq_iff_dvd]
  exact ⟨v*Int.gcdA a q-w*u,by linear_combination Int.gcdA a q*hv-u*hw⟩

lemma invSaw_neg {q a : ℤ} (hq : 0 < q) (h : IsCoprime a q) :
    invSaw q (-a) = -invSaw q a := by
  rw [invSaw_eq (u := -(Int.gcdA a q)) (by rw [neg_mul_neg]; exact mul_gcdA_sub h),saw_neg hq]
  rfl

lemma invSaw_add {q a : ℤ} (h : IsCoprime a q) (z : ℤ) :
    invSaw q (a+z*q) = invSaw q a := by
  apply invSaw_eq
  rw [add_mul,add_sub_right_comm]
  exact dvd_add (mul_gcdA_sub h) (dvd_mul_of_dvd_left (dvd_mul_left q z) _)

def correction (x : ℚ) : ℚ :=
  if (x.den : ℤ) % 2 = 1 then invSaw x.den (32*x.num)
  else if 32 ∣ (x.den : ℤ) then -invSaw x.den x.num else 0

lemma correction_fr {a q : ℤ} (hq : 0 < q) (h : IsCoprime a q) :
    correction (fr a q) =
      if q % 2 = 1 then invSaw q (32*a) else if 32 ∣ q then -invSaw q a else 0 := by
  obtain ⟨ha,hb⟩ := fr_num_den hq h
  unfold correction
  rw [ha,hb]

lemma rat_reduced (x : ℚ) : IsCoprime x.num (x.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using x.reduced

lemma correction_neg (x : ℚ) : correction (-x) = -correction x := by
  have hp : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  have h := rat_reduced x
  rw [← fr_self x,← fr_neg,correction_fr hp h.neg_left,correction_fr hp h,mul_neg]
  by_cases ho : (x.den : ℤ) % 2 = 1
  · rw [ite_eq_left ho,ite_eq_left ho,invSaw_neg hp ((odd32_coprime ho).symm.mul_left h)]
  simp only [ite_eq_right ho,invSaw_neg hp h]
  split <;> ring

lemma correction_periodic (x : ℚ) (z : ℤ) : correction (x+z) = correction x := by
  have hp : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  have h := rat_reduced x
  rw [← fr_self x,← fr_add hp.ne',correction_fr hp (h.add_mul_right_left z),
    correction_fr hp h,mul_add,← mul_assoc,invSaw_add h]
  by_cases ho : (x.den : ℤ) % 2 = 1
  · rw [ite_eq_left ho,ite_eq_left ho,invSaw_add ((odd32_coprime ho).symm.mul_left h)]
  rw [ite_eq_right ho,ite_eq_right ho]

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
