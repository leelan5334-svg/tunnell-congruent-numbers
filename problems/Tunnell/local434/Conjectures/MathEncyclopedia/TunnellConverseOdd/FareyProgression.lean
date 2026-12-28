import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyCount
import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyKernel

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Count positive solutions of j*b < c subject to a residue class modulo 32.
We use the least strictly positive representative, including 32 itself.
-/

namespace Farey

lemma ico_card {u v : ℤ} (h : u ≤ v) :
    ((Set.Ico u v).ncard : ℚ) = (v : ℚ) - u := by
  rw [← Finset.coe_Ico,Set.ncard_coe_finset,Int.card_Ico]
  have H : ((v-u).toNat : ℤ) = v-u := Int.toNat_of_nonneg (by omega)
  exact_mod_cast H

lemma progN_count {c b t k : ℤ} (hc : 0 < c) (hb : 0 < b) (ho : b % 2 = 1)
    (ht : 0 < t) (ht' : t ≤ 32) (he : c = t*b+32*k) :
    progN c b = (upper b k : ℚ) := by
  have hpos : 0 ≤ upper b k := by
    have hlo : -1 < upper b k := by rw [lt_upper hb]; nlinarith
    omega
  have H : {j : ℤ | 0 < j ∧ j*b < c ∧ 32 ∣ c-j*b} =
      (fun z => t + 32*z) '' Set.Ico (0:ℤ) (upper b k) := by
    ext j
    constructor
    · rintro ⟨hj,hj',h32⟩
      have hd : 32 ∣ (j-t)*b := by rw [sub_mul]; omega
      obtain ⟨z,hz⟩ := (odd32_coprime ho).symm.dvd_of_dvd_mul_right hd
      have hjz : j = t+32*z := by omega
      refine ⟨z,⟨by omega,?_⟩,hjz.symm⟩
      rw [lt_upper hb]
      rw [hjz,add_mul,mul_assoc] at hj'
      omega
    · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      rw [lt_upper hb] at hz'
      change 0 < t+32*z ∧ (t+32*z)*b < c ∧ 32 ∣ c-(t+32*z)*b
      rw [add_mul,mul_assoc]
      omega
  rw [progN,H,Set.ncard_image_of_injective _ (by intro x y heq; change t+32*x = t+32*y at heq; omega),ico_card hpos]
  norm_num

lemma progA_count {c b : ℤ} (hc : 0 < c) (hb : 0 < b) (hd : 32 ∣ b) :
    progA c b = (upper b c : ℚ) - 1 := by
  have h₀ : 0 < upper b c := by rw [lt_upper hb,zero_mul]; exact hc
  have H : {j : ℤ | 0 < j ∧ j*b < c ∧ 32 ∣ b} = Set.Ico 1 (upper b c) := by
    ext j
    rw [Set.mem_ofPred_eq,Set.mem_Ico,lt_upper hb]
    omega
  rw [progA,H,ico_card (by omega)]
  norm_num

lemma progA_zero {c b : ℤ} (hd : ¬ 32 ∣ b) : progA c b = 0 := by
  simp [progA,hd]

lemma progN_zero {c b : ℤ} (hb : b % 2 ≠ 1) (hc : c % 2 = 1) : progN c b = 0 := by
  have H : {j : ℤ | 0 < j ∧ j*b < c ∧ 32 ∣ c-j*b} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro j ⟨_,_,hj⟩
    have he : j*b % 2 = 0 := by
      rw [Int.mul_emod,show b % 2 = 0 by omega,mul_zero]
      decide
    omega
  rw [progN,H,Set.ncard_empty,Nat.cast_zero]

lemma positive_rep {b : ℤ} (c : ℤ) (hb : b % 2 = 1) :
    ∃ t k : ℤ, 0 < t ∧ t ≤ 32 ∧ c = t*b+32*k := by
  obtain ⟨s,hs⟩ := odd32_ratio c hb
  let t := (s-1) % 32+1
  have ht : 32 ∣ s-t := by unfold t; omega
  have he : 32 ∣ (s-t)*b := dvd_mul_of_dvd_left ht _
  rw [sub_mul] at he
  obtain ⟨k,hk⟩ := (show 32 ∣ c-t*b by omega)
  exact ⟨t,k,by unfold t; omega,by unfold t; omega,by omega⟩

lemma saw_posrep {t : ℤ} (ht : 0 < t) (ht' : t ≤ 32) :
    fr t 32 = saw 32 t + 1/2 + mark 32 t / 2 := by
  by_cases h : t = 32
  · subst t
    norm_num [fr,saw,mark]
  rw [saw,Int.emod_eq_of_lt ht.le (by omega),mark,ite_eq_right (by omega)]
  ring

namespace Edge
variable {a c r b : ℤ} (he : Edge a c r b)
include he

lemma dvd_one_of_dvd {u : ℤ} (hb : u ∣ b) (hc : u ∣ c) : u ∣ 1 := by
  rw [← he.det]
  exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hc _)

lemma correction_odd {t k : ℤ} (ho : b % 2 = 1) (hk : c = t*b + 32*k) :
    correction (fr r b) = -saw b k := by
  have H : b ∣ 32*r*(-k)-1 := by
    refine ⟨-a+r*t,?_⟩
    linear_combination he.det + r*hk
  rw [correction_fr he.pos' he.right,ite_eq_left ho,invSaw_eq H,saw_neg he.pos']

lemma correction_full (hd : 32 ∣ b) :
    correction (fr r b) = saw b c := by
  have H : b ∣ r*(-c)-1 := ⟨-a,by linear_combination he.det⟩
  rw [correction_fr he.pos' he.right,ite_eq_right (by omega),ite_eq_left hd,
    invSaw_eq H,saw_neg he.pos',neg_neg]

lemma mark_k {t k : ℤ} (hk : c = t*b + 32*k) : mark b k = mark b 1 := by
  have hi : b ∣ k ↔ b ∣ 1 := by
    refine ⟨fun h => he.dvd_one_of_dvd (dvd_refl _) ?_,fun h => dvd_trans h (one_dvd _)⟩
    rw [hk]
    exact dvd_add (dvd_mul_left b t) (dvd_mul_of_dvd_right h 32)
  simp only [mark,hi]

lemma progH_odd (ho : b % 2 = 1) :
    progH c b = side32 c b + correction (fr r b) - (mark 32 c + mark b 1)/2 := by
  obtain ⟨t,k,ht,ht',hk⟩ := positive_rep c ho
  have htc : 32 ∣ c-t*b := by omega
  have hm : mark 32 c = mark 32 t := by
    have hi : 32 ∣ c ↔ 32 ∣ t := by
      have H := (Int.modEq_iff_dvd.mpr htc).symm.dvd_iff
      exact H.trans ⟨(odd32_coprime ho).symm.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
    simp only [mark,hi]
  have hf : fr c b / 32 = fr t 32 + fr k b := by
    have hb : (b:ℚ) ≠ 0 := by exact_mod_cast he.pos'.ne'
    rw [hk]
    unfold fr
    push_cast
    field_simp
  rw [progH,progN_count he.pos he.pos' ho ht ht' hk,progA_zero (by omega),
    upper_eq he.pos',he.correction_odd ho hk,side32,alpha32,ite_eq_left ho,Int.cast_one,
    one_mul,sub_div (fr c b),beta32_saw ho htc,hf,saw_posrep ht ht',he.mark_k hk,hm]
  ring

end Edge
end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
