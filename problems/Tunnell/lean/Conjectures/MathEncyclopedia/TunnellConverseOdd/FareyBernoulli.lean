import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyDilation

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Distribution of the first Bernoulli function, including its midpoint
convention at integers. A lift of the grid does not change its average.
-/

namespace Farey

lemma bern_unit_interval {x : ℚ} (hx : 0 ≤ x) (hx' : x < 1) :
    bern x = x - 1/2 + if x = 0 then 1/2 else 0 := by
  rw [bern,Int.fract_eq_self.mpr ⟨hx,hx'⟩]
  split_ifs with h <;> simp_all

lemma translates_linear {p : ℕ} (hp : 0 < p) (x : ℚ) :
    (∑ i ∈ Finset.range p, ((x+i)/p - 1/2)) = x-1/2 := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hi : (∑ i ∈ Finset.range p, (i:ℚ)) * 2 = (p:ℚ)*(p-1) := by
    have H := congrArg (fun a : ℕ => (a:ℚ)) (Finset.sum_range_id_mul_two p)
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one,Nat.cast_ofNat] using H
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul]
  field_simp
  linear_combination hi

lemma translates_bern {p : ℕ} (hp : 0 < p) {x : ℚ} (hx : 0 ≤ x) (hx' : x < 1) :
    translates p bern x = bern x := by
  have h : (0:ℚ) < p := by exact_mod_cast hp
  have hterm (i : ℕ) (hi : i ∈ Finset.range p) :
      bern ((x+i)/p) = (x+i)/p - 1/2 + if i = 0 then (if x = 0 then 1/2 else 0) else 0 := by
    have h₁ : (0:ℚ) ≤ (x+i)/p := by positivity
    have h₂ : (x+i)/p < 1 := by
      rw [div_lt_iff₀ h,one_mul]
      have H : (i:ℚ)+1 ≤ p := by exact_mod_cast Finset.mem_range.mp hi
      linarith
    rw [bern_unit_interval h₁ h₂]
    by_cases hi' : i = 0
    · subst i
      simp [h.ne']
    have hh : 0 < (x+i)/p := by positivity
    rw [ite_eq_right hh.ne',ite_eq_right hi']
  rw [translates,Finset.sum_congr rfl hterm,Finset.sum_add_distrib,translates_linear hp,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr hp),bern_unit_interval hx hx']

theorem average_bern_lift {p n : ℕ} [hn : Fact (IsTunnellN n)] (hp : 0 < p) :
    average n (p*quadDisc n) bern = average n (quadDisc n) bern := by
  rw [← average_translates]
  unfold average
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd := quadDisc_pos hn.out
  have h₁ : 0 ≤ fr i (quadDisc n) := by unfold fr; positivity
  have h₂ : fr i (quadDisc n) < 1 := by
    rw [fr,div_lt_iff₀ (by positivity : (0:ℚ) < ((quadDisc n:ℤ):ℚ)),one_mul]
    exact_mod_cast Finset.mem_range.mp hi
  rw [translates_bern hp h₁ h₂]

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
