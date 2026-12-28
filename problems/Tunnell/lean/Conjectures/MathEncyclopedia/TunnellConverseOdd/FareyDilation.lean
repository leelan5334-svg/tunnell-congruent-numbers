import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyAverage

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The two parts of a Hecke correspondence under a primitive character.
If the prime divides the conductor, the multiplication term vanishes
by a nonsquare multiplier. The translation term uses the larger grid.
-/

namespace Farey

lemma sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p N : ℕ) :
    (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range N, f (i*N+j)) =
      ∑ k ∈ Finset.range (p*N), f k := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]

lemma average_translates {n : ℕ} [hn : Fact (IsTunnellN n)] (p : ℕ) (F : ℚ → ℚ) :
    average n (quadDisc n) (translates p F) = average n (p*quadDisc n) F := by
  have hD := quadDisc_pos hn.out
  have hD' : (quadDisc n:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [average,translates,Finset.mul_sum]
  rw [Finset.sum_comm,← sum_blocks]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have H : ((i*quadDisc n+j:ℕ):ℤ) ≡ j [ZMOD (quadDisc n:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(i:ℤ),by push_cast; ring⟩
  rw [discChar_congr H]
  congr 2
  unfold fr
  push_cast
  rw [mul_comm (p:ℚ),← div_div]
  congr 1
  field_simp
  ring

lemma W_period_one : Function.Periodic W 1 := by
  intro x
  simpa using W_periodic x 1

lemma average_Wminus {n N : ℕ} [Fact (IsTunnellN n)] (hd : quadDisc n ∣ N) (hN : 0 < N) :
    average n N Wminus = 2 * average n N W := by
  have hunit : IsCoprime (-1:ℤ) (N:ℤ) := ⟨-1,0,by ring⟩
  have h := average_mul hd hN hunit W_period_one
  simp only [discChar_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul] at h
  rw [show Wminus = fun x => W x - W (-x) from rfl,average_sub]
  linear_combination -h

lemma discChar_prime_zero {n p : ℕ} [Fact (IsTunnellN n)] (hp : p.Prime)
    (h : p ∣ quadDisc n) : discChar n p = 0 := by
  by_contra hn
  have hc := coprime_cast.mp (discChar_coprime hn)
  exact (hp.coprime_iff_not_dvd.mp hc) h

lemma average_dilate {n p : ℕ} [hn : Fact (IsTunnellN n)] (hp : p.Prime) (ho : Odd p)
    {F : ℚ → ℚ} (hf : Function.Periodic F 1) :
    average n (quadDisc n) (fun x => F (p*x)) = (discChar n p : ℚ) * average n (quadDisc n) F := by
  have hN := quadDisc_pos hn.out
  by_cases h : p ∣ quadDisc n
  · obtain ⟨u,hu,hd⟩ := discChar_ramified hp ho h
    have hcop := discChar_coprime (n := n) (a := u) (by rw [hu]; decide)
    have hf' : Function.Periodic (fun x : ℚ => F (p*x)) 1 := by
      intro x
      have H := hf.int_mul p (p*x)
      rw [Int.cast_natCast,mul_one] at H
      simpa only [mul_add,mul_one] using H
    have ht := average_mul (dvd_refl (quadDisc n)) hN hcop hf'
    have hi : average n (quadDisc n) (fun x => F (p*((u:ℚ)*x))) =
        average n (quadDisc n) (fun x => F (p*x)) := by
      unfold average
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : (p:ℤ)*i ≡ (p:ℤ)*(u*i) [ZMOD (quadDisc n:ℤ)] := by
        rw [Int.modEq_iff_dvd,show (p:ℤ)*(u*i)-p*i = (p:ℤ)*(u-1)*i by ring]
        exact dvd_mul_of_dvd_left hd _
      have H := fr_congr hf hN he
      simp only [fr,Int.cast_mul,Int.cast_natCast,mul_div_assoc] at H
      simp only [fr,Int.cast_natCast,H]
    rw [hu,Int.cast_neg,Int.cast_one,neg_one_mul,hi] at ht
    rw [discChar_prime_zero hp h,Int.cast_zero,zero_mul]
    linarith
  have hcop := coprime_cast.mpr (hp.coprime_iff_not_dvd.mpr h)
  have ht := average_mul (dvd_refl (quadDisc n)) hN hcop hf
  rw [Int.cast_natCast] at ht
  rcases discChar_values n p with h₀|h₁|h₂
  · exact False.elim (discChar_ne_zero hcop h₀)
  · rw [h₁,Int.cast_one,one_mul] at ht ⊢
    exact ht.symm
  · rw [h₂,Int.cast_neg,Int.cast_one,neg_one_mul] at ht ⊢
    rw [ht,neg_neg]

theorem average_project {n p : ℕ} [Fact (IsTunnellN n)] (hp : p.Prime) (ho : Odd p)
    {F : ℚ → ℚ} (hf : Function.Periodic F 1) :
    average n (quadDisc n) (project p F) =
      ((p:ℚ)+1 - discChar n p)*average n (quadDisc n) F - average n (p*quadDisc n) F := by
  rw [show project p F = fun x => (p+1:ℚ)*F x - (F (p*x) + translates p F x)
    from funext (project_apply p F),average_sub,average_scale,average_add,
    average_translates,average_dilate hp ho hf]
  ring

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
