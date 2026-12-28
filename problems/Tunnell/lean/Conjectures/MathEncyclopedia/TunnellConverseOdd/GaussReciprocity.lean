import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussThetaLimit

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Compare the theta series at 2/m and −m/2 using inversion. This
determines the sign of the imaginary quadratic Gauss sum. The range
conditions on the arguments prevent a square-root sign ambiguity.
-/

open Complex Real Filter Topology
namespace Phase

noncomputable def shifted (m : ℕ) (t : ℝ) : ℂ := I*t - ((1/(2*m):ℝ):ℂ)

lemma shifted_im (m : ℕ) (t : ℝ) : (shifted m t).im = t := by simp [shifted]

private lemma nz {x : ℂ} (hx : 0 < x.im) : x ≠ 0 := by rintro rfl; simp at hx

variable (m : ℕ) [NeZero m] {t : ℝ}

lemma invert_pole (ht : 0 < t) :
    -1 / pole 2 m (I*t) = pole (-(m:ℤ)) 2 (shifted m t) := by
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have htc : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hv : (I*(t:ℂ)) ≠ 0 := nz (by simpa using ht)
  have hw : shifted m t ≠ 0 := nz (by rwa [shifted_im])
  have hp := nz (pole_im 2 m (show 0 < (I*(t:ℂ)).im by simpa using ht))
  rw [div_eq_iff hp]
  rw [pole,pole]
  push_cast
  field_simp
  simp only [shifted]
  push_cast
  field_simp
  ring

lemma multiplier (ht : 0 < t) :
    (-I * pole 2 m (I*t)) ^ (1/2:ℂ) * (-I * (I*t)) ^ (1/2:ℂ) =
      (-I * (2/(m:ℂ))) ^ (1/2:ℂ) * (-I * shifted m t) ^ (1/2:ℂ) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have ha (z : ℂ) : z.arg + (-I * (I*t)).arg ∈ Set.Ioc (-π) π := by
    rw [show -I * (I*(t:ℂ)) = t by rw [← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul],
      arg_ofReal_of_nonneg ht.le,add_zero]
    exact ⟨neg_pi_lt_arg _,arg_le_pi _⟩
  have hi : (-I * (2/(m:ℂ))).im < 0 := by
    rw [← ofReal_natCast,← ofReal_ofNat,← ofReal_div,im_mul_ofReal]
    simp only [neg_im,I_im,neg_mul,one_mul,neg_lt_zero]
    exact div_pos (by norm_num) hm
  have hj : 0 ≤ (-I * shifted m t).im := by
    simp [shifted]
  have hb : (-I * (2/(m:ℂ))).arg + (-I * shifted m t).arg ∈ Set.Ioc (-π) π :=
    ⟨lt_add_of_lt_of_nonneg (neg_pi_lt_arg _) (arg_nonneg_iff.mpr hj),
      by linarith [arg_neg_iff.mpr hi,arg_le_pi (-I * shifted m t)]⟩
  rw [← Complex.mul_cpow (ha _),← Complex.mul_cpow hb]
  congr 1
  rw [pole,shifted]
  push_cast
  have hc : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hd : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  field_simp [I_ne_zero]
  ring

lemma packet_inversion (ht : 0 < t) :
    (-I * (2/(m:ℂ))) ^ (1/2:ℂ) * packet 2 m (I*t) =
      packet (-(m:ℤ)) 2 (shifted m t) := by
  have hv : 0 < (I*(t:ℂ)).im := by simpa using ht
  have hw : 0 < (shifted m t).im := by rwa [shifted_im]
  have H := shTheta_S 0 0 (pole_im 2 m hv)
  rw [invert_pole m ht,ofReal_zero,mul_zero,Complex.exp_zero,mul_one,neg_zero,
    split (a := -(m:ℤ)) (m := 2) ⟨-(m:ℤ),by push_cast; ring⟩ hw,
    split (a := 2) (m := m) ⟨(m:ℤ),by ring⟩ hv,← mul_assoc,multiplier m ht] at H
  have hn : (-I * shifted m t) ^ (1/2:ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (nz hw)))
  apply mul_left_cancel₀ hn
  rw [← mul_assoc,mul_comm _ ((-I * (2/(m:ℂ))) ^ (1/2:ℂ))]
  exact H.symm

theorem finite_reciprocity :
    (-I * (2/(m:ℂ))) ^ (1/2:ℂ) * finitePhase 2 m = finitePhase (-(m:ℤ)) 2 := by
  have hv : Tendsto (fun t : ℝ => (I*(t:ℂ)).im) atTop atTop := by
    simp only [I_mul_im,ofReal_re]
    exact tendsto_id
  have hw : Tendsto (fun t : ℝ => (shifted m t).im) atTop atTop := by
    simp only [shifted_im]
    exact tendsto_id
  have h := (packet_limit (w := fun t => I*t) hv 2 m).const_mul ((-I * (2/(m:ℂ))) ^ (1/2:ℂ))
  apply tendsto_nhds_unique h
  apply (packet_limit (w := shifted m) hw (-(m:ℤ)) 2).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (packet_inversion m ht).symm

end Phase

end Conjectures.MathEncyclopedia.TunnellConverseOdd
