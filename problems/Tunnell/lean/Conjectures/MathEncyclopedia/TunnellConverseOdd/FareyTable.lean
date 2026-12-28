import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyFan

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Reduction to the 32 representatives with odd second coordinate.
Reflection in the real axis, already part of the symbol comparison,
takes care of the remaining projective classes.
-/

namespace Farey

lemma wt_ratio {c b t : ℤ} (ht : 32 ∣ c-t*b) (u : Ray) :
    wt c b u ≡ b*wt t 1 u [ZMOD 32] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  obtain ⟨s,hs⟩ := ht
  refine ⟨u.1*s,?_⟩
  unfold wt
  linear_combination u.1*hs

lemma pair_ratio {x y r s b : ℤ} (hb : b % 2 = 1)
    (hx : x ≡ b*r [ZMOD 32]) (hy : y ≡ b*s [ZMOD 32]) :
    pair32 x y = pair32 r s := by
  rw [pair32,pair32,beta32_congr hx hy,beta32_congr hy hx,beta32_scale hb,beta32_scale hb]

lemma fee_ratio {c b t : ℤ} (hb : b % 2 = 1) (ht : 32 ∣ c-t*b)
    (u v : Ray) (l : Interiors) : pathFee c b u v l = pathFee t 1 u v l := by
  induction l generalizing u with
  | nil => rw [pathFee,pathFee,pair_ratio hb (wt_ratio ht u) (wt_ratio ht v)]
  | cons x l ih =>
    obtain ⟨k,w⟩ := x
    rw [pathFee,pathFee,ih,pair_ratio hb (wt_ratio ht u) (wt_ratio ht w),
      alpha32_congr (wt_ratio ht w),alpha32_scale hb]

lemma row_ratio {p : ℕ} (f : Fan p) (z : ℤ) {c b t : ℤ} (hb : b % 2 = 1)
    (ht : 32 ∣ c-t*b) : rowValue f z c b = rowValue f z t 1 := by
  have hc : c ≡ b*t [ZMOD 32] := by
    apply Int.ModEq.symm
    rwa [Int.modEq_iff_dvd,mul_comm b t]
  have hb' : b ≡ b*1 [ZMOD 32] := by rw [mul_one]
  rw [rowValue,rowValue,pair_ratio hb hc hb',alpha32_congr hc,alpha32_scale hb,
    alpha32_congr hb',alpha32_scale hb]
  congr 1
  exact Finset.sum_congr rfl fun i _ => fee_ratio hb ht _ _ _

lemma period32_mod (t : ℤ) : period32 (t % 32) = period32 t := by
  unfold period32 core32 cusp4 cusp8
  rw [Int.emod_emod,show t % 32 % 16 = t % 16 by omega]

theorem candidate_of_table {p : ℕ} (hp : p.Prime) (ho : (p:ℤ) % 2 = 1)
    {f : Fan p} {z : ℤ} (hv : ∀ j, Route.valid j (f j) = true) (hbal : Balanced f z)
    (htable : ∀ i : Fin 32, rowValue f z i.val 1 = 32 * period32 i.val) :
    Models32 (periodCandidate p) := by
  refine ⟨periodCandidate_odd hp.pos,periodCandidate_integer hp.pos,?_⟩
  intro a c r b t he hb ht
  have H := fan_jump hp ho hv hbal he
  have h₀ : 32 ∣ c - t % 32 * b := by
    have hd : 32 ∣ (t-t % 32)*b := dvd_mul_of_dvd_left (by omega : (32:ℤ) ∣ t-t % 32) b
    rw [sub_mul] at hd
    omega
  let i : Fin 32 := ⟨(t % 32).toNat,by omega⟩
  have hi : (i.val:ℤ) = t % 32 := Int.toNat_of_nonneg (by omega)
  have hrow := htable i
  rw [hi,period32_mod] at hrow
  rw [row_ratio f z hb h₀,hrow,Int.cast_mul,Int.cast_ofNat] at H
  exact mul_left_cancel₀ (by norm_num : (32:ℚ) ≠ 0) H

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
