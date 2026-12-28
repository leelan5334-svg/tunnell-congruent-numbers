import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

namespace TunnellFamily

set_option maxRecDepth 2048 in
private theorem odd_pow_mod {D : ℕ} (h : Odd D) : D^32 % 128 = 1 := by
  have table : ∀ i : Fin 128, i.val % 2 = 1 → i.val^32 % 128 = 1 := by decide +kernel
  rw [Nat.pow_mod]
  exact table ⟨D % 128,Nat.mod_lt D (by decide)⟩
    ((Nat.mod_mod_of_dvd D (by decide : 2 ∣ 128)).trans (Nat.odd_iff.mp h))

/-- A squarefree factor coprime to the cofactor survives removal of every square. -/
private theorem survives {D r s m : ℕ} (hD : Squarefree D) (hc : D.Coprime r)
    (he : s*s*m = D*r) : D ∣ m := by
  have hs : s ∣ r := hD.dvd_of_squarefree_of_mul_dvd_mul_right ⟨m,he.symm⟩
  have hDs : D.Coprime s := hc.coprime_dvd_right hs
  exact (hDs.mul_right hDs).dvd_of_dvd_mul_left ⟨r,he⟩

/-- Prescribe a residue class of the triangle parameter and a squarefree divisor
    of every resulting area after square removal. A new prime forces growth. -/
theorem forced_parameter (c B d : ℕ) (ho : Odd d) (hd : Squarefree d) :
    ∃ v : ℕ, 1 < v ∧ v % 128 = c % 128 ∧
      ∀ s m : ℕ, s * s * m = v * (v^2 - 1) → d ∣ m ∧ B < m := by
  obtain ⟨p,hlarge,hp⟩ := Nat.exists_infinite_primes (B+d+3)
  have hdp : d.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (show d < p by omega).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) h))).symm
  let D := d*p
  have hD : Squarefree D := Nat.squarefree_mul_iff.mpr ⟨hdp,hd,hp.squarefree⟩
  have hodd : Odd D := ho.mul (hp.odd_of_ne_two (by omega))
  let q := c * D^30 * D + 128
  let v := D*q
  have hv : 1 < v := (show 1 < q by unfold q; omega).trans_le
    (Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hD.ne_zero))
  have hv₂ : 1 < v^2 := by
    rw [pow_two]
    exact hv.trans_le (Nat.le_mul_of_pos_right v (by omega))
  have hq : D.Coprime q := (Nat.coprime_mul_right_add_right D 128 (c * D^30)).mpr
    ((Nat.coprime_two_right.mpr hodd).pow_right 7)
  have hvd : D ∣ v^2 := by
    rw [pow_two]
    exact (Nat.dvd_mul_right D q).trans (Nat.dvd_mul_right v v)
  have hpred : D.Coprime (v^2 - 1) :=
    ((Nat.coprime_self_sub_right hv₂.le).mpr (Nat.coprime_one_right _)).coprime_dvd_left hvd
  refine ⟨v,hv,?_,?_⟩
  · have hvform : v = c * D^32 + D * 128 := by unfold v q; ring
    rw [hvform,Nat.add_mul_mod_self_right,Nat.mul_mod,odd_pow_mod hodd,Nat.mul_one,Nat.mod_mod]
  · intro s m he
    have hDm : D ∣ m := survives hD (hq.mul_right hpred) (he.trans (Nat.mul_assoc ..))
    have hpos : 0 < s*s*m := by
      rw [he]
      exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hv₂)
    have hpm : p ∣ m := (Nat.dvd_mul_left p d).trans hDm
    exact ⟨(Nat.dvd_mul_right d p).trans hDm,
      (show B < p by omega).trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hpos) hpm)⟩

end TunnellFamily

#print axioms TunnellFamily.forced_parameter
