import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscPrimitive
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMTwist

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The discriminant character as a primitive Dirichlet character. The witness
at 2 is 1 + D/2, which is trivial on the odd part. At every odd divisor
the corresponding witness was constructed by a nonsquare and CRT.
-/

instance quadDiscNeZero {n : ℕ} [hn : Fact (IsTunnellN n)] : NeZero (quadDisc n) :=
  ⟨(quadDisc_pos hn.out).ne'⟩

noncomputable def discDirichlet (n : ℕ) [hn : Fact (IsTunnellN n)] :
    DirichletCharacter ℂ (quadDisc n) where
  toFun x := (discChar n x.val : ℂ)
  map_one' := by
    have : Fact (1 < quadDisc n) := ⟨by have := quadDisc_ge_three hn.out; omega⟩
    rw [ZMod.val_one,Nat.cast_one,discChar_one,Int.cast_one]
  map_mul' x y := by
    have h : ((x*y).val:ℤ) ≡ (x.val:ℤ)*y.val [ZMOD (quadDisc n:ℤ)] := by
      rw [ZMod.val_mul]
      exact_mod_cast Nat.mod_modEq (x.val*y.val) (quadDisc n)
    rw [discChar_congr h,discChar_mul,Int.cast_mul]
  map_nonunit' x hx := by
    have h : discChar n x.val = 0 := by
      by_contra he
      have hc : Nat.Coprime x.val (quadDisc n) := by
        simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using discChar_coprime he
      exact hx (by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    rw [h,Int.cast_zero]

lemma discDirichlet_int (n : ℕ) [Fact (IsTunnellN n)] (a : ℤ) :
    discDirichlet n a = (discChar n a : ℂ) := by
  change (discChar n ((a:ZMod (quadDisc n)).val : ℤ) : ℂ) = _
  have h : (((a:ZMod (quadDisc n)).val):ℤ) ≡ a [ZMOD (quadDisc n:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [discChar_congr h]

lemma discDirichlet_nat (n : ℕ) [Fact (IsTunnellN n)] (a : ℕ) :
    discDirichlet n a = (discChar n a : ℂ) := by
  simpa only [Int.cast_natCast] using discDirichlet_int n a

lemma discDirichlet_inv (n : ℕ) [Fact (IsTunnellN n)] :
    (discDirichlet n)⁻¹ = discDirichlet n := by
  ext u
  have h := MulChar.mul_apply (discDirichlet n)⁻¹ (discDirichlet n) (u : ZMod (quadDisc n))
  rw [inv_mul_cancel,MulChar.one_apply u.isUnit] at h
  have hn : discDirichlet n u ≠ 0 := right_ne_zero_of_mul (by rw [← h]; exact one_ne_zero)
  have H : discDirichlet n u * discDirichlet n u = 1 := by
    let a := ((u:ZMod (quadDisc n)).val:ℤ)
    change (discChar n a : ℂ) * (discChar n a : ℂ) = 1
    change (discChar n a : ℂ) ≠ 0 at hn
    rcases discChar_values n a with e|e|e
    · rw [e,Int.cast_zero] at hn
      contradiction
    · rw [e]; norm_num
    · rw [e]; norm_num
  exact mul_right_cancel₀ hn (h.symm.trans H.symm)

lemma discChar_at_two {n : ℕ} [hn : Fact (IsTunnellN n)] (h : 2 ∣ quadDisc n) :
    ∃ u : ℤ, discChar n u = -1 ∧ (quadDisc n:ℤ) ∣ 2*(u-1) := by
  let u : ℤ := 1 + ((quadDisc n:ℤ)/2)
  have hcases := hn.out.2
  have hne : n % 8 ≠ 3 := by unfold quadDisc at h; split_ifs at h <;> omega
  have hD : quadDisc n = 4*n := by rw [quadDisc,ite_eq_right hne]
  have hu : u = 1 + 2*(n:ℤ) := by unfold u; omega
  have hd : (oddPart n:ℤ) ∣ (n:ℤ) := by exact_mod_cast oddPart_dvd_n hn.out
  have hc : u ≡ 1 [ZMOD (oddPart n:ℤ)] := by
    rw [Int.modEq_iff_dvd,hu,show (1:ℤ)-(1+2*n) = (-2)*(n:ℤ) by ring]
    exact dvd_mul_of_dvd_right hd _
  refine ⟨u,?_,⟨1,by omega⟩⟩
  rw [discChar,jacobiSym.mod_left' hc,jacobiSym.one_left,mul_one,twoChar,
    ite_eq_right hne,ZMod.χ₄_int_eq_if_mod_four,ZMod.χ₈'_int_eq_if_mod_eight]
  split_ifs <;> omega

theorem discChar_at_prime {n p : ℕ} [Fact (IsTunnellN n)] (hp : p.Prime)
    (hd : p ∣ quadDisc n) :
    ∃ u : ℤ, discChar n u = -1 ∧ (quadDisc n:ℤ) ∣ (p:ℤ)*(u-1) := by
  rcases hp.eq_two_or_odd with h|ho
  · subst p
    simpa only [Nat.cast_ofNat] using discChar_at_two hd
  exact discChar_ramified hp (Nat.odd_iff.mpr ho) hd

theorem discDirichlet_primitive (n : ℕ) [hn : Fact (IsTunnellN n)] :
    (discDirichlet n).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  let d := (discDirichlet n).conductor
  have hd : d ∣ quadDisc n := DirichletCharacter.conductor_dvd_level _
  have hfac : (discDirichlet n).FactorsThrough d := DirichletCharacter.factorsThrough_conductor _
  by_contra hne
  have hh : quadDisc n / d ≠ 1 := by
    intro H
    have he := Nat.mul_div_cancel' hd
    rw [H,mul_one] at he
    exact hne he
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hh
  have hpm := hpd.trans (Nat.div_dvd_of_dvd hd)
  have hdp : p*d ∣ quadDisc n := by
    rw [mul_comm]
    calc
      d*p ∣ d*(quadDisc n / d) := mul_dvd_mul_left d hpd
      _ = _ := Nat.mul_div_cancel' hd
  obtain ⟨u,hu,hv⟩ := discChar_at_prime hp hpm
  have hu' : discDirichlet n u = -1 := by rw [discDirichlet_int,hu]; norm_num
  have hmod : (d:ℤ) ∣ u-1 := by
    apply Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
    exact dvd_trans (by exact_mod_cast hdp) hv
  have hunit : IsUnit (u:ZMod (quadDisc n)) := by
    by_contra hu0
    rw [MulChar.map_nonunit _ hu0] at hu'
    norm_num at hu'
  have hk : hunit.unit ∈ (ZMod.unitsMap hd).ker := by
    rw [MonoidHom.mem_ker,Units.ext_iff,Units.val_one,ZMod.unitsMap_def,Units.coe_map,
      MonoidHom.coe_ofClass,IsUnit.unit_spec,map_intCast,← Int.cast_one,
      ZMod.intCast_eq_intCast_iff]
    exact (Int.modEq_iff_dvd.mpr hmod).symm
  have he := ((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hfac) hk
  rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one,IsUnit.unit_spec,
    hu'] at he
  norm_num at he

noncomputable def discGauss (n : ℕ) [Fact (IsTunnellN n)] : ℂ :=
  gaussSum (discDirichlet n) ZMod.stdAddChar

theorem discGauss_ne_zero (n : ℕ) [hn : Fact (IsTunnellN n)] : discGauss n ≠ 0 := by
  have H : ‖discGauss n‖ = Real.sqrt (quadDisc n) :=
    DirichletCharacter.norm_gaussSum_stdAddChar (discDirichlet_primitive n)
  intro hz
  rw [hz,norm_zero] at H
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (quadDisc_pos hn.out))).ne H

end Conjectures.MathEncyclopedia.TunnellConverseOdd
