import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscDirichlet
import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyAverage

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The full discriminant character already incorporates the 2-part of the
quadratic twist of the level-32 form. Thus a single finite Fourier
transform handles the two odd classes and both even classes.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

theorem discChar_cmCoeff (n : ℕ) [hn : Fact (IsTunnellN n)] (k : ℕ) :
    discChar n k * cmCoeff k = congruentCoeff n k := by
  rw [congruentCoeff,discChar,cmCoeff2_eq_jacobi_two_mul_cmCoeff]
  by_cases hk : k % 4 = 1
  · have hk' : Odd k := Nat.odd_iff.mpr (by omega)
    have h4 : ZMod.χ₄ (k:ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hk
    have h8 : ZMod.χ₈' (k:ZMod 8) = jacobiSym 2 k := by
      rw [jacobiSym.at_two hk']
      have H := ZMod.χ₈'_int_eq_χ₄_mul_χ₈ (k:ℤ)
      rw [Int.cast_natCast,Int.cast_natCast,h4,one_mul] at H
      exact H
    have H := hn.out.2
    by_cases he : Even n
    · have he' := Nat.even_iff.mp he
      have h1 : n % 8 ≠ 1 := by omega
      have h3 : n % 8 ≠ 3 := by omega
      rw [twoChar,ite_eq_right h3,ite_eq_right h1,Int.cast_natCast,h8,
        oddPart,ite_eq_left he',ite_eq_left he]
      ring
    have hodd := Nat.not_even_iff_odd.mp he
    have h₂ := Nat.odd_iff.mp hodd
    rw [oddPart,ite_eq_right (by omega),ite_eq_right he,twoChar,Int.cast_natCast,h4]
    split_ifs <;> first | omega | simp
  rw [cmCoeff_eq_zero_of_mod_four_ne_one hk]
  split <;> ring

theorem discGauss_shift (n : ℕ) [Fact (IsTunnellN n)] (k : ℕ) :
    ∑ u : ZMod (quadDisc n), discDirichlet n u *
        cexp (2 * π * I * (k:ℂ) * (u.val:ℂ) / quadDisc n) =
      (discChar n k : ℂ) * discGauss n := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
    (discDirichlet_primitive n) (k : ZMod (quadDisc n))
  rw [discDirichlet_inv,discDirichlet_nat] at h
  rw [discGauss,← h]
  unfold gaussSum
  refine Finset.sum_congr rfl fun u _ => ?_
  apply congrArg (discDirichlet n u * ·)
  change cexp (2 * π * I * (k:ℂ) * (u.val:ℂ) / quadDisc n) =
    ZMod.stdAddChar ((k:ZMod (quadDisc n))*u)
  rw [show (k:ZMod (quadDisc n))*u = (((k*u.val:ℕ):ℤ):ZMod (quadDisc n)) by
    push_cast; simp,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

namespace Farey

lemma average_eq_zmod (n : ℕ) [Fact (IsTunnellN n)] (F : ℚ → ℂ) :
    average n (quadDisc n) F = ∑ u : ZMod (quadDisc n),
      discDirichlet n u * F (fr u.val (quadDisc n)) := by
  symm
  refine Finset.sum_nbij' ZMod.val (fun i => (i:ZMod (quadDisc n))) ?_
    (fun _ _ => Finset.mem_univ _) (fun _ _ => ZMod.natCast_zmod_val _)
    (fun _ h => ZMod.val_natCast_of_lt (Finset.mem_range.mp h)) ?_
  · intro i _
    exact Finset.mem_range.mpr i.val_lt
  · intro i _
    rfl

noncomputable def cmAverage (n : ℕ) (z : ℂ) :=
  average n (quadDisc n) (fun x => fCM (ofComplex (z + (x:ℂ))))

lemma cmAverage_apply (n : ℕ) [Fact (IsTunnellN n)] (τ : ℍ) :
    cmAverage n τ = ∑ u : ZMod (quadDisc n), discDirichlet n u *
      fCM (shiftMat ((u.val:ℝ) / quadDisc n) • τ) := by
  rw [cmAverage,average_eq_zmod]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fr,Rat.cast_div,Int.cast_natCast]
  rw [← ofComplex_apply (shiftMat ((u.val:ℝ) / quadDisc n) • τ),shiftMat_smul_coe]
  push_cast
  rfl

theorem cmAverage_hasSum (n : ℕ) [Fact (IsTunnellN n)] (τ : ℍ) :
    HasSum (fun k : ℕ => (congruentCoeff n k : ℂ) •
      Function.Periodic.qParam 1 (τ:ℂ)^k) ((discGauss n)⁻¹ * cmAverage n τ) := by
  have hterm (u : ZMod (quadDisc n)) : HasSum (fun k : ℕ =>
      (discDirichlet n u * (cmCoeff k:ℂ) *
        cexp (2*π*I*(k:ℂ)*(u.val:ℂ)/quadDisc n)) • Function.Periodic.qParam 1 (τ:ℂ)^k)
      (discDirichlet n u * fCM (shiftMat ((u.val:ℝ)/quadDisc n) • τ)) := by
    have hu := (hasSum_fCM_qExpansion (shiftMat ((u.val:ℝ)/quadDisc n) • τ)).mul_left
      (discDirichlet n u)
    refine hu.congr_fun fun k => ?_
    simp only [smul_eq_mul,Function.Periodic.qParam,shiftMat_smul_coe,ofReal_div,
      ofReal_natCast,ofReal_one,div_one,← Complex.exp_nat_mul]
    rw [show (k:ℂ) * (2*π*I*((τ:ℂ)+(u.val:ℂ)/quadDisc n)) =
      2*π*I*(k:ℂ)*(u.val:ℂ)/quadDisc n + (k:ℂ)*(2*π*I*(τ:ℂ)) by ring,Complex.exp_add]
    ring
  have hsum := (hasSum_sum (s := (Finset.univ : Finset (ZMod (quadDisc n))))
    (fun u _ => hterm u)).mul_left (discGauss n)⁻¹
  rw [← cmAverage_apply] at hsum
  refine hsum.congr_fun fun k => ?_
  simp only [smul_eq_mul,← Finset.sum_mul]
  have H : (∑ u : ZMod (quadDisc n), discDirichlet n u * (cmCoeff k:ℂ) *
      cexp (2*π*I*(k:ℂ)*(u.val:ℂ)/quadDisc n)) =
      (cmCoeff k:ℂ)*((discChar n k:ℂ)*discGauss n) := by
    rw [← discGauss_shift,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [H,← discChar_cmCoeff,Int.cast_mul]
  field_simp [discGauss_ne_zero n]

theorem cmAverage_odd {m : ℕ} [NeZero m] [h : Fact (IsTunnellN m)] (ho : Odd m) (τ : ℍ) :
    cmAverage m τ = discGauss m * fCongruentOdd m τ := by
  have ht := hasSum_twistCuspForm_qExpansion fCM h.out.1 ho hasSum_fCM_qExpansion τ
  have hh := cmAverage_hasSum m τ
  simp only [congruentCoeff,Nat.not_even_iff_odd.mpr ho,↓reduceIte] at hh
  have H := congrArg (fun w : ℂ => discGauss m * w) (hh.unique ht)
  simp only [mul_inv_cancel_left₀ (discGauss_ne_zero m)] at H
  exact H

theorem cmAverage_even {m : ℕ} [NeZero m] [Fact (IsTunnellN (2*m))]
    (hs : Squarefree m) (ho : Odd m) (τ : ℍ) :
    cmAverage (2*m) τ = discGauss (2*m) * fCongruentEven m τ := by
  have ht := hasSum_twistCuspForm_qExpansion fCM2 hs ho hasSum_fCM2_qExpansion τ
  have hh := cmAverage_hasSum (2*m) τ
  have he : Even (2*m) := ⟨m,by ring⟩
  simp only [congruentCoeff,he,↓reduceIte,show 2*m/2=m by omega] at hh
  have H := congrArg (fun w : ℂ => discGauss (2*m) * w) (hh.unique ht)
  simp only [mul_inv_cancel_left₀ (discGauss_ne_zero (2*m))] at H
  exact H

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
