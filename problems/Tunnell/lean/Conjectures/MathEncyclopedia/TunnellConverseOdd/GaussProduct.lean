import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscDirichlet
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussPhase

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Factor a weighted exponential sum using representatives va + ub
for coprime moduli u and v. This keeps track of both local signs.
-/

open Complex Real Filter Topology
namespace Phase

noncomputable def root (m : ℕ) := cexp (2 * π * I / m)

noncomputable def weighted (m : ℕ) (F : ℤ → ℤ) :=
  ∑ j : Fin m, (F j.val:ℂ) * root m ^ j.val

lemma root_pow (m j : ℕ) : root m ^ j = cexp (2 * π * I * (j:ℂ) / m) := by
  rw [root,← Complex.exp_nat_mul]
  congr 1
  ring

lemma weighted_eq (m : ℕ) [NeZero m] (F : ℤ → ℤ) :
    weighted m F = ∑ x : ZMod m, (F x.val:ℂ) * ZMod.stdAddChar x := by
  unfold weighted
  refine Finset.sum_nbij' (fun j : Fin m => (j.val : ZMod m))
    (fun x : ZMod m => (⟨x.val,x.val_lt⟩ : Fin m)) (by simp) (by simp) ?_ ?_ ?_
  · intro j _
    exact Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  · intro x _
    exact ZMod.natCast_zmod_val _
  · intro j _
    rw [ZMod.val_natCast_of_lt j.isLt,root_pow]
    congr 1
    simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := m) j.val).symm

variable {u v : ℕ} [NeZero u] [NeZero v]

private def assemble (u v : ℕ) (z : Fin u × Fin v) : ZMod (u*v) :=
  ((v*z.1.val + u*z.2.val:ℕ):ZMod (u*v))

private lemma assemble_bij (h : Nat.Coprime u v) : Function.Bijective (assemble u v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [ZMod.card]⟩
  rintro ⟨x,y⟩ ⟨a,b⟩ he
  have hz : v*x.val + u*y.val ≡ v*a.val + u*b.val [MOD u*v] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have hu : v*x.val ≡ v*a.val [MOD u] := by
    simpa using hz.of_dvd (dvd_mul_right u v)
  have hv : u*y.val ≡ u*b.val [MOD v] := by
    simpa using hz.of_dvd (dvd_mul_left v u)
  exact Prod.ext (Fin.ext ((hu.cancel_left_of_coprime h).eq_of_lt_of_lt x.isLt a.isLt))
    (Fin.ext ((hv.cancel_left_of_coprime h.symm).eq_of_lt_of_lt y.isLt b.isLt))

private lemma assemble_char (x : Fin u) (y : Fin v) :
    ZMod.stdAddChar (assemble u v (x,y)) = root u ^ x.val * root v ^ y.val := by
  have hu : (u:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
  have hv : (v:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have H := ZMod.stdAddChar_coe (N := u*v) ((v*x.val + u*y.val : ℕ):ℤ)
  rw [Int.cast_natCast] at H
  rw [assemble,H,root_pow,root_pow,← Complex.exp_add]
  congr 1
  push_cast
  field_simp

theorem weighted_product (h : Nat.Coprime u v) (F G H : ℤ → ℤ)
    (hper : ∀ a b : ℤ, a ≡ b [ZMOD ((u*v:ℕ):ℤ)] → H a = H b)
    (hprod : ∀ a b : ℤ, H (v*a + u*b) = F a * G b) :
    weighted (u*v) H = weighted u F * weighted v G := by
  rw [weighted_eq,← (Equiv.ofBijective _ (assemble_bij h)).sum_comp
      (fun z => (H z.val:ℂ) * ZMod.stdAddChar z),
    Fintype.sum_prod_type,weighted,weighted,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (H (assemble u v (x,y)).val:ℂ) * ZMod.stdAddChar (assemble u v (x,y)) = _
  have hz : ((assemble u v (x,y)).val:ℤ) ≡ (v:ℤ)*x.val + (u:ℤ)*y.val [ZMOD ((u*v:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val,assemble]
    push_cast
    rfl
  rw [hper _ _ hz,hprod,Int.cast_mul,assemble_char]
  ring

end Phase

end Conjectures.MathEncyclopedia.TunnellConverseOdd
