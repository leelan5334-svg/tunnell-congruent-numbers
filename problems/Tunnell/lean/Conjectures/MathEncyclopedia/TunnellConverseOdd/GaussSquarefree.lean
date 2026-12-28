import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMTwist
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussPhase

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Replace the quadratic exponential sum by the Gauss sum of the Jacobi
character. At a prime this is a count of square roots. For a squarefree
product we restrict an injective additive character to each CRT factor.
-/

open Complex Real Filter Topology
namespace Phase

lemma prime_sum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hi : Function.Injective ψ) :
    ∑ x : ZMod p, ψ (x^2) = ∑ x : ZMod p, jacobiChar p x * ψ x := by
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hn : ψ ≠ 1 := by
    intro h
    apply zero_ne_one (α := ZMod p)
    apply hi
    rw [h]
    rfl
  have hs := AddChar.sum_eq_zero_of_ne_one hn
  calc
    _ = ∑ y : ZMod p, ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => x^2 = y), ψ y :=
          (Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
            (g := fun x : ZMod p => x^2) (by simp) ψ).symm
    _ = ∑ y : ZMod p, (jacobiChar p y + 1) * ψ y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have he : Finset.univ.filter (fun x : ZMod p => x^2 = y) =
              {x : ZMod p | x^2 = y}.toFinset := by ext; simp
          rw [he,Finset.sum_const,nsmul_eq_mul]
          have hh := congrArg (Int.cast : ℤ → ℂ) (quadraticChar_card_sqrts hc y)
          rw [Int.cast_natCast,Int.cast_add,Int.cast_one] at hh
          rw [hh]
          have hj : jacobiChar p y = (quadraticChar (ZMod p) y : ℂ) := by
            change (jacobiSym (y.val:ℤ) p : ℂ) = _
            rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,
              ZMod.natCast_zmod_val]
          rw [hj]
    _ = _ := by simp only [add_mul,one_mul,Finset.sum_add_distrib,hs,add_zero]

lemma jacobi_crt {u v : ℕ} [NeZero u] [NeZero v] (h : Nat.Coprime u v)
    (x : ZMod u) (y : ZMod v) :
    jacobiChar (u*v) ((ZMod.chineseRemainder h).symm (x,y)) =
      jacobiChar u x * jacobiChar v y := by
  let z := (ZMod.chineseRemainder h).symm (x,y)
  have hz : ZMod.chineseRemainder h (z.val:ZMod (u*v)) = (x,y) := by
    rw [ZMod.natCast_zmod_val]
    exact (ZMod.chineseRemainder h).apply_symm_apply _
  rw [map_natCast] at hz
  have hx : (z.val:ZMod u) = x := congrArg Prod.fst hz
  have hy : (z.val:ZMod v) = y := congrArg Prod.snd hz
  change (jacobiSym (z.val:ℤ) (u*v) : ℂ) = _
  rw [jacobiSym.mul_right' _ (NeZero.ne u) (NeZero.ne v),Int.cast_mul,
    ← jacobiChar_apply_nat,← jacobiChar_apply_nat,hx,hy]

def QuadraticSum (m : ℕ) [NeZero m] : Prop :=
  ∀ ψ : AddChar (ZMod m) ℂ, Function.Injective ψ →
    ∑ x : ZMod m, ψ (x^2) = ∑ x : ZMod m, jacobiChar m x * ψ x

private def SumProperty {R : Type} [CommRing R] [Fintype R] (g : R → ℂ) : Prop :=
  ∀ ψ : AddChar R ℂ, Function.Injective ψ → ∑ x, ψ (x^2) = ∑ x, g x * ψ x

private lemma sum_product {U V W : Type} [CommRing U] [CommRing V] [CommRing W]
    [Fintype U] [Fintype V] [Fintype W] (e : U × V ≃+* W)
    {f : U → ℂ} {g : V → ℂ} {w : W → ℂ}
    (he : ∀ x y, w (e (x,y)) = f x * g y)
    (hu : SumProperty f) (hv : SumProperty g) : SumProperty w := by
  intro ψ hi
  let A := ψ.compAddMonoidHom (e.toRingHom.toAddMonoidHom.comp
    (AddMonoidHom.inl (U) (V)))
  let B := ψ.compAddMonoidHom (e.toRingHom.toAddMonoidHom.comp
    (AddMonoidHom.inr (U) (V)))
  have ha : Function.Injective A := by
    intro x y hxy
    exact congrArg Prod.fst (e.injective (hi (show ψ (e (x,0)) = ψ (e (y,0)) from hxy)))
  have hb : Function.Injective B := by
    intro x y hxy
    exact congrArg Prod.snd (e.injective (hi (show ψ (e (0,x)) = ψ (e (0,y)) from hxy)))
  have hh (x : U) (y : V) : ψ (e (x,y)) = A x * B y := by
    change _ = ψ (e (x,0)) * ψ (e (0,y))
    rw [← AddChar.map_add_eq_mul,← map_add]
    simp
  rw [← e.toEquiv.sum_comp (fun x => ψ (x^2)),
    ← e.toEquiv.sum_comp (fun x => w x * ψ x),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  calc
    _ = (∑ x : U, A (x^2)) * ∑ y : V, B (y^2) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          change ψ ((e (x,y))^2) = _
          rw [← map_pow]
          exact hh (x^2) (y^2)
    _ = _ := by
          rw [hu A ha,hv B hb,Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          change _ = w (e (x,y)) * ψ (e (x,y))
          rw [hh,he]
          ring

lemma sum_crt {u v : ℕ} [NeZero u] [NeZero v] (h : Nat.Coprime u v)
    (hu : QuadraticSum u) (hv : QuadraticSum v) : QuadraticSum (u*v) :=
  sum_product (ZMod.chineseRemainder h).symm (f := jacobiChar u) (g := jacobiChar v)
    (w := jacobiChar (u*v)) (jacobi_crt h) hu hv

theorem sum_squarefree (m : ℕ) : ∀ [NeZero m], Squarefree m → Odd m → QuadraticSum m := by
  induction m using Nat.recOnMul with
  | zero =>
    intro _ hs
    exact (hs.ne_zero rfl).elim
  | one =>
    intro _ _ _ ψ _
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : x = 1 := Subsingleton.elim _ _
    rw [hx,one_pow,map_one (jacobiChar 1),one_mul]
  | prime p hp =>
    intro _ _ ho
    let _ : Fact p.Prime := ⟨hp⟩
    exact prime_sum (show p ≠ 2 by rw [Nat.odd_iff] at ho; omega)
  | mul u v hu hv =>
    intro _ hs ho
    have su := hs.squarefree_of_dvd (dvd_mul_right u v)
    have sv := hs.squarefree_of_dvd (dvd_mul_left v u)
    let _ : NeZero u := ⟨su.ne_zero⟩
    let _ : NeZero v := ⟨sv.ne_zero⟩
    obtain ⟨ou,ov⟩ := Nat.odd_mul.mp ho
    exact sum_crt (Nat.coprime_of_squarefree_mul hs) (hu su ou) (hv sv ov)

theorem jacobi_gauss (m : ℕ) [NeZero m] (hs : Squarefree m) (ho : Odd m) :
    gaussSum (jacobiChar m) ZMod.stdAddChar =
      (if m % 4 = 1 then 1 else I) * (Real.sqrt m:ℂ) := by
  rw [← evaluate_odd m ho,finite_eq_zmod]
  exact (sum_squarefree m hs ho _ ZMod.injective_stdAddChar).symm

end Phase

end Conjectures.MathEncyclopedia.TunnellConverseOdd
