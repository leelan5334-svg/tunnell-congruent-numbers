import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossGenerator

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Integral divisibility of Hurwitz quaternions and cancellation of an odd
integer in every Hom lattice.
-/

def GrossDiv (q : ℕ) (u : Hurwitz) : Prop := ∃ t : Hurwitz, u = (q : Hurwitz) * t

namespace GrossDiv

variable {r s : ℕ} {u v : Hurwitz}

lemma add (hu : GrossDiv r u) (hv : GrossDiv r v) : GrossDiv r (u + v) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  exact ⟨x + y,mul_add _ _ _ |>.symm⟩

lemma mul (hu : GrossDiv r u) (hv : GrossDiv s v) : GrossDiv (r * s) (u * v) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  refine ⟨x * y,?_⟩
  rw [Nat.cast_mul,mul_assoc,← mul_assoc x,← Hurwitz.natCast_mul_comm,mul_assoc,mul_assoc]

lemma mul_right (hu : GrossDiv r u) (w : Hurwitz) : GrossDiv r (u * w) := by
  obtain ⟨x,rfl⟩ := hu
  exact ⟨x * w,mul_assoc _ _ _⟩

lemma cancel (hc : r.Coprime s) (hu : GrossDiv s ((r : Hurwitz) * u)) : GrossDiv s u := by
  obtain ⟨t,ht⟩ := hu
  obtain ⟨a,b,hab⟩ := hc.isCoprime
  have h : (a : Hurwitz) * (r : Hurwitz) + (b : Hurwitz) * (s : Hurwitz) = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : Hurwitz)) hab
  refine ⟨(a : Hurwitz) * t + (b : Hurwitz) * u,?_⟩
  calc
    u = ((a : Hurwitz) * (r : Hurwitz) + (b : Hurwitz) * (s : Hurwitz)) * u := by rw [h,one_mul]
    _ = _ := by
      rw [add_mul,mul_assoc,mul_assoc,ht,mul_add,← mul_assoc,← mul_assoc,
        ← Hurwitz.natCast_mul_comm,← Hurwitz.natCast_mul_comm,mul_assoc,mul_assoc]

end GrossDiv

lemma gross_hom_four (k : OrderKind) (a b : Fin (OrderKind.classNum k)) (t : Hurwitz) :
    k.inHom a b (((4 : ℕ) : Hurwitz) * t) = true := by
  rw [OrderKind.inHom,map_mul,Hurwitz.ofHurwitz_natCast,show ((4 : ℕ) : ZMod 4) = 0 by decide]
  change k.inR4 (k.rep4 a * (0 * HurwitzMod.ofHurwitz 4 t) * HurwitzMod.invMod4 (k.rep4 b)) = true
  rw [zero_mul,mul_zero,zero_mul]
  cases k <;> decide

lemma gross_hom_cancel {k : OrderKind} {a b : Fin (OrderKind.classNum k)}
    {q : ℕ} (hq : Odd q) {t : Hurwitz} (ht : k.inHom a b ((q : Hurwitz) * t) = true) :
    k.inHom a b t = true := by
  have hc : q.Coprime 4 := (Nat.coprime_two_right.mpr hq).pow_right 2
  obtain ⟨x,y,hxy⟩ := hc.isCoprime
  have h : (x : Hurwitz) * (q : Hurwitz) + (y : Hurwitz) * ((4 : ℕ) : Hurwitz) = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : Hurwitz)) hxy
  have hsum := k.inHom_add (k.inHom_intCast_mul x ht)
    (k.inHom_intCast_mul y (gross_hom_four k a b t))
  rwa [← mul_assoc,← mul_assoc,← add_mul,h,one_mul] at hsum

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (F : GrossFrame k n)
  (A B : GrossRep n)

lemma div_right {s : QuadRing n} (hs : s ∈ B.I) :
    GrossDiv B.q (F.φ s * (F.gen B).conj) := by
  obtain ⟨t,ht⟩ := (F.gen_spec B _).mp (hurwitzLeftIdeal_mem_of_mem F.φ B.I hs)
  exact ⟨t,by rw [ht,mul_assoc,F.gen_mul_conj,Hurwitz.natCast_mul_comm]⟩

lemma div_left {r : QuadRing n} (hr : r ∈ starIdeal A.I) :
    GrossDiv A.q (F.gen A * F.φ r) := by
  have hrs := gross_star_mem hr
  rw [starIdeal_starIdeal] at hrs
  obtain ⟨t,ht⟩ := (F.gen_spec A _).mp (hurwitzLeftIdeal_mem_of_mem F.φ A.I hrs)
  rw [F.φ_star] at ht
  have h := congrArg Hurwitz.conj ht
  rw [Hurwitz.conj_conj,Hurwitz.conj_mul] at h
  exact ⟨t.conj,by rw [h,← mul_assoc,F.gen_mul_conj]⟩

lemma push_add (u v : Hurwitz) : F.push A B (u + v) = F.push A B u + F.push A B v := by
  rw [push,push,push,mul_add,add_mul]

lemma push_scalar (r : ℕ) (u : Hurwitz) :
    F.push A B ((r : Hurwitz) * u) = (r : Hurwitz) * F.push A B u := by
  rw [push,push,← mul_assoc,← Hurwitz.natCast_mul_comm,mul_assoc,mul_assoc,mul_assoc]

lemma push_pos_div {x : QuadRing n} (hx : x ∈ A.P B) :
    GrossDiv (A.q * B.q) (F.push A B (F.φ x)) := by
  refine Submodule.mul_induction_on hx ?_ ?_ (C := fun r => GrossDiv (A.q * B.q)
    (F.push A B (F.φ r)))
  · intro r hr s hs
    rw [map_mul,push,← mul_assoc,mul_assoc _ (F.φ s)]
    exact (F.div_left A hr).mul (F.div_right B hs)
  · intro r s hr hs
    rw [map_add,F.push_add]
    exact hr.add hs

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
