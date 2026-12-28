import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossGenerator
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossDiagonal

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The forward integral pullback. Multiplying a general Hurwitz coefficient by
four puts it in every base order. This factor can be removed after expanding
the generators because their ideal norms are odd.
-/

lemma gross_left_induction {n : ℕ} {φ : QuadRing n →+* Hurwitz} {I : Ideal (QuadRing n)}
    {g : Hurwitz} (hg : g ∈ hurwitzLeftIdeal φ I) (P : Hurwitz → Prop)
    (h₀ : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ h : Hurwitz, ∀ r ∈ I, P (h * φ r)) : P g := by
  obtain ⟨l,hl,rfl⟩ := hg
  induction l with
  | nil => exact h₀
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons]
    exact hadd _ _ (hmul p.1 p.2 (hl p (List.mem_cons_self ..)))
      (ih fun q hq => hl q (List.mem_cons_of_mem p hq))

lemma gross_cancel_four {n : ℕ} [Fact (IsTunnellN n)] {I J : Ideal (QuadRing n)}
    (hJ : J ≠ ⊥) (hodd : Odd (Ideal.absNorm J)) {x : QuadRing n} (hx : x ∈ I)
    (h4 : (4 : QuadRing n) * x ∈ I * J) : x ∈ I * J := by
  have hc : (4 : ℕ).Coprime (Ideal.absNorm J) := (Nat.coprime_two_left.mpr hodd).pow_left 2
  have hn : (Ideal.absNorm J : QuadRing n) * x ∈ I * J := by
    rw [mul_comm (Ideal.absNorm J : QuadRing n) x]
    exact Ideal.mul_mem_mul hx (gross_absNorm_mem hJ)
  exact gross_mul_mem_cancel hc (by simpa only [Nat.cast_ofNat] using h4) hn

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (F : GrossFrame k n)
  (A B : GrossRep n)

def InLattice (u : Hurwitz) : Prop :=
  ∃ x ∈ A.X B, ∃ y ∈ F.Y A B, F.Coords u x y

lemma lattice_zero : F.InLattice A B 0 := by
  refine ⟨0,(A.X B).zero_mem,0,(F.Y A B).zero_mem,?_⟩
  simpa using F.coords_of_quad 0

lemma lattice_add {u v : Hurwitz} (hu : F.InLattice A B u) (hv : F.InLattice A B v) :
    F.InLattice A B (u + v) := by
  obtain ⟨x,hx,y,hy,h⟩ := hu
  obtain ⟨x',hx',y',hy',h'⟩ := hv
  exact ⟨_,(A.X B).add_mem hx hx',_,(F.Y A B).add_mem hy hy',h.add h'⟩

lemma lattice_mul {r s : QuadRing n} (hr : r ∈ A.I) (hs : s ∈ B.I)
    {u : Hurwitz} (hu : u ∈ F.O) :
    F.InLattice A B (F.φ (star r) * u * F.φ s) := by
  let v : F.O := ⟨u,hu⟩
  refine ⟨_,?_,_,?_,((F.coords v).left (star r)).right s⟩
  · have he : star r * F.pos v * s = F.pos v * (star r * s) := by ac_rfl
    rw [he]
    exact Ideal.mul_mem_mul (F.pos_mem v) (Ideal.mul_mem_mul (gross_star_mem hr) hs)
  · have he : star s * (star r * F.neg v) = F.neg v * (star r * star s) := by ac_rfl
    rw [he]
    exact Ideal.mul_mem_mul (F.neg_mem v) (Ideal.mul_mem_mul (gross_star_mem hr) (gross_star_mem hs))

lemma lattice_four_pull (t : Hurwitz) : F.InLattice A B (4 * F.pull A B t) := by
  unfold pull
  apply gross_left_induction (F.gen_mem A)
    (fun g => F.InLattice A B (4 * (g.conj * t * F.gen B)))
  · simpa [Hurwitz.conj_zero] using F.lattice_zero A B
  · intro g g' h h'
    rw [Hurwitz.conj_add,add_mul,add_mul,mul_add]
    exact F.lattice_add A B h h'
  · intro g r hr
    apply gross_left_induction (F.gen_mem B)
      (fun h => F.InLattice A B (4 * ((g * F.φ r).conj * t * h)))
    · simpa using F.lattice_zero A B
    · intro h h' h₁ h₂
      rw [mul_add,mul_add]
      exact F.lattice_add A B h₁ h₂
    · intro h s hs
      have hu := baseOrder_four_mul_mem k F.a (g.conj * t * h)
      have he : (4 : Hurwitz) * ((g * F.φ r).conj * t * (h * F.φ s)) =
          F.φ (star r) * (4 * (g.conj * t * h)) * F.φ s := by
        rw [F.φ_star,Hurwitz.conj_mul]
        simp only [mul_assoc]
        rw [← mul_assoc,show (4 : Hurwitz) * (F.φ r).conj = (F.φ r).conj * 4 from
          Hurwitz.natCast_mul_comm 4 _,mul_assoc]
      rw [he]
      exact F.lattice_mul A B hr hs hu

theorem coords_pull {t : Hurwitz} {x y : QuadRing n} (h : F.Coords (F.pull A B t) x y) :
    x ∈ A.X B ∧ y ∈ F.Y A B := by
  obtain ⟨r,hr,s,hs,h4⟩ := F.lattice_four_pull A B t
  have h' := h.left (4 : QuadRing n)
  rw [map_ofNat] at h'
  obtain ⟨hr',hs'⟩ := h4.unique h4.1
  obtain ⟨hx',hy'⟩ := h'.unique h4.1
  have hmem : F.Glued x y := ⟨_,h⟩
  exact ⟨gross_cancel_four (A.P_ne B) (by rw [A.P_norm]; exact A.odd.mul B.odd) hmem.mem.1
      (by rw [hx',← hr']; exact hr),
    gross_cancel_four (A.Q_ne B) (by rw [A.Q_norm]; exact A.odd.mul B.odd) hmem.mem.2
      (by rw [hy',← hs']; exact hs)⟩

theorem pull_lattice {t : Hurwitz} (ht : k.inHom (F.idx A) (F.idx B) t = true) :
    F.InLattice A B (F.pull A B t) := by
  have h := F.coords ⟨_,F.pull_mem A B ht⟩
  obtain ⟨hx,hy⟩ := F.coords_pull A B h
  exact ⟨_,hx,_,hy,h⟩

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
