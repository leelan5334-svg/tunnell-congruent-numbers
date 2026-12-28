import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossIdentity

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Comparison of the norm-thirteen and norm-five shells. We retain the four
integral coordinates modulo four, so the same computation works for every
Hom lattice and every embedding vector. The finite comparison is checked
by reduction in the kernel.
-/

namespace Hurwitz

private def scaled13 (x : Hurwitz) : ℤ × ℤ × ℤ × ℤ :=
  (2 * x.c0 + x.c3, 2 * x.c1 + x.c3, 2 * x.c2 + x.c3, x.c3)

private def unscaled13 (t : ℤ × ℤ × ℤ × ℤ) : Hurwitz :=
  ofHalfOdd4 t.1 t.2.1 t.2.2.1 t.2.2.2

private def coords13 (p : Bool) : List ℤ :=
  if p then [-7,-5,-3,-1,1,3,5,7] else [-6,-4,-2,0,2,4,6]

private lemma mem_coords13 {x : ℤ} {p : Bool} :
    x ∈ coords13 p ↔ -7 ≤ x ∧ x ≤ 7 ∧ x % 2 = (if p then 1 else 0) := by
  cases p <;> simp [coords13] <;> omega

private def box13 (p : Bool) : List (ℤ × ℤ × ℤ × ℤ) :=
  let s := coords13 p
  s ×ˢ (s ×ˢ (s ×ˢ s))

private def sq13 (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = 52)

private def tuples13 := (box13 false ++ box13 true).filter sq13

def norm13List := tuples13.map unscaled13

private lemma box13_spec (p : Bool) (a b c d : ℤ) :
    (a,b,c,d) ∈ box13 p ↔ a ∈ coords13 p ∧ b ∈ coords13 p ∧ c ∈ coords13 p ∧ d ∈ coords13 p := by
  simp only [box13,List.mem_product]

private lemma box13_inv {t : ℤ × ℤ × ℤ × ℤ} {p : Bool} (h : t ∈ box13 p) :
    scaled13 (unscaled13 t) = t := by
  obtain ⟨a,b,c,d⟩ := t
  rw [box13_spec] at h
  simp only [mem_coords13] at h
  simp only [scaled13,unscaled13,ofHalfOdd4,Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega,trivial⟩

private lemma tuples13_inv {t : ℤ × ℤ × ℤ × ℤ} (h : t ∈ tuples13) :
    scaled13 (unscaled13 t) = t := by
  rcases List.mem_append.mp (List.mem_filter.mp h).1 with h|h <;> exact box13_inv h

lemma norm13List_nodup : norm13List.Nodup := by
  have hn : ∀ p, (box13 p).Nodup := by
    intro p
    have hd : (coords13 p).Nodup := by cases p <;> decide
    exact hd.product (hd.product (hd.product hd))
  apply List.Nodup.map_on
  · intro t ht s hs he
    exact (tuples13_inv ht).symm.trans ((congrArg scaled13 he).trans (tuples13_inv hs))
  apply List.Nodup.filter
  rw [List.nodup_append]
  refine ⟨hn _,hn _,?_⟩
  rintro ⟨a,b,c,d⟩ h₁ _ h₂ rfl
  have h0 := (mem_coords13.mp ((box13_spec _ _ _ _ _).mp h₁).1).2.2
  have h1 := (mem_coords13.mp ((box13_spec _ _ _ _ _).mp h₂).1).2.2
  simp at h0 h1
  omega

private lemma coord13_bound {a : ℤ} (h : a^2 ≤ 52) : -7 ≤ a ∧ a ≤ 7 := by
  constructor
  · by_contra! hn
    have hh : a ≤ -8 := by omega
    nlinarith
  · by_contra! hn
    have hh : 8 ≤ a := by omega
    nlinarith

lemma mem_norm13List_iff (x : Hurwitz) : x ∈ norm13List ↔ x.norm = 13 := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have hs := (List.mem_filter.mp ht).2
    have h : sq13 (scaled13 (unscaled13 t)) = true := by rw [tuples13_inv ht]; exact hs
    have hj := of_decide_eq_true h
    simp only [scaled13] at hj
    rw [← four_mul_norm] at hj
    omega
  · intro h
    have hx := four_mul_norm x
    rw [h] at hx
    have hs : sq13 (scaled13 x) = true := by
      apply decide_eq_true
      exact hx.symm
    have he : unscaled13 (scaled13 x) = x := by
      apply Hurwitz.ext <;> simp [unscaled13,scaled13,ofHalfOdd4]
    refine List.mem_map.mpr ⟨scaled13 x,List.mem_filter.mpr ⟨?_,hs⟩,he⟩
    let a := 2 * x.c0 + x.c3
    let b := 2 * x.c1 + x.c3
    let c := 2 * x.c2 + x.c3
    let d := x.c3
    have hsum : a^2 + b^2 + c^2 + d^2 = 52 := hx.symm
    have ha := coord13_bound (a := a) (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d])
    have hb := coord13_bound (a := b) (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d])
    have hc := coord13_bound (a := c) (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d])
    have hd := coord13_bound (a := d) (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])
    change (a,b,c,d) ∈ box13 false ++ box13 true
    rw [List.mem_append,box13_spec,box13_spec]
    simp only [mem_coords13,Bool.false_eq_true,↓reduceIte]
    have hpar : a % 2 = d % 2 ∧ b % 2 = d % 2 ∧ c % 2 = d % 2 := by
      unfold a b c d; omega
    omega

def norm13Finset : Finset Hurwitz := ⟨norm13List,norm13List_nodup⟩

private def comparison13 := norm5List ++ (List.replicate 8 unitsList).flatten

private def sortKey4 (x : HurwitzMod 4) : ℕ :=
  x.c0.val + 4 * (x.c1.val + 4 * (x.c2.val + 4 * x.c3.val))

private def radix4 (l : List (HurwitzMod 4)) : ℕ → List (HurwitzMod 4)
  | 0 => l
  | n+1 =>
    let s := radix4 l n
    let bit := fun x => Nat.testBit (sortKey4 x) n
    s.filter bit ++ s.filter (fun x => !bit x)

private lemma radix4_perm (l : List (HurwitzMod 4)) (n : ℕ) : (radix4 l n).Perm l := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (List.filter_append_perm _ _).trans ih

private def sortedResidues (l : List Hurwitz) : List (HurwitzMod 4) :=
  radix4 (l.map (HurwitzMod.ofHurwitz 4)) 8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma sortedResidues_eq : sortedResidues norm13List = sortedResidues comparison13 := by
  decide +kernel

theorem residues13_perm : (norm13List.map (HurwitzMod.ofHurwitz 4)).Perm
    (comparison13.map (HurwitzMod.ofHurwitz 4)) := by
  have h (l : List Hurwitz) : (sortedResidues l).Perm (l.map (HurwitzMod.ofHurwitz 4)) :=
    radix4_perm _ _
  exact (h _).symm.trans (sortedResidues_eq.symm ▸ h comparison13)

lemma countP_norm13 (P : HurwitzMod 4 → Bool) :
    norm13List.countP (P ∘ HurwitzMod.ofHurwitz 4) =
      norm5List.countP (P ∘ HurwitzMod.ofHurwitz 4) +
        8 * unitsList.countP (P ∘ HurwitzMod.ofHurwitz 4) := by
  have h := residues13_perm.countP_eq P
  rw [List.countP_map,List.countP_map,comparison13,List.countP_append,
    List.countP_flatten,List.map_replicate,List.sum_replicate,smul_eq_mul] at h
  exact h

end Hurwitz

lemma grossH_thirteen (k : OrderKind) (i j : Fin k.classNum) :
    grossH k 13 i j = k.H5 i j + 8 * k.H1 i j := by
  let p := k.inHom i j
  let P := fun x => k.inR4 (k.rep4 i * x * HurwitzMod.invMod4 (k.rep4 j))
  have hf : grossHom k i j 13 =
      ↑(Hurwitz.norm13Finset.filter (fun y => p y = true)) := by
    ext t
    simp only [grossHom,Set.mem_ofPred_eq,Nat.cast_ofNat,Finset.mem_coe,Finset.mem_filter]
    change _ ↔ t ∈ Hurwitz.norm13List ∧ _
    rw [Hurwitz.mem_norm13List_iff]
  rw [grossH,hf,Set.ncard_coe_finset,OrderKind.H5_eq_countP,OrderKind.H1_eq_countP]
  have he : (Hurwitz.norm13Finset.filter (fun y => p y = true)).card =
      Hurwitz.norm13List.countP p := by
    change (Multiset.filter (fun y => p y = true) (Hurwitz.norm13List : Multiset Hurwitz)).card = _
    rw [Multiset.filter_coe,Multiset.coe_card,List.countP_eq_length_filter]
    congr 1
    rw [show (fun b => decide (p b = true)) = p by funext b; simp]
  rw [he]
  exact Hurwitz.countP_norm13 P

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]

theorem grossTrace_thirteen (h : OrderMatches k n) :
    grossTrace k n 13 = grossTrace k n 5 + 8 * grossTrace k n 1 := by
  rw [← cOrd_mul_grossH_eq_grossTrace h (m := 13) (by decide),
    ← cOrd_mul_grossH_eq_grossTrace h (m := 5) (by decide),
    ← cOrd_mul_grossH_eq_grossTrace h (m := 1) (by decide),
    grossH_five,grossH_one,mul_left_comm (8 : ℚ) (cOrd k : ℚ),← mul_add]
  congr 1
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [grossH_thirteen]
  push_cast
  ring

theorem grossTrace_diff_eq_thirteen (h : OrderMatches k n) :
    6 * grossTrace k n 1 - grossTrace k n 5 =
      14 * grossTrace k n 1 - grossTrace k n 13 := by
  rw [grossTrace_thirteen h]
  ring

end Conjectures.MathEncyclopedia.TunnellConverseOdd
