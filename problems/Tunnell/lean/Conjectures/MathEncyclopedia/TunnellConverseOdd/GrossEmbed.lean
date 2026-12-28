import Conjectures.MathEncyclopedia.TunnellConverseOdd.ThreeSquares
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GenusTheory
import Mathlib.Tactic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
# Quadratic Embeddings into Hurwitz Suborders and Left Ideal Generators

We establish the local-global algebra linking `QuadRing n` to the discriminant-32 Hurwitz suborders:
1. `OrderMatches k n`, the algebra of `inHom`, and conjugation invariance of `inTarget8` and `embSet`.
2. The injective ring homomorphism `embedQuad : QuadRing n →+* Hurwitz` for `α ∈ embSet k n a`,
   together with the exact centralizer theorem `g * α = α * g ↔ g ∈ Set.range (embedQuad α)`.
3. The left Hurwitz ideal `hurwitzLeftIdeal φ 𝔞 = ℋ * φ(𝔞)`, the exact norm theorem
   `g₀.norm = Ideal.absNorm 𝔞`, and unique double-coset alignment `exists_aligned_ideal_gen`.
-/

section OrderAlgebra

/-- Compatibility between a discriminant-32 Hurwitz suborder `k` and a squarefree `n`. -/
def OrderMatches : OrderKind → ℕ → Prop
  | .Rw, n => n % 8 = 3
  | .Ri, n => n % 8 = 1
  | .Rs2, n => n % 16 = 2
  | .Rs10, n => n % 16 = 10

lemma OrderMatches.mod8 {k : OrderKind} {n : ℕ} (hm : OrderMatches k n) :
    match k with
    | .Rw => n % 8 = 3
    | .Ri => n % 8 = 1
    | .Rs2 => n % 8 = 2
    | .Rs10 => n % 8 = 2 := by
  cases k <;> simp only [OrderMatches] at hm ⊢ <;> omega

lemma OrderMatches.isTunnellN {k : OrderKind} {n : ℕ} (hsq : Squarefree n)
    (hm : OrderMatches k n) : IsTunnellN n := by
  refine ⟨hsq, ?_⟩
  cases k <;> simp only [OrderMatches] at hm
  · exact Or.inr (Or.inr hm)
  · exact Or.inl hm
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inl (by omega))

lemma zmod4_of_int_mod4 {m r : ℤ} (h : m % 4 = r) : (m : ZMod 4) = (r : ZMod 4) := by
  have hdiv := Int.emod_add_mul_ediv m 4
  rw [h] at hdiv
  have hcast : ((r + 4 * (m / 4) : ℤ) : ZMod 4) = (m : ZMod 4) := congrArg Int.cast hdiv
  rw [← hcast, Int.cast_add, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul, add_zero]

lemma zmod4_of_nat_mod4 {m r : ℕ} (h : m % 4 = r) : (m : ZMod 4) = (r : ZMod 4) := by
  have hdiv := Nat.mod_add_div m 4
  rw [h] at hdiv
  have hcast : ((r + 4 * (m / 4) : ℕ) : ZMod 4) = (m : ZMod 4) := congrArg Nat.cast hdiv
  rw [← hcast, Nat.cast_add, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul, add_zero]

lemma Hurwitz.intCast_mul_comm (c : ℤ) (x : Hurwitz) :
    (c : Hurwitz) * x = x * (c : Hurwitz) := by
  rw [Hurwitz.intCast_eq]; apply Hurwitz.ext <;> simp <;> ring

lemma Hurwitz.natCast_mul_comm (c : ℕ) (x : Hurwitz) :
    (c : Hurwitz) * x = x * (c : Hurwitz) := by
  simpa using Hurwitz.intCast_mul_comm (c : ℤ) x

lemma Hurwitz.intCast_c0 (c : ℤ) : (c : Hurwitz).c0 = c := by rw [Hurwitz.intCast_eq]
lemma Hurwitz.intCast_c1 (c : ℤ) : (c : Hurwitz).c1 = 0 := by rw [Hurwitz.intCast_eq]
lemma Hurwitz.intCast_c2 (c : ℤ) : (c : Hurwitz).c2 = 0 := by rw [Hurwitz.intCast_eq]
lemma Hurwitz.intCast_c3 (c : ℤ) : (c : Hurwitz).c3 = 0 := by rw [Hurwitz.intCast_eq]

lemma Hurwitz.conj_intCast (c : ℤ) : Hurwitz.conj (c : Hurwitz) = (c : Hurwitz) := by
  rw [Hurwitz.intCast_eq]; apply Hurwitz.ext <;> simp [Hurwitz.conj]

lemma Hurwitz.intCast_mul_cancel {c : ℤ} (hc : c ≠ 0) {x y : Hurwitz}
    (h : (c : Hurwitz) * x = (c : Hurwitz) * y) : x = y := by
  rw [Hurwitz.intCast_eq] at h
  have h0 := congrArg Hurwitz.c0 h
  have h1 := congrArg Hurwitz.c1 h
  have h2 := congrArg Hurwitz.c2 h
  have h3 := congrArg Hurwitz.c3 h
  simp only [Hurwitz.mul_c0, Hurwitz.mul_c1, Hurwitz.mul_c2, Hurwitz.mul_c3,
    zero_mul, sub_zero, add_zero, mul_zero] at h0 h1 h2 h3
  apply Hurwitz.ext
  · exact mul_left_cancel₀ hc h0
  · exact mul_left_cancel₀ hc h1
  · exact mul_left_cancel₀ hc h2
  · exact mul_left_cancel₀ hc h3

lemma Hurwitz.ofHurwitz_intCast (m : ℕ) (c : ℤ) :
    HurwitzMod.ofHurwitz m (c : Hurwitz) = HurwitzMod.ofScalar (c : ZMod m) := by
  rw [Hurwitz.intCast_eq]
  apply HurwitzMod.ext <;> simp [HurwitzMod.ofHurwitz, HurwitzMod.ofScalar]

lemma Hurwitz.ofHurwitz_natCast (m : ℕ) (c : ℕ) :
    HurwitzMod.ofHurwitz m (c : Hurwitz) = HurwitzMod.ofScalar (c : ZMod m) := by
  simpa using Hurwitz.ofHurwitz_intCast m (c : ℤ)

lemma HurwitzMod.ofScalar_mul_comm {m : ℕ} (s : ZMod m) (x : HurwitzMod m) :
    HurwitzMod.ofScalar s * x = x * HurwitzMod.ofScalar s := by
  rw [HurwitzMod.ofScalar_mul, HurwitzMod.mul_ofScalar]

lemma OrderKind.inR4_smulZ (k : OrderKind) (s : ZMod 4) {x : HurwitzMod 4}
    (hx : OrderKind.inR4 k x = true) : OrderKind.inR4 k (HurwitzMod.smulZ s x) = true := by
  cases k
  · simp only [OrderKind.inR4, decide_eq_true_eq] at hx ⊢
    exact ⟨by simp [HurwitzMod.smulZ, hx.1], by simp [HurwitzMod.smulZ, hx.2]⟩
  · simp only [OrderKind.inR4, decide_eq_true_eq] at hx ⊢
    exact ⟨by simp [HurwitzMod.smulZ, hx.1], by simp [HurwitzMod.smulZ, hx.2]⟩
  · simp only [OrderKind.inR4, decide_eq_true_eq] at hx ⊢
    exact ⟨by simp [HurwitzMod.smulZ, hx.1], by simp [HurwitzMod.smulZ, hx.2]⟩
  · simp only [OrderKind.inR4, decide_eq_true_eq] at hx ⊢
    exact ⟨by change s * x.c1 + s * x.c2 = 0; linear_combination s * hx.1,
      by simp [HurwitzMod.smulZ, hx.2]⟩

lemma OrderKind.inR4_ofScalar (k : OrderKind) (s : ZMod 4) :
    OrderKind.inR4 k (HurwitzMod.ofScalar s) = true := by
  have h := OrderKind.inR4_smulZ k s (OrderKind.inR4_one k)
  simpa [HurwitzMod.smulZ, HurwitzMod.ofScalar] using h

lemma OrderKind.inR4_sub (k : OrderKind) {x y : HurwitzMod 4}
    (hx : OrderKind.inR4 k x = true) (hy : OrderKind.inR4 k y = true) :
    OrderKind.inR4 k (x - y) = true := by
  rw [sub_eq_add_neg]; exact OrderKind.inR4_add k hx (OrderKind.inR4_neg k hy)

lemma OrderKind.inHom_one (k : OrderKind) (a : Fin (OrderKind.classNum k)) :
    OrderKind.inHom k a a 1 = true := by
  rw [OrderKind.inHom, map_one, mul_one, HurwitzMod.mul_invMod4 (OrderKind.rep4_isOddNorm k a)]
  exact OrderKind.inR4_one k

lemma OrderKind.inHom_mul (k : OrderKind) {a b c : Fin (OrderKind.classNum k)} {x y : Hurwitz}
    (hx : OrderKind.inHom k a b x = true) (hy : OrderKind.inHom k b c y = true) :
    OrderKind.inHom k a c (x * y) = true := by
  rw [OrderKind.inHom, map_mul]
  have hrew : OrderKind.rep4 k a * (HurwitzMod.ofHurwitz 4 x * HurwitzMod.ofHurwitz 4 y) *
      HurwitzMod.invMod4 (OrderKind.rep4 k c) =
      (OrderKind.rep4 k a * HurwitzMod.ofHurwitz 4 x * HurwitzMod.invMod4 (OrderKind.rep4 k b)) *
      (OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 y * HurwitzMod.invMod4 (OrderKind.rep4 k c)) := by
    simp only [mul_assoc]
    rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 k b)),
      HurwitzMod.invMod4_mul (OrderKind.rep4_isOddNorm k b), one_mul]
  rw [hrew]
  exact OrderKind.inR4_mul k hx hy

lemma OrderKind.inHom_add (k : OrderKind) {a b : Fin (OrderKind.classNum k)} {x y : Hurwitz}
    (hx : OrderKind.inHom k a b x = true) (hy : OrderKind.inHom k a b y = true) :
    OrderKind.inHom k a b (x + y) = true := by
  rw [OrderKind.inHom, map_add, mul_add, add_mul]
  exact OrderKind.inR4_add k hx hy

lemma OrderKind.inHom_neg (k : OrderKind) {a b : Fin (OrderKind.classNum k)} {x : Hurwitz}
    (hx : OrderKind.inHom k a b x = true) :
    OrderKind.inHom k a b (-x) = true := by
  rw [OrderKind.inHom, map_neg, mul_neg, neg_mul]
  exact OrderKind.inR4_neg k hx

lemma OrderKind.inHom_sub (k : OrderKind) {a b : Fin (OrderKind.classNum k)} {x y : Hurwitz}
    (hx : OrderKind.inHom k a b x = true) (hy : OrderKind.inHom k a b y = true) :
    OrderKind.inHom k a b (x - y) = true := by
  rw [sub_eq_add_neg]; exact OrderKind.inHom_add k hx (OrderKind.inHom_neg k hy)

lemma OrderKind.inHom_intCast (k : OrderKind) (a : Fin (OrderKind.classNum k)) (c : ℤ) :
    OrderKind.inHom k a a (c : Hurwitz) = true := by
  rw [OrderKind.inHom, Hurwitz.ofHurwitz_intCast, ← HurwitzMod.ofScalar_mul_comm,
    mul_assoc, HurwitzMod.mul_invMod4 (OrderKind.rep4_isOddNorm k a), mul_one]
  exact OrderKind.inR4_ofScalar k _

lemma OrderKind.inHom_intCast_mul (k : OrderKind) {a b : Fin (OrderKind.classNum k)}
    (c : ℤ) {x : Hurwitz} (hx : OrderKind.inHom k a b x = true) :
    OrderKind.inHom k a b ((c : Hurwitz) * x) = true :=
  OrderKind.inHom_mul k (OrderKind.inHom_intCast k a c) hx

lemma HurwitzMod.isOddNorm4_ofHurwitz_iff (x : Hurwitz) :
    HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 x) ↔ x.norm % 2 = 1 := by
  rw [HurwitzMod.IsOddNorm4, HurwitzMod.ofHurwitz_norm]
  have h4 : (((x.norm : ZMod 4).val : ℤ)) % 4 = x.norm % 4 := by
    have h1 := ZMod.val_intCast (n := 4) x.norm
    have h2 : (x.norm % 4).toNat = (x.norm % 4) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    omega
  omega

lemma HurwitzMod.isOddNorm8_ofHurwitz_iff (x : Hurwitz) :
    HurwitzMod.IsOddNorm8 (HurwitzMod.ofHurwitz 8 x) ↔ x.norm % 2 = 1 := by
  rw [HurwitzMod.isOddNorm8_iff_proj, HurwitzMod.proj8to4_ofHurwitz]
  exact HurwitzMod.isOddNorm4_ofHurwitz_iff x

lemma OrderKind.inHom_conj_of_odd_norm (k : OrderKind) {a b : Fin (OrderKind.classNum k)}
    {x : Hurwitz} (hodd : x.norm % 2 = 1) (hx : OrderKind.inHom k a b x = true) :
    OrderKind.inHom k b a x.conj = true := by
  have hx_odd : HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 x) :=
    (HurwitzMod.isOddNorm4_ofHurwitz_iff x).mpr hodd
  have ha_odd := OrderKind.rep4_isOddNorm k a
  have hb_odd := OrderKind.rep4_isOddNorm k b
  set t := OrderKind.rep4 k a * HurwitzMod.ofHurwitz 4 x * HurwitzMod.invMod4 (OrderKind.rep4 k b)
  have ht_odd : HurwitzMod.IsOddNorm4 t :=
    HurwitzMod.isOddNorm4_mul (HurwitzMod.isOddNorm4_mul ha_odd hx_odd) (HurwitzMod.isOddNorm4_invMod4 hb_odd)
  have ht_inv : HurwitzMod.invMod4 t =
      OrderKind.rep4 k b * HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 x) *
      HurwitzMod.invMod4 (OrderKind.rep4 k a) := by
    have hprod : (OrderKind.rep4 k b * HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 x) *
        HurwitzMod.invMod4 (OrderKind.rep4 k a)) * t = 1 := by
      simp only [t, mul_assoc]
      rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 k a)),
        HurwitzMod.invMod4_mul ha_odd, one_mul,
        ← mul_assoc (HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 x)),
        HurwitzMod.invMod4_mul hx_odd, one_mul,
        HurwitzMod.mul_invMod4 hb_odd]
    calc HurwitzMod.invMod4 t = 1 * HurwitzMod.invMod4 t := (one_mul _).symm
      _ = ((OrderKind.rep4 k b * HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 x) *
            HurwitzMod.invMod4 (OrderKind.rep4 k a)) * t) * HurwitzMod.invMod4 t := by rw [hprod]
      _ = _ := by rw [mul_assoc, HurwitzMod.mul_invMod4 ht_odd, mul_one]
  have hconj : HurwitzMod.ofHurwitz 4 x.conj =
      HurwitzMod.ofScalar (x.norm : ZMod 4) * HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 x) := by
    have hsq : (x.norm : ZMod 4) * (x.norm : ZMod 4) = 1 := by
      have hmod : x.norm % 4 = 1 ∨ x.norm % 4 = 3 := by omega
      rcases hmod with h1 | h3
      · rw [zmod4_of_int_mod4 h1]; decide
      · rw [zmod4_of_int_mod4 h3]; decide
    rw [HurwitzMod.invMod4, HurwitzMod.ofHurwitz_norm, HurwitzMod.ofHurwitz_conj,
      HurwitzMod.ofScalar_mul]
    apply HurwitzMod.ext <;> simp only [HurwitzMod.smulZ] <;> rw [← mul_assoc, hsq, one_mul]
  rw [OrderKind.inHom, hconj, ← mul_assoc, ← HurwitzMod.ofScalar_mul_comm, mul_assoc, mul_assoc,
    ← mul_assoc (OrderKind.rep4 k b), ← ht_inv, HurwitzMod.ofScalar_mul]
  exact OrderKind.inR4_smulZ k _ (OrderKind.inR4_invMod4 k hx)

/-- Conjugation by any odd-norm `g ∈ Hom_R(I_b, I_a)` preserves `inTarget8`. -/
lemma inTarget8_conj_of_inHom {k : OrderKind} {s : ZMod 8}
    {a b : Fin (OrderKind.classNum k)} {g α β : Hurwitz}
    (hodd : g.norm % 2 = 1) (hgom : OrderKind.inHom k b a g = true)
    (hcomm : g * α = β * g) :
    OrderKind.inTarget8 k s b (HurwitzMod.ofHurwitz 8 β) = true ↔
      OrderKind.inTarget8 k s a (HurwitzMod.ofHurwitz 8 α) = true := by
  have hg8_odd : HurwitzMod.IsOddNorm8 (HurwitzMod.ofHurwitz 8 g) :=
    (HurwitzMod.isOddNorm8_ofHurwitz_iff g).mpr hodd
  have ha8_odd := OrderKind.rep8_isOddNorm k a
  have hb8_odd := OrderKind.rep8_isOddNorm k b
  rw [OrderKind.inTarget8_iff_lift rfl, OrderKind.inTarget8_iff_lift rfl]
  let r8 : HurwitzMod 8 :=
    OrderKind.rep8 k a * HurwitzMod.invMod8 (HurwitzMod.ofHurwitz 8 g) *
      HurwitzMod.invMod8 (OrderKind.rep8 k b)
  have hr8_odd : HurwitzMod.IsOddNorm8 r8 :=
    HurwitzMod.isOddNorm8_mul
      (HurwitzMod.isOddNorm8_mul ha8_odd (HurwitzMod.isOddNorm8_invMod8 hg8_odd))
      (HurwitzMod.isOddNorm8_invMod8 hb8_odd)
  have hr8_in : OrderKind.inR8 k r8 = true := by
    rw [OrderKind.inR8]
    have hconj : OrderKind.inHom k a b g.conj = true :=
      OrderKind.inHom_conj_of_odd_norm k hodd hgom
    have hinv_eq : HurwitzMod.proj8to4 (HurwitzMod.invMod8 (HurwitzMod.ofHurwitz 8 g)) =
        HurwitzMod.ofScalar (g.norm : ZMod 4) * HurwitzMod.ofHurwitz 4 g.conj := by
      rw [HurwitzMod.proj8to4_invMod8, HurwitzMod.proj8to4_ofHurwitz, HurwitzMod.invMod4,
        HurwitzMod.ofHurwitz_norm, HurwitzMod.ofHurwitz_conj, HurwitzMod.ofScalar_mul]
    have hproj : HurwitzMod.proj8to4 r8 =
        OrderKind.rep4 k a * HurwitzMod.proj8to4 (HurwitzMod.invMod8 (HurwitzMod.ofHurwitz 8 g)) *
          HurwitzMod.invMod4 (OrderKind.rep4 k b) := by
      simp only [r8, map_mul, HurwitzMod.proj8to4_invMod8, OrderKind.rep4]
    rw [hproj, hinv_eq, ← mul_assoc, ← HurwitzMod.ofScalar_mul_comm, mul_assoc, mul_assoc,
      ← mul_assoc (OrderKind.rep4 k a), HurwitzMod.ofScalar_mul]
    exact OrderKind.inR4_smulZ k _ hconj
  have hβ8 : HurwitzMod.ofHurwitz 8 β =
      HurwitzMod.ofHurwitz 8 g * HurwitzMod.ofHurwitz 8 α *
        HurwitzMod.invMod8 (HurwitzMod.ofHurwitz 8 g) := by
    have hm := congrArg (HurwitzMod.ofHurwitz 8) hcomm
    rw [map_mul, map_mul] at hm
    calc HurwitzMod.ofHurwitz 8 β
        = HurwitzMod.ofHurwitz 8 β * (HurwitzMod.ofHurwitz 8 g *
            HurwitzMod.invMod8 (HurwitzMod.ofHurwitz 8 g)) := by
          rw [HurwitzMod.mul_invMod8 hg8_odd, mul_one]
      _ = (HurwitzMod.ofHurwitz 8 β * HurwitzMod.ofHurwitz 8 g) *
            HurwitzMod.invMod8 (HurwitzMod.ofHurwitz 8 g) := (mul_assoc _ _ _).symm
      _ = (HurwitzMod.ofHurwitz 8 g * HurwitzMod.ofHurwitz 8 α) *
            HurwitzMod.invMod8 (HurwitzMod.ofHurwitz 8 g) := by rw [← hm]
  have hr8_inv : HurwitzMod.invMod8 r8 =
      OrderKind.rep8 k b * HurwitzMod.ofHurwitz 8 g * HurwitzMod.invMod8 (OrderKind.rep8 k a) := by
    have hprod : (OrderKind.rep8 k b * HurwitzMod.ofHurwitz 8 g *
        HurwitzMod.invMod8 (OrderKind.rep8 k a)) * r8 = 1 := by
      simp only [r8, mul_assoc]
      rw [← mul_assoc (HurwitzMod.invMod8 (OrderKind.rep8 k a)),
        HurwitzMod.invMod8_mul ha8_odd, one_mul,
        ← mul_assoc (HurwitzMod.ofHurwitz 8 g),
        HurwitzMod.mul_invMod8 hg8_odd, one_mul,
        HurwitzMod.mul_invMod8 hb8_odd]
    calc HurwitzMod.invMod8 r8 = 1 * HurwitzMod.invMod8 r8 := (one_mul _).symm
      _ = ((OrderKind.rep8 k b * HurwitzMod.ofHurwitz 8 g *
            HurwitzMod.invMod8 (OrderKind.rep8 k a)) * r8) * HurwitzMod.invMod8 r8 := by rw [hprod]
      _ = _ := by rw [mul_assoc, HurwitzMod.mul_invMod8 hr8_odd, mul_one]
  have hrew : OrderKind.rep8 k b * HurwitzMod.ofHurwitz 8 β * HurwitzMod.invMod8 (OrderKind.rep8 k b) =
      HurwitzMod.invMod8 r8 *
        (OrderKind.rep8 k a * HurwitzMod.ofHurwitz 8 α * HurwitzMod.invMod8 (OrderKind.rep8 k a)) * r8 := by
    rw [hβ8, hr8_inv]
    simp only [r8, mul_assoc]
    rw [← mul_assoc (HurwitzMod.invMod8 (OrderKind.rep8 k a)),
      HurwitzMod.invMod8_mul ha8_odd, one_mul,
      ← mul_assoc (HurwitzMod.invMod8 (OrderKind.rep8 k a)),
      HurwitzMod.invMod8_mul ha8_odd, one_mul]
  rw [hrew]
  exact OrderKind.inOrb8_conj_r8 hr8_in hr8_odd

lemma trace_norm_eq_of_intertwine {g α β : Hurwitz} (hg : g ≠ 0) (hcomm : g * α = β * g) :
    β.trace = α.trace ∧ β.norm = α.norm := by
  have hg_norm : g.norm ≠ 0 := mt (Hurwitz.norm_eq_zero_iff g).mp hg
  have hnm : β.norm = α.norm := by
    have h1 := congrArg Hurwitz.norm hcomm
    rw [Hurwitz.norm_mul, Hurwitz.norm_mul, mul_comm β.norm g.norm] at h1
    exact (mul_left_cancel₀ hg_norm h1).symm
  have hsub : g * (α - 1) = (β - 1) * g := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hcomm]
  have hnm1 : (β - 1).norm = (α - 1).norm := by
    have h1 := congrArg Hurwitz.norm hsub
    rw [Hurwitz.norm_mul, Hurwitz.norm_mul, mul_comm (β - 1).norm g.norm] at h1
    exact (mul_left_cancel₀ hg_norm h1).symm
  have htr_id : ∀ x : Hurwitz, (x - 1).norm = x.norm - x.trace + 1 := fun x => by
    simp only [Hurwitz.norm, Hurwitz.trace, Hurwitz.sub_c0, Hurwitz.sub_c1, Hurwitz.sub_c2,
      Hurwitz.sub_c3, Hurwitz.one_c0, Hurwitz.one_c1, Hurwitz.one_c2, Hurwitz.one_c3]; ring
  rw [htr_id, htr_id, hnm] at hnm1
  exact ⟨by linarith, hnm⟩

lemma embSet_conj_of_inHom {k : OrderKind} {n : ℕ}
    {a b : Fin (OrderKind.classNum k)} {g α β : Hurwitz}
    (hodd : g.norm % 2 = 1) (hgom : OrderKind.inHom k b a g = true)
    (hcomm : g * α = β * g) (hα : α ∈ embSet k n a) :
    β ∈ embSet k n b := by
  have hg0 : g ≠ 0 := by intro h; rw [h, Hurwitz.norm_zero] at hodd; omega
  obtain ⟨htr, hnm⟩ := trace_norm_eq_of_intertwine hg0 hcomm
  have htarg := (inTarget8_conj_of_inHom (s := OrderKind.localParam k n) hodd hgom hcomm).mpr
  cases k
  · rcases hα with ⟨h1, h2, h3⟩
    exact ⟨htr.trans h1, by rw [hnm]; exact h2, htarg h3⟩
  · rcases hα with ⟨h1, h2, h3⟩
    exact ⟨htr.trans h1, hnm.trans h2, htarg h3⟩
  · rcases hα with ⟨h1, h2, h3⟩
    exact ⟨htr.trans h1, hnm.trans h2, htarg h3⟩
  · rcases hα with ⟨h1, h2, h3⟩
    exact ⟨htr.trans h1, hnm.trans h2, htarg h3⟩

lemma proj8to4_targ8_inR4 (k : OrderKind) (s : ZMod 8) :
    OrderKind.inR4 k (HurwitzMod.proj8to4 (OrderKind.targ8 k s)) = true := by
  cases k <;> revert s <;> decide

private lemma proj8to4_one_add_fourMul_eq_one (w : HurwitzMod 2) :
    HurwitzMod.proj8to4 (1 + OrderKind.fourMul w) = 1 := by
  rcases w with ⟨a0, a1, a2, a3⟩; revert a0 a1 a2 a3; decide

lemma embSet_proj4_eq_targ4 {k : OrderKind} {n : ℕ} {a : Fin (OrderKind.classNum k)}
    {α : Hurwitz} (hα : α ∈ embSet k n a) :
    OrderKind.rep4 k a * HurwitzMod.ofHurwitz 4 α * HurwitzMod.invMod4 (OrderKind.rep4 k a) =
      HurwitzMod.proj8to4 (OrderKind.targ8 k (OrderKind.localParam k n)) := by
  have htarg : OrderKind.inTarget8 k (OrderKind.localParam k n) a (HurwitzMod.ofHurwitz 8 α) = true := by
    cases k <;> exact hα.2.2
  rw [OrderKind.inTarget8_iff_lift rfl, OrderKind.inOrb8, decide_eq_true_eq, OrderKind.orb8List,
    List.mem_map] at htarg
  rcases htarg with ⟨w, _, hw⟩
  have hp := congrArg HurwitzMod.proj8to4 hw
  simp only [map_mul, HurwitzMod.proj8to4_invMod8, HurwitzMod.proj8to4_ofHurwitz,
    proj8to4_one_add_fourMul_eq_one, one_mul, mul_one] at hp
  exact hp.symm

lemma embSet_inHom_self {k : OrderKind} {n : ℕ} {a : Fin (OrderKind.classNum k)}
    {α : Hurwitz} (hα : α ∈ embSet k n a) :
    OrderKind.inHom k a a α = true := by
  rw [OrderKind.inHom, embSet_proj4_eq_targ4 hα]
  exact proj8to4_targ8_inR4 k _

lemma embSet_finite (k : OrderKind) (n : ℕ) (a : Fin (OrderKind.classNum k)) :
    (embSet k n a).Finite := by
  let B : ℤ := (n : ℤ) + 2
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (-B) B ×ˢ (Finset.Icc (-B) B ×ˢ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B))
  refine (box.image fun t => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : Hurwitz)).finite_toSet.subset ?_
  intro α hα
  have h4n : 4 * α.norm ≤ 4 * (n : ℤ) + 1 := by
    cases k <;> rcases hα with ⟨_, hnm, _⟩ <;> omega
  have h4 := Hurwitz.four_mul_norm α
  have hsq3 : α.c3 ^ 2 ≤ 4 * (n : ℤ) + 1 := by
    nlinarith [sq_nonneg (2 * α.c0 + α.c3), sq_nonneg (2 * α.c1 + α.c3), sq_nonneg (2 * α.c2 + α.c3)]
  have hsq0 : (2 * α.c0 + α.c3) ^ 2 ≤ 4 * (n : ℤ) + 1 := by
    nlinarith [sq_nonneg α.c3, sq_nonneg (2 * α.c1 + α.c3), sq_nonneg (2 * α.c2 + α.c3)]
  have hsq1 : (2 * α.c1 + α.c3) ^ 2 ≤ 4 * (n : ℤ) + 1 := by
    nlinarith [sq_nonneg α.c3, sq_nonneg (2 * α.c0 + α.c3), sq_nonneg (2 * α.c2 + α.c3)]
  have hsq2 : (2 * α.c2 + α.c3) ^ 2 ≤ 4 * (n : ℤ) + 1 := by
    nlinarith [sq_nonneg α.c3, sq_nonneg (2 * α.c0 + α.c3), sq_nonneg (2 * α.c1 + α.c3)]
  have hB3 : -B ≤ α.c3 ∧ α.c3 ≤ B := by
    have h1 : α.c3 ^ 2 ≤ B ^ 2 := by dsimp only [B]; nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hB0 : -B ≤ α.c0 ∧ α.c0 ≤ B := by
    have h1 : (2 * α.c0 + α.c3) ^ 2 ≤ B ^ 2 := by dsimp only [B]; nlinarith
    have h2 : -B ≤ 2 * α.c0 + α.c3 ∧ 2 * α.c0 + α.c3 ≤ B := ⟨by nlinarith, by nlinarith⟩
    omega
  have hB1 : -B ≤ α.c1 ∧ α.c1 ≤ B := by
    have h1 : (2 * α.c1 + α.c3) ^ 2 ≤ B ^ 2 := by dsimp only [B]; nlinarith
    have h2 : -B ≤ 2 * α.c1 + α.c3 ∧ 2 * α.c1 + α.c3 ≤ B := ⟨by nlinarith, by nlinarith⟩
    omega
  have hB2 : -B ≤ α.c2 ∧ α.c2 ≤ B := by
    have h1 : (2 * α.c2 + α.c3) ^ 2 ≤ B ^ 2 := by dsimp only [B]; nlinarith
    have h2 : -B ≤ 2 * α.c2 + α.c3 ∧ 2 * α.c2 + α.c3 ≤ B := ⟨by nlinarith, by nlinarith⟩
    omega
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(α.c0, α.c1, α.c2, α.c3), ?_, rfl⟩
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hB0, hB1, hB2, hB3⟩

lemma embSet_exists_basepoint {k : OrderKind} {n : ℕ} (hm : OrderMatches k n) :
    ∃ (a₀ : Fin (OrderKind.classNum k)) (α₀ : Hurwitz), α₀ ∈ embSet k n a₀ := by
  cases k
  · obtain ⟨a, α, h⟩ := exists_embSet_Rw_nonempty hm; exact ⟨a, α, h⟩
  · obtain ⟨a, α, h⟩ := exists_embSet_Ri_nonempty hm; exact ⟨a, α, h⟩
  · obtain ⟨a, α, h⟩ := exists_embSet_Rs2_nonempty hm; exact ⟨a, α, h⟩
  · obtain ⟨a, α, h⟩ := exists_embSet_Rs10_nonempty hm; exact ⟨a, α, h⟩

end OrderAlgebra

section QuadEmbedding

lemma embSet_trace_norm {k : OrderKind} {n : ℕ} {a : Fin (OrderKind.classNum k)}
    (hm : OrderMatches k n) {α : Hurwitz} (hα : α ∈ embSet k n a) :
    α.trace = quadB n ∧ α.norm = -quadA n := by
  cases k <;> simp only [OrderMatches] at hm
  · rcases hα with ⟨htr, h4n, _⟩
    simp only [quadA, quadB, hm, ↓reduceIte]
    exact ⟨htr, by omega⟩
  · rcases hα with ⟨htr, hnm, _⟩
    simp only [quadA, quadB, show n % 8 ≠ 3 by omega, ↓reduceIte]
    exact ⟨htr, by omega⟩
  · rcases hα with ⟨htr, hnm, _⟩
    simp only [quadA, quadB, show n % 8 ≠ 3 by omega, ↓reduceIte]
    exact ⟨htr, by omega⟩
  · rcases hα with ⟨htr, hnm, _⟩
    simp only [quadA, quadB, show n % 8 ≠ 3 by omega, ↓reduceIte]
    exact ⟨htr, by omega⟩

/-- Ring homomorphism `QuadRing n →+* Hurwitz` sending `r + s*ω ↦ r + s*α`. -/
def embedQuad (n : ℕ) (α : Hurwitz) (hα_tr : α.trace = quadB n) (hα_nm : α.norm = -quadA n) :
    QuadRing n →+* Hurwitz where
  toFun x := (x.re : Hurwitz) + (x.im : Hurwitz) * α
  map_one' := by
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; simp
  map_zero' := by
    rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; simp
  map_add' x y := by
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add, Int.cast_add, add_mul]
    abel
  map_mul' x y := by
    have hsq : α * α = (quadA n : Hurwitz) + (quadB n : Hurwitz) * α := by
      have hc := Hurwitz.charpoly α
      rw [sq, hα_tr, hα_nm, Int.cast_neg] at hc
      calc α * α = (α * α - (quadB n : Hurwitz) * α + -(quadA n : Hurwitz)) +
            ((quadA n : Hurwitz) + (quadB n : Hurwitz) * α) := by abel
        _ = (quadA n : Hurwitz) + (quadB n : Hurwitz) * α := by rw [hc, zero_add]
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    have hc1 := Hurwitz.intCast_mul_comm y.re α
    have hc2 := Hurwitz.intCast_mul_comm y.im α
    have h1 : ((x.re : Hurwitz) + (x.im : Hurwitz) * α) *
        ((y.re : Hurwitz) + (y.im : Hurwitz) * α) =
        (x.re : Hurwitz) * (y.re : Hurwitz) + (x.re : Hurwitz) * ((y.im : Hurwitz) * α) +
        (x.im : Hurwitz) * (α * (y.re : Hurwitz)) + (x.im : Hurwitz) * (α * (y.im : Hurwitz)) * α := by
      simp only [mul_add, add_mul, mul_assoc]
      abel
    rw [h1, ← hc1, ← hc2]
    have h2 : (x.im : Hurwitz) * ((y.im : Hurwitz) * α) * α =
        ((x.im : Hurwitz) * (y.im : Hurwitz)) * (α * α) := by simp only [mul_assoc]
    rw [h2, hsq, mul_add]
    have h3 : (quadA n : Hurwitz) * ((x.im : Hurwitz) * (y.im : Hurwitz)) =
        (x.im : Hurwitz) * (y.im : Hurwitz) * (quadA n : Hurwitz) := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, mul_comm (quadA n)]
    have h4 : (quadB n : Hurwitz) * ((x.im : Hurwitz) * (y.im : Hurwitz)) =
        (x.im : Hurwitz) * (y.im : Hurwitz) * (quadB n : Hurwitz) := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, mul_comm (quadB n)]
    simp only [add_mul, mul_assoc, h3, h4]
    abel

@[simp] lemma embedQuad_omega {n : ℕ} {α : Hurwitz} (hα_tr : α.trace = quadB n)
    (hα_nm : α.norm = -quadA n) :
    embedQuad n α hα_tr hα_nm QuadraticAlgebra.omega = α := by
  change ((0 : ℤ) : Hurwitz) + ((1 : ℤ) : Hurwitz) * α = α
  simp

lemma embedQuad_intCast {n : ℕ} {α : Hurwitz} (hα_tr : α.trace = quadB n)
    (hα_nm : α.norm = -quadA n) (c : ℤ) :
    embedQuad n α hα_tr hα_nm (c : QuadRing n) = (c : Hurwitz) :=
  map_intCast _ c

lemma embedQuad_star {n : ℕ} {α : Hurwitz} (hα_tr : α.trace = quadB n)
    (hα_nm : α.norm = -quadA n) (x : QuadRing n) :
    embedQuad n α hα_tr hα_nm (star x) = (embedQuad n α hα_tr hα_nm x).conj := by
  change ((x.re + quadB n * x.im : ℤ) : Hurwitz) + ((-x.im : ℤ) : Hurwitz) * α =
    Hurwitz.conj ((x.re : Hurwitz) + (x.im : Hurwitz) * α)
  rw [Hurwitz.conj_add, Hurwitz.conj_mul, Hurwitz.conj_intCast, Hurwitz.conj_intCast,
    ← Hurwitz.intCast_mul_comm]
  have hconj_α : α.conj = (quadB n : Hurwitz) - α := by
    have h := Hurwitz.add_conj α
    rw [hα_tr] at h
    calc α.conj = (α + α.conj) - α := by abel
      _ = (quadB n : Hurwitz) - α := by rw [h]
  rw [hconj_α, Int.cast_add, Int.cast_mul, Int.cast_neg, mul_sub, neg_mul]
  have hcb : (x.im : Hurwitz) * (quadB n : Hurwitz) = (quadB n : Hurwitz) * (x.im : Hurwitz) := by
    rw [← Int.cast_mul, ← Int.cast_mul, mul_comm]
  rw [hcb]; abel

lemma embedQuad_norm {n : ℕ} {α : Hurwitz} (hα_tr : α.trace = quadB n)
    (hα_nm : α.norm = -quadA n) (x : QuadRing n) :
    (embedQuad n α hα_tr hα_nm x).norm = x.norm := by
  have h1 : x * star x = (x.norm : QuadRing n) := by
    ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.re_intCast, quadRing_norm_eq, Int.cast_id]; ring
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.im_intCast]; ring
  have h2 := congrArg (embedQuad n α hα_tr hα_nm) h1
  rw [map_mul, embedQuad_star, Hurwitz.mul_conj, embedQuad_intCast] at h2
  have h3 := congrArg Hurwitz.c0 h2
  rwa [Hurwitz.intCast_c0, Hurwitz.intCast_c0] at h3

lemma embedQuad_injective {n : ℕ} [Fact (IsTunnellN n)] {α : Hurwitz}
    (hα_tr : α.trace = quadB n) (hα_nm : α.norm = -quadA n) :
    Function.Injective (embedQuad n α hα_tr hα_nm) := by
  intro x y hxy
  have h0 : embedQuad n α hα_tr hα_nm (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hn0 : (x - y).norm = 0 := by rw [← embedQuad_norm hα_tr hα_nm, h0, Hurwitz.norm_zero]
  exact sub_eq_zero.mp ((quadRing_norm_eq_zero_iff (x - y)).mp hn0)

lemma embedQuad_inHom {k : OrderKind} {n : ℕ} {a : Fin (OrderKind.classNum k)}
    (hm : OrderMatches k n) {α : Hurwitz} (hα : α ∈ embSet k n a) (x : QuadRing n) :
    OrderKind.inHom k a a (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2 x) =
      true := by
  change OrderKind.inHom k a a ((x.re : Hurwitz) + (x.im : Hurwitz) * α) = true
  exact OrderKind.inHom_add k (OrderKind.inHom_intCast k a x.re)
    (OrderKind.inHom_intCast_mul k x.im (embSet_inHom_self hα))

private lemma comm_cross_eqs {g α : Hurwitz} (hcomm : g * α = α * g) :
    (2 * g.c2 + g.c3) * α.c3 = g.c3 * (2 * α.c2 + α.c3) ∧
    g.c3 * (2 * α.c1 + α.c3) = (2 * g.c1 + g.c3) * α.c3 ∧
    (2 * g.c1 + g.c3) * (2 * α.c2 + α.c3) = (2 * g.c2 + g.c3) * (2 * α.c1 + α.c3) := by
  have hq := congrArg Hurwitz.toQuat hcomm
  rw [Hurwitz.toQuat_mul, Hurwitz.toQuat_mul] at hq
  have h1 := congrArg QuaternionAlgebra.imI hq
  have h2 := congrArg QuaternionAlgebra.imJ hq
  have h3 := congrArg QuaternionAlgebra.imK hq
  simp only [Hurwitz.toQuat, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · have : (((2 * g.c2 + g.c3) * α.c3 : ℤ) : ℚ) = ((g.c3 * (2 * α.c2 + α.c3) : ℤ) : ℚ) := by
      push_cast; linear_combination 2 * h1
    exact_mod_cast this
  · have : ((g.c3 * (2 * α.c1 + α.c3) : ℤ) : ℚ) = (((2 * g.c1 + g.c3) * α.c3 : ℤ) : ℚ) := by
      push_cast; linear_combination 2 * h2
    exact_mod_cast this
  · have : (((2 * g.c1 + g.c3) * (2 * α.c2 + α.c3) : ℤ) : ℚ) =
        (((2 * g.c2 + g.c3) * (2 * α.c1 + α.c3) : ℤ) : ℚ) := by
      push_cast; linear_combination 2 * h3
    exact_mod_cast this

private lemma comm_mem_range_pure {n : ℕ} (hsq : Squarefree n)
    (hn4 : n % 4 = 1 ∨ n % 4 = 2) {α g : Hurwitz}
    (hα_tr : α.trace = 0) (hα_nm : α.norm = (n : ℤ)) (hcomm : g * α = α * g)
    (htrB : α.trace = quadB n) (hnmA : α.norm = -quadA n) :
    ∃ x : QuadRing n, embedQuad n α htrB hnmA x = g := by
  obtain ⟨hc1, hc2, hc3⟩ := comm_cross_eqs hcomm
  have hd_even : α.c3 % 2 = 0 := by
    have : 2 * α.c0 + α.c3 = 0 := hα_tr; omega
  let b' : ℤ := α.c1 + α.c3 / 2
  let c' : ℤ := α.c2 + α.c3 / 2
  let d' : ℤ := α.c3 / 2
  have hb2 : 2 * α.c1 + α.c3 = 2 * b' := by dsimp only [b']; omega
  have hc2' : 2 * α.c2 + α.c3 = 2 * c' := by dsimp only [c']; omega
  have hd2 : α.c3 = 2 * d' := by dsimp only [d']; omega
  have hsum_sq : b' ^ 2 + c' ^ 2 + d' ^ 2 = (n : ℤ) := by
    have h4 := Hurwitz.four_mul_norm α
    have htr0 : 2 * α.c0 + α.c3 = 0 := hα_tr
    rw [hα_nm, htr0, hb2, hc2', hd2] at h4; linarith
  let t : ℤ := 2 * g.c0 + g.c3
  let x : ℤ := 2 * g.c1 + g.c3
  let y : ℤ := 2 * g.c2 + g.c3
  let z : ℤ := g.c3
  have hcr1 : y * d' = z * c' := by
    have : y * (2 * d') = z * (2 * c') := by rw [← hd2, ← hc2']; exact hc1
    linarith
  have hcr2 : z * b' = x * d' := by
    have : z * (2 * b') = x * (2 * d') := by rw [← hb2, ← hd2]; exact hc2
    linarith
  have hcr3 : x * c' = y * b' := by
    have : x * (2 * c') = y * (2 * b') := by rw [← hc2', ← hb2]; exact hc3
    linarith
  let S : ℤ := x * b' + y * c' + z * d'
  have hSb : b' * S = (n : ℤ) * x := by
    dsimp only [S]; rw [← hsum_sq]
    linear_combination -c' * hcr3 + d' * hcr2
  have hSc : c' * S = (n : ℤ) * y := by
    dsimp only [S]; rw [← hsum_sq]
    linear_combination b' * hcr3 - d' * hcr1
  have hSd : d' * S = (n : ℤ) * z := by
    dsimp only [S]; rw [← hsum_sq]
    linear_combination -b' * hcr2 + c' * hcr1
  have hn_dvd_S : (n : ℤ) ∣ S := by
    refine dvd_int_of_squarefree_forall_prime hsq fun p hp hpn => ?_
    by_contra hnot
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpb : (p : ℤ) ∣ b' := (hpZ.dvd_or_dvd (by rw [hSb]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _)).resolve_right hnot
    have hpc : (p : ℤ) ∣ c' := (hpZ.dvd_or_dvd (by rw [hSc]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _)).resolve_right hnot
    have hpd : (p : ℤ) ∣ d' := (hpZ.dvd_or_dvd (by rw [hSd]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _)).resolve_right hnot
    obtain ⟨ub, hub⟩ := hpb; obtain ⟨uc, huc⟩ := hpc; obtain ⟨ud, hud⟩ := hpd
    have hp2n : (p : ℤ) * (p : ℤ) ∣ (n : ℤ) :=
      ⟨ub ^ 2 + uc ^ 2 + ud ^ 2, by rw [← hsum_sq, hub, huc, hud]; ring⟩
    exact hp.not_isUnit (hsq p (Int.natCast_dvd_natCast.mp (by simpa using hp2n)))
  obtain ⟨u, hu⟩ := hn_dvd_S
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hx_eq : x = b' * u := mul_left_cancel₀ hn0 (by rw [← hSb, hu]; ring)
  have hy_eq : y = c' * u := mul_left_cancel₀ hn0 (by rw [← hSc, hu]; ring)
  have hz_eq : z = d' * u := mul_left_cancel₀ hn0 (by rw [← hSd, hu]; ring)
  have hsq_odd_mod4 : ∀ v : ℤ, v % 2 = 1 → v ^ 2 % 4 = 1 := fun v hv => by
    have hq : v = 2 * (v / 2) + 1 := by omega
    rw [hq]; ring_nf; omega
  have hsq_even_mod4 : ∀ v : ℤ, v % 2 = 0 → v ^ 2 % 4 = 0 := fun v hv => by
    have hq : v = 2 * (v / 2) := by omega
    rw [hq]; ring_nf; omega
  have hpar_even : b' % 2 = 0 ∨ c' % 2 = 0 ∨ d' % 2 = 0 := by
    by_contra hall; push Not at hall
    have := hsq_odd_mod4 b' (by omega); have := hsq_odd_mod4 c' (by omega); have := hsq_odd_mod4 d' (by omega)
    omega
  have hpar_odd : b' % 2 = 1 ∨ c' % 2 = 1 ∨ d' % 2 = 1 := by
    by_contra hall; push Not at hall
    have := hsq_even_mod4 b' (by omega); have := hsq_even_mod4 c' (by omega); have := hsq_even_mod4 d' (by omega)
    omega
  have htxyz : t % 2 = x % 2 ∧ t % 2 = y % 2 ∧ t % 2 = z % 2 := by dsimp only [t, x, y, z]; omega
  have ht_even : t % 2 = 0 := by
    rcases hpar_even with h | h | h
    · have : x % 2 = 0 := by rw [hx_eq, Int.mul_emod, h]; norm_num
      omega
    · have : y % 2 = 0 := by rw [hy_eq, Int.mul_emod, h]; norm_num
      omega
    · have : z % 2 = 0 := by rw [hz_eq, Int.mul_emod, h]; norm_num
      omega
  have hu_even : u % 2 = 0 := by
    rcases hpar_odd with h | h | h
    · have : (b' * u) % 2 = 0 := by rw [← hx_eq]; omega
      rw [Int.mul_emod, h] at this; omega
    · have : (c' * u) % 2 = 0 := by rw [← hy_eq]; omega
      rw [Int.mul_emod, h] at this; omega
    · have : (d' * u) % 2 = 0 := by rw [← hz_eq]; omega
      rw [Int.mul_emod, h] at this; omega
  refine ⟨⟨t / 2, u / 2⟩, ?_⟩
  change ((t / 2 : ℤ) : Hurwitz) + ((u / 2 : ℤ) : Hurwitz) * α = g
  apply Hurwitz.toQuat_injective
  rw [Hurwitz.toQuat_add, Hurwitz.toQuat_mul]
  have hcast : ∀ m : ℤ, Hurwitz.toQuat (m : Hurwitz) = ⟨(m : ℚ), 0, 0, 0⟩ := fun m => by
    rw [Hurwitz.intCast_eq]; ext <;> simp [Hurwitz.toQuat]
  rw [hcast, hcast]
  have ht2 : 2 * (t / 2) = t := by omega
  have hu2 : 2 * (u / 2) = u := by omega
  ext <;> simp only [Hurwitz.toQuat, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  · have h1 : (2 : ℚ) * ((t / 2 : ℤ) : ℚ) = (t : ℚ) := by exact_mod_cast ht2
    have h2 : (2 * α.c0 + α.c3 : ℚ) = 0 := by exact_mod_cast (show 2 * α.c0 + α.c3 = 0 from hα_tr)
    dsimp only [t] at h1 ⊢; push_cast at h1; rw [h2]; linarith
  · have h1 : (x : ℚ) = (b' : ℚ) * (u : ℚ) := by exact_mod_cast hx_eq
    have h2 : (2 : ℚ) * ((u / 2 : ℤ) : ℚ) = (u : ℚ) := by exact_mod_cast hu2
    have h3 : (2 * α.c1 + α.c3 : ℚ) = 2 * (b' : ℚ) := by exact_mod_cast hb2
    dsimp only [x] at h1; push_cast at h1 h3
    linear_combination -(1 / 2 : ℚ) * h1 + (b' : ℚ) / 2 * h2 + ((u / 2 : ℤ) : ℚ) / 2 * h3
  · have h1 : (y : ℚ) = (c' : ℚ) * (u : ℚ) := by exact_mod_cast hy_eq
    have h2 : (2 : ℚ) * ((u / 2 : ℤ) : ℚ) = (u : ℚ) := by exact_mod_cast hu2
    have h3 : (2 * α.c2 + α.c3 : ℚ) = 2 * (c' : ℚ) := by exact_mod_cast hc2'
    dsimp only [y] at h1; push_cast at h1 h3
    linear_combination -(1 / 2 : ℚ) * h1 + (c' : ℚ) / 2 * h2 + ((u / 2 : ℤ) : ℚ) / 2 * h3
  · have h1 : (z : ℚ) = (d' : ℚ) * (u : ℚ) := by exact_mod_cast hz_eq
    have h2 : (2 : ℚ) * ((u / 2 : ℤ) : ℚ) = (u : ℚ) := by exact_mod_cast hu2
    have h3 : (α.c3 : ℚ) = 2 * (d' : ℚ) := by exact_mod_cast hd2
    dsimp only [z] at h1
    linear_combination -(1 / 2 : ℚ) * h1 + (d' : ℚ) / 2 * h2 + ((u / 2 : ℤ) : ℚ) / 2 * h3

/-- Every Hurwitz quaternion commuting with `α ∈ embSet k n a` lies in `embedQuad (QuadRing n)`. -/
theorem comm_iff_mem_range_embedQuad {k : OrderKind} {n : ℕ}
    (hsq : Squarefree n) (hm : OrderMatches k n) {a : Fin (OrderKind.classNum k)}
    {α : Hurwitz} (hα : α ∈ embSet k n a) (g : Hurwitz) :
    g * α = α * g ↔
      ∃ x : QuadRing n,
        embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2 x = g := by
  have hα_tn := embSet_trace_norm hm hα
  constructor
  · intro hcomm
    cases k
    · -- Rw: n % 8 = 3
      obtain ⟨hcross1, hcross2, hcross3⟩ := comm_cross_eqs hcomm
      let b : ℤ := 2 * α.c1 + α.c3
      let c : ℤ := 2 * α.c2 + α.c3
      let d : ℤ := α.c3
      let t : ℤ := 2 * g.c0 + g.c3
      let x : ℤ := 2 * g.c1 + g.c3
      let y : ℤ := 2 * g.c2 + g.c3
      let z : ℤ := g.c3
      have hα_tr : 2 * α.c0 + α.c3 = 1 := hα.1
      have h4n : 4 * α.norm = (n : ℤ) + 1 := hα.2.1
      have hsum_sq : b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
        have h4 := Hurwitz.four_mul_norm α
        rw [hα_tr] at h4
        dsimp only [b, c, d]; linarith
      let S : ℤ := x * b + y * c + z * d
      have hSb : b * S = (n : ℤ) * x := by
        dsimp only [S, b, c, d, x, y, z]; rw [← hsum_sq]
        linear_combination -c * hcross3 + d * hcross2
      have hSc : c * S = (n : ℤ) * y := by
        dsimp only [S, b, c, d, x, y, z]; rw [← hsum_sq]
        linear_combination b * hcross3 - d * hcross1
      have hSd : d * S = (n : ℤ) * z := by
        dsimp only [S, b, c, d, x, y, z]; rw [← hsum_sq]
        linear_combination -b * hcross2 + c * hcross1
      have hn_dvd_S : (n : ℤ) ∣ S := by
        refine dvd_int_of_squarefree_forall_prime hsq fun p hp hpn => ?_
        by_contra hnot
        have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        have hpb : (p : ℤ) ∣ b := (hpZ.dvd_or_dvd (by rw [hSb]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _)).resolve_right hnot
        have hpc : (p : ℤ) ∣ c := (hpZ.dvd_or_dvd (by rw [hSc]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _)).resolve_right hnot
        have hpd : (p : ℤ) ∣ d := (hpZ.dvd_or_dvd (by rw [hSd]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _)).resolve_right hnot
        obtain ⟨ub, hub⟩ := hpb; obtain ⟨uc, huc⟩ := hpc; obtain ⟨ud, hud⟩ := hpd
        have hp2n : (p : ℤ) * (p : ℤ) ∣ (n : ℤ) :=
          ⟨ub ^ 2 + uc ^ 2 + ud ^ 2, by rw [← hsum_sq, hub, huc, hud]; ring⟩
        exact hp.not_isUnit (hsq p (Int.natCast_dvd_natCast.mp (by simpa using hp2n)))
      obtain ⟨u, hu⟩ := hn_dvd_S
      have hn0 : (n : ℤ) ≠ 0 := by have : n % 8 = 3 := hm; omega
      have hx_eq : x = b * u := mul_left_cancel₀ hn0 (by rw [← hSb, hu]; ring)
      have hy_eq : y = c * u := mul_left_cancel₀ hn0 (by rw [← hSc, hu]; ring)
      have hz_eq : z = d * u := mul_left_cancel₀ hn0 (by rw [← hSd, hu]; ring)
      have hd_odd : d % 2 = 1 := by dsimp only [d]; omega
      have htu : (t - u) % 2 = 0 := by
        have hzt : z % 2 = t % 2 := by dsimp only [z, t]; omega
        have hdu : (d * u) % 2 = u % 2 := by rw [Int.mul_emod, hd_odd, one_mul, Int.emod_emod]
        rw [hz_eq] at hzt; omega
      refine ⟨⟨(t - u) / 2, u⟩, ?_⟩
      change (((t - u) / 2 : ℤ) : Hurwitz) + (u : Hurwitz) * α = g
      apply Hurwitz.toQuat_injective
      rw [Hurwitz.toQuat_add, Hurwitz.toQuat_mul]
      have hcast : ∀ m : ℤ, Hurwitz.toQuat (m : Hurwitz) = ⟨(m : ℚ), 0, 0, 0⟩ := fun m => by
        rw [Hurwitz.intCast_eq]; ext <;> simp [Hurwitz.toQuat]
      rw [hcast, hcast]
      have htu2 : 2 * ((t - u) / 2) = t - u := by omega
      ext <;> simp only [Hurwitz.toQuat, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul]
      · have h1 : (2 : ℚ) * (((t - u) / 2 : ℤ) : ℚ) = (t : ℚ) - (u : ℚ) := by exact_mod_cast htu2
        have h2 : (2 * α.c0 + α.c3 : ℚ) = 1 := by exact_mod_cast hα_tr
        dsimp only [t] at h1 ⊢; push_cast at h1; rw [h2]; linarith
      · have h1 : (x : ℚ) = (b : ℚ) * (u : ℚ) := by exact_mod_cast hx_eq
        dsimp only [x, b] at h1; push_cast at h1; linear_combination -(1 / 2 : ℚ) * h1
      · have h1 : (y : ℚ) = (c : ℚ) * (u : ℚ) := by exact_mod_cast hy_eq
        dsimp only [y, c] at h1; push_cast at h1; linear_combination -(1 / 2 : ℚ) * h1
      · have h1 : (z : ℚ) = (d : ℚ) * (u : ℚ) := by exact_mod_cast hz_eq
        dsimp only [z, d] at h1; linear_combination -(1 / 2 : ℚ) * h1
    · exact comm_mem_range_pure hsq (Or.inl (by simp only [OrderMatches] at hm; omega)) hα.1 hα.2.1 hcomm hα_tn.1 hα_tn.2
    · exact comm_mem_range_pure hsq (Or.inr (by simp only [OrderMatches] at hm; omega)) hα.1 hα.2.1 hcomm hα_tn.1 hα_tn.2
    · exact comm_mem_range_pure hsq (Or.inr (by simp only [OrderMatches] at hm; omega)) hα.1 hα.2.1 hcomm hα_tn.1 hα_tn.2
  · rintro ⟨x, rfl⟩
    calc embedQuad n α hα_tn.1 hα_tn.2 x * α
        = embedQuad n α hα_tn.1 hα_tn.2 x * embedQuad n α hα_tn.1 hα_tn.2 QuadraticAlgebra.omega := by
          rw [embedQuad_omega]
      _ = embedQuad n α hα_tn.1 hα_tn.2 (x * QuadraticAlgebra.omega) := (map_mul _ _ _).symm
      _ = embedQuad n α hα_tn.1 hα_tn.2 (QuadraticAlgebra.omega * x) := by rw [mul_comm]
      _ = α * embedQuad n α hα_tn.1 hα_tn.2 x := by rw [map_mul, embedQuad_omega]

end QuadEmbedding

section LeftHurwitzIdeal

/-- The left Hurwitz ideal `ℋ * φ(𝔞)` generated by the image of an ideal `𝔞` of `QuadRing n`. -/
def hurwitzLeftIdeal {n : ℕ} (φ : QuadRing n →+* Hurwitz) (𝔞 : Ideal (QuadRing n)) :
    AddSubgroup Hurwitz :=
  { add_mem' := by
      rintro _ _ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
      refine ⟨l₁ ++ l₂, fun p hp => ?_, by simp⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h₁ p hp1
      · exact h₂ p hp2
    carrier := { z | ∃ l : List (Hurwitz × QuadRing n),
      (∀ p ∈ l, p.2 ∈ 𝔞) ∧ z = (l.map fun p => p.1 * φ p.2).sum }
    zero_mem' := ⟨[], by simp, by simp⟩
    neg_mem' := by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨l.map (fun p => (-p.1, p.2)), fun p hp => ?_, ?_⟩
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hl q hq
      · induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, neg_add, neg_mul]
          rw [← ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))] }

lemma hurwitzLeftIdeal_mem_of_mem {n : ℕ} (φ : QuadRing n →+* Hurwitz)
    (𝔞 : Ideal (QuadRing n)) {x : QuadRing n} (hx : x ∈ 𝔞) :
    φ x ∈ hurwitzLeftIdeal φ 𝔞 :=
  ⟨[(1, x)], by simpa using hx, by simp⟩

lemma hurwitzLeftIdeal_left_mul {n : ℕ} (φ : QuadRing n →+* Hurwitz)
    (𝔞 : Ideal (QuadRing n)) (a : Hurwitz) {z : Hurwitz} (hz : z ∈ hurwitzLeftIdeal φ 𝔞) :
    a * z ∈ hurwitzLeftIdeal φ 𝔞 := by
  rcases hz with ⟨l, hl, rfl⟩
  refine ⟨l.map (fun p => (a * p.1, p.2)), fun p hp => ?_, ?_⟩
  · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hl q hq
  · induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc]
      rw [← ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]

lemma hurwitzLeftIdeal_right_mul {n : ℕ} (φ : QuadRing n →+* Hurwitz)
    (𝔞 : Ideal (QuadRing n)) {z : Hurwitz} (hz : z ∈ hurwitzLeftIdeal φ 𝔞) (y : QuadRing n) :
    z * φ y ∈ hurwitzLeftIdeal φ 𝔞 := by
  rcases hz with ⟨l, hl, rfl⟩
  refine ⟨l.map (fun p => (p.1, p.2 * y)), fun p hp => ?_, ?_⟩
  · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact 𝔞.mul_mem_right y (hl q hq)
  · induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, mul_assoc, map_mul]
      rw [← ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]

lemma ideal_mul_mem_exists_list {R : Type*} [CommRing R] {I J : Ideal R} {z : R}
    (hz : z ∈ I * J) :
    ∃ l : List (R × R), (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ J) ∧ z = (l.map fun p => p.1 * p.2).sum := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    exact ⟨[(a, b)], by simpa using ⟨ha, hb⟩, by simp⟩
  · rintro x y ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁ ++ l₂, fun p hp => ?_, by simp⟩
    rcases List.mem_append.mp hp with h | h
    · exact h₁ p h
    · exact h₂ p h

private lemma mem_starIdeal_iff {n : ℕ} {I : Ideal (QuadRing n)} {y : QuadRing n} :
    y ∈ starIdeal I ↔ star y ∈ I := by
  constructor
  · intro hy
    have h1 : star y ∈ starIdeal (starIdeal I) := Ideal.mem_map_of_mem _ hy
    rwa [starIdeal_starIdeal] at h1
  · intro hsy
    have h1 : star (star y) ∈ starIdeal I := Ideal.mem_map_of_mem _ hsy
    rwa [star_star] at h1

/-- Every nonzero ideal `𝔞` of `QuadRing n` generates a principal left Hurwitz ideal `ℋ * g₀`
whose generator has exact norm `g₀.norm = Ideal.absNorm 𝔞`. -/
theorem exists_ideal_gen_norm_eq {n : ℕ} [Fact (IsTunnellN n)]
    {φ : QuadRing n →+* Hurwitz} (hstar : ∀ x, φ (star x) = (φ x).conj)
    {𝔞 : Ideal (QuadRing n)} (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ g₀ : Hurwitz,
      (∀ z : Hurwitz, z ∈ hurwitzLeftIdeal φ 𝔞 ↔ ∃ h : Hurwitz, z = h * g₀) ∧
      g₀.norm = (Ideal.absNorm 𝔞 : ℤ) := by
  obtain ⟨g₀, hg₀⟩ := Hurwitz.exists_left_ideal_gen (hurwitzLeftIdeal φ 𝔞)
    (fun a _ hx => hurwitzLeftIdeal_left_mul φ 𝔞 a hx)
  refine ⟨g₀, hg₀, ?_⟩
  set m : ℕ := Ideal.absNorm 𝔞
  have hmul_st : 𝔞 * starIdeal 𝔞 = Ideal.span ({(m : QuadRing n)} : Set (QuadRing n)) :=
    mul_starIdeal 𝔞 h𝔞
  have hdvd1 : g₀.norm ∣ (m : ℤ) := by
    have hm_mem : (m : QuadRing n) ∈ 𝔞 * starIdeal 𝔞 := by
      rw [hmul_st]; exact Ideal.subset_span rfl
    obtain ⟨l, hl, hml⟩ := ideal_mul_mem_exists_list hm_mem
    have hterm : ∀ p ∈ l, ∃ c : Hurwitz, φ (p.1 * p.2) = (g₀.norm : Hurwitz) * c := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hl p hp
      have hp2' : star p.2 ∈ 𝔞 := mem_starIdeal_iff.mp hp2
      obtain ⟨h1, hh1⟩ := (hg₀ (φ p.1)).mp (hurwitzLeftIdeal_mem_of_mem φ 𝔞 hp1)
      obtain ⟨h2, hh2⟩ := (hg₀ (φ (star p.2))).mp (hurwitzLeftIdeal_mem_of_mem φ 𝔞 hp2')
      have hφ2 : φ p.2 = g₀.conj * h2.conj := by
        have := congrArg Hurwitz.conj hh2
        rw [← hstar, star_star, Hurwitz.conj_mul] at this
        exact this
      refine ⟨h1 * h2.conj, ?_⟩
      rw [map_mul, hh1, hφ2]
      calc (h1 * g₀) * (g₀.conj * h2.conj)
          = h1 * (g₀ * g₀.conj) * h2.conj := by simp only [mul_assoc]
        _ = h1 * (g₀.norm : Hurwitz) * h2.conj := by rw [Hurwitz.mul_conj]
        _ = (g₀.norm : Hurwitz) * (h1 * h2.conj) := by
            rw [← Hurwitz.intCast_mul_comm g₀.norm h1, mul_assoc]
    have hsum_dvd : ∀ s : List (QuadRing n × QuadRing n),
        (∀ p ∈ s, ∃ c : Hurwitz, φ (p.1 * p.2) = (g₀.norm : Hurwitz) * c) →
        ∃ C : Hurwitz, φ ((s.map fun p => p.1 * p.2).sum) = (g₀.norm : Hurwitz) * C := by
      intro s
      induction s with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons hd tl ih =>
        intro hs
        obtain ⟨c1, hc1⟩ := hs hd (List.mem_cons_self ..)
        obtain ⟨c2, hc2⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
        refine ⟨c1 + c2, ?_⟩
        simp only [List.map_cons, List.sum_cons, map_add, hc1, hc2, mul_add]
    obtain ⟨C, hC⟩ := hsum_dvd l hterm
    rw [← hml, map_natCast] at hC
    have h0 := congrArg Hurwitz.c0 hC
    rw [Hurwitz.natCast_eq, Hurwitz.intCast_eq] at h0
    simp only [Hurwitz.mul_c0, zero_mul, sub_zero, add_zero] at h0
    exact ⟨C.c0, h0⟩
  have hdvd2 : (m : ℤ) ∣ g₀.norm := by
    have hg₀_mem : g₀ ∈ hurwitzLeftIdeal φ 𝔞 := (hg₀ g₀).mpr ⟨1, (one_mul g₀).symm⟩
    rcases hg₀_mem with ⟨l, hl, hgl⟩
    have hpair : ∀ p ∈ l, ∀ q ∈ l,
        ∃ c : Hurwitz, (p.1 * φ p.2) * (q.1 * φ q.2).conj = ((m : ℤ) : Hurwitz) * c := by
      intro p hp q hq
      have hmem : p.2 * star q.2 ∈ Ideal.span ({(m : QuadRing n)} : Set (QuadRing n)) := by
        rw [← hmul_st]
        exact Ideal.mul_mem_mul (hl p hp) (mem_starIdeal_iff.mpr (by rw [star_star]; exact hl q hq))
      rcases Ideal.mem_span_singleton.mp hmem with ⟨w, hw⟩
      refine ⟨p.1 * φ w * q.1.conj, ?_⟩
      calc (p.1 * φ p.2) * (q.1 * φ q.2).conj
          = p.1 * (φ p.2 * (φ q.2).conj) * q.1.conj := by rw [Hurwitz.conj_mul]; simp only [mul_assoc]
        _ = p.1 * φ (p.2 * star q.2) * q.1.conj := by rw [← hstar, ← map_mul]
        _ = p.1 * (((m : ℤ) : Hurwitz) * φ w) * q.1.conj := by
            rw [hw, map_mul, map_natCast, Int.cast_natCast]
        _ = ((m : ℤ) : Hurwitz) * (p.1 * φ w * q.1.conj) := by
            rw [← mul_assoc p.1, ← Hurwitz.intCast_mul_comm (m : ℤ) p.1]; simp only [mul_assoc]
    have hinner : ∀ p ∈ l, ∀ s : List (Hurwitz × QuadRing n), (∀ q ∈ s, q ∈ l) →
        ∃ c : Hurwitz, (p.1 * φ p.2) * ((s.map fun q => q.1 * φ q.2).sum).conj =
          ((m : ℤ) : Hurwitz) * c := by
      intro p hp s
      induction s with
      | nil => intro _; exact ⟨0, by simp [Hurwitz.conj_zero]⟩
      | cons hd tl ih =>
        intro hs
        obtain ⟨c1, hc1⟩ := hpair p hp hd (hs hd (List.mem_cons_self ..))
        obtain ⟨c2, hc2⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
        refine ⟨c1 + c2, ?_⟩
        simp only [List.map_cons, List.sum_cons, Hurwitz.conj_add, mul_add, hc1, hc2]
    have houter : ∀ s : List (Hurwitz × QuadRing n), (∀ p ∈ s, p ∈ l) →
        ∃ c : Hurwitz, (s.map fun p => p.1 * φ p.2).sum * g₀.conj = ((m : ℤ) : Hurwitz) * c := by
      intro s
      induction s with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons hd tl ih =>
        intro hs
        obtain ⟨c1, hc1⟩ := hinner hd (hs hd (List.mem_cons_self ..)) l (fun _ h => h)
        obtain ⟨c2, hc2⟩ := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
        refine ⟨c1 + c2, ?_⟩
        rw [List.map_cons, List.sum_cons, add_mul, hc2, hgl, hc1, mul_add]
    obtain ⟨C, hC⟩ := houter l (fun _ h => h)
    rw [← hgl, Hurwitz.mul_conj] at hC
    have h0 := congrArg Hurwitz.c0 hC
    rw [Hurwitz.intCast_eq g₀.norm, Hurwitz.intCast_eq (m : ℤ)] at h0
    simp only [Hurwitz.mul_c0, zero_mul, sub_zero, add_zero] at h0
    exact ⟨C.c0, h0⟩
  exact Int.dvd_antisymm (Hurwitz.norm_nonneg g₀) (Int.natCast_nonneg m) hdvd1 hdvd2

/-- Aligned left-ideal generator for an odd-norm ideal `𝔞` acting on `(a, α)`. -/
theorem exists_aligned_ideal_gen {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a : Fin (OrderKind.classNum k)} {α : Hurwitz} (hα : α ∈ embSet k n a)
    {𝔞 : Ideal (QuadRing n)} (hodd : Odd (Ideal.absNorm 𝔞)) :
    ∃ (b : Fin (OrderKind.classNum k)) (g β : Hurwitz),
      (∀ z : Hurwitz, z ∈ hurwitzLeftIdeal
          (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2) 𝔞 ↔
        ∃ h : Hurwitz, z = h * g) ∧
      g.norm = (Ideal.absNorm 𝔞 : ℤ) ∧
      OrderKind.inHom k b a g = true ∧
      g * α = β * g ∧
      β ∈ embSet k n b := by
  have h𝔞 : 𝔞 ≠ ⊥ := by
    intro h0; rw [h0, Ideal.absNorm_bot] at hodd; exact Nat.not_odd_zero hodd
  let φ := embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
  obtain ⟨g₀, hg₀, hg₀_norm⟩ := exists_ideal_gen_norm_eq (embedQuad_star _ _) h𝔞
  have hg₀_odd : g₀.norm % 2 = 1 := by
    rw [hg₀_norm]; have := Nat.odd_iff.mp hodd; omega
  have hg₀_odd4 : HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 g₀) :=
    (HurwitzMod.isOddNorm4_ofHurwitz_iff g₀).mpr hg₀_odd
  let x4 : HurwitzMod 4 :=
    OrderKind.rep4 k a * HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 g₀)
  have hx4_odd : HurwitzMod.IsOddNorm4 x4 :=
    HurwitzMod.isOddNorm4_mul (OrderKind.rep4_isOddNorm k a) (HurwitzMod.isOddNorm4_invMod4 hg₀_odd4)
  obtain ⟨b, hxb, _⟩ := OrderKind.existsUnique_doubleCoset k hx4_odd
  simp only [OrderKind.doubleCoset, Finset.mem_image, Finset.mem_product] at hxb
  rcases hxb with ⟨⟨r, u⟩, ⟨hr, hu⟩, hru⟩
  have hr' := (OrderKind.mem_RuFinset_iff k r).mp hr
  have hu_norm : u.norm = 1 := (Hurwitz.mem_unitsFinset_iff u).mp hu
  have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hu_norm]; rfl
  let g := u * g₀
  have hg_gen : ∀ z : Hurwitz, z ∈ hurwitzLeftIdeal φ 𝔞 ↔ ∃ h : Hurwitz, z = h * g := by
    intro z; rw [hg₀]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h * u.conj, by simp only [g, mul_assoc]; rw [← mul_assoc u.conj, hu_inv, one_mul]⟩
    · rintro ⟨h, rfl⟩; exact ⟨h * u, by simp only [g, mul_assoc]⟩
  have hg_norm : g.norm = (Ideal.absNorm 𝔞 : ℤ) := by
    simp only [g, Hurwitz.norm_mul, hu_norm, one_mul, hg₀_norm]
  have hg_inHom : OrderKind.inHom k b a g = true := by
    rw [OrderKind.inHom]
    have hstep : r * (OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 g *
        HurwitzMod.invMod4 (OrderKind.rep4 k a)) = 1 := by
      simp only [g, map_mul]
      calc r * (OrderKind.rep4 k b * (HurwitzMod.ofHurwitz 4 u * HurwitzMod.ofHurwitz 4 g₀) *
              HurwitzMod.invMod4 (OrderKind.rep4 k a))
          = (r * OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 u) *
              HurwitzMod.ofHurwitz 4 g₀ * HurwitzMod.invMod4 (OrderKind.rep4 k a) := by simp [mul_assoc]
        _ = x4 * HurwitzMod.ofHurwitz 4 g₀ * HurwitzMod.invMod4 (OrderKind.rep4 k a) := by rw [hru]
        _ = OrderKind.rep4 k a * (HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 g₀) *
              HurwitzMod.ofHurwitz 4 g₀) * HurwitzMod.invMod4 (OrderKind.rep4 k a) := by
            simp only [x4, mul_assoc]
        _ = 1 := by rw [HurwitzMod.invMod4_mul hg₀_odd4, mul_one,
            HurwitzMod.mul_invMod4 (OrderKind.rep4_isOddNorm k a)]
    have heq : OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 g *
        HurwitzMod.invMod4 (OrderKind.rep4 k a) = HurwitzMod.invMod4 r := by
      calc OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 g * HurwitzMod.invMod4 (OrderKind.rep4 k a)
          = (HurwitzMod.invMod4 r * r) * (OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 g *
              HurwitzMod.invMod4 (OrderKind.rep4 k a)) := by rw [HurwitzMod.invMod4_mul hr'.2, one_mul]
        _ = HurwitzMod.invMod4 r * 1 := by rw [mul_assoc, hstep]
        _ = HurwitzMod.invMod4 r := mul_one _
    rw [heq]
    exact OrderKind.inR4_invMod4 k hr'.1
  have hg_mem : g ∈ hurwitzLeftIdeal φ 𝔞 := (hg_gen g).mpr ⟨1, (one_mul g).symm⟩
  have hgα_mem : g * α ∈ hurwitzLeftIdeal φ 𝔞 := by
    have h1 := hurwitzLeftIdeal_right_mul φ 𝔞 hg_mem QuadraticAlgebra.omega
    rwa [show φ QuadraticAlgebra.omega = α from embedQuad_omega _ _] at h1
  obtain ⟨β, hβ_eq⟩ := (hg_gen (g * α)).mp hgα_mem
  have hg_odd : g.norm % 2 = 1 := by rw [hg_norm, ← hg₀_norm]; exact hg₀_odd
  exact ⟨b, g, β, hg_gen, hg_norm, hg_inHom, hβ_eq, embSet_conj_of_inHom hg_odd hg_inHom hβ_eq hα⟩

lemma aligned_ideal_gen_unique {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n) {a b₁ b₂ : Fin (OrderKind.classNum k)}
    {α g₁ g₂ β₁ β₂ : Hurwitz} (hα : α ∈ embSet k n a)
    {𝔞 : Ideal (QuadRing n)} (hodd : Odd (Ideal.absNorm 𝔞))
    (hg₁_gen : ∀ z, z ∈ hurwitzLeftIdeal
        (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2) 𝔞 ↔ ∃ h, z = h * g₁)
    (hg₂_gen : ∀ z, z ∈ hurwitzLeftIdeal
        (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2) 𝔞 ↔ ∃ h, z = h * g₂)
    (hg₁_norm : g₁.norm = (Ideal.absNorm 𝔞 : ℤ))
    (hg₂_norm : g₂.norm = (Ideal.absNorm 𝔞 : ℤ))
    (h1_hom : OrderKind.inHom k b₁ a g₁ = true) (h2_hom : OrderKind.inHom k b₂ a g₂ = true)
    (h1_comm : g₁ * α = β₁ * g₁) (h2_comm : g₂ * α = β₂ * g₂) :
    b₁ = b₂ ∧ ∃ u : Hurwitz, u.norm = 1 ∧ OrderKind.inHom k b₁ b₁ u = true ∧
      g₂ = u * g₁ ∧ u * β₁ = β₂ * u := by
  have hg₂_mem : g₂ ∈ hurwitzLeftIdeal
      (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2) 𝔞 :=
    (hg₂_gen g₂).mpr ⟨1, (one_mul g₂).symm⟩
  obtain ⟨u, hu_eq⟩ := (hg₁_gen g₂).mp hg₂_mem
  have hm_pos : (0 : ℤ) < (Ideal.absNorm 𝔞 : ℤ) := by
    have : Ideal.absNorm 𝔞 ≠ 0 := fun h => Nat.not_odd_zero (h ▸ hodd)
    omega
  have hu_norm : u.norm = 1 := by
    have h1 := congrArg Hurwitz.norm hu_eq
    rw [Hurwitz.norm_mul, hg₁_norm, hg₂_norm] at h1
    nlinarith
  have hg₁_odd : g₁.norm % 2 = 1 := by rw [hg₁_norm]; have := Nat.odd_iff.mp hodd; omega
  have hg₁_odd4 : HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 g₁) :=
    (HurwitzMod.isOddNorm4_ofHurwitz_iff g₁).mpr hg₁_odd
  let x4 : HurwitzMod 4 := OrderKind.rep4 k a * HurwitzMod.invMod4 (HurwitzMod.ofHurwitz 4 g₁)
  have hx4_odd : HurwitzMod.IsOddNorm4 x4 :=
    HurwitzMod.isOddNorm4_mul (OrderKind.rep4_isOddNorm k a) (HurwitzMod.isOddNorm4_invMod4 hg₁_odd4)
  have hmem_dc : ∀ (b : Fin (OrderKind.classNum k)) (v : Hurwitz),
      v.norm = 1 → OrderKind.inHom k b a (v * g₁) = true → x4 ∈ OrderKind.doubleCoset k b := by
    intro b v hv_norm hvhom
    set r0 := OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 (v * g₁) * HurwitzMod.invMod4 (OrderKind.rep4 k a)
    have hv_odd4 : HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 v) := by
      rw [HurwitzMod.isOddNorm4_ofHurwitz_iff, hv_norm]; norm_num
    have hr0_odd : HurwitzMod.IsOddNorm4 r0 :=
      HurwitzMod.isOddNorm4_mul
        (HurwitzMod.isOddNorm4_mul (OrderKind.rep4_isOddNorm k b)
          (by rw [map_mul]; exact HurwitzMod.isOddNorm4_mul hv_odd4 hg₁_odd4))
        (HurwitzMod.isOddNorm4_invMod4 (OrderKind.rep4_isOddNorm k a))
    simp only [OrderKind.doubleCoset, Finset.mem_image, Finset.mem_product]
    refine ⟨(HurwitzMod.invMod4 r0, v),
      ⟨(OrderKind.mem_RuFinset_iff k _).mpr ⟨OrderKind.inR4_invMod4 k hvhom,
        HurwitzMod.isOddNorm4_invMod4 hr0_odd⟩,
      (Hurwitz.mem_unitsFinset_iff v).mpr hv_norm⟩, ?_⟩
    have hmul : r0 * x4 = OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 v := by
      simp only [r0, x4, map_mul, mul_assoc]
      rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 k a)),
        HurwitzMod.invMod4_mul (OrderKind.rep4_isOddNorm k a), one_mul,
        HurwitzMod.mul_invMod4 hg₁_odd4, mul_one]
    calc HurwitzMod.invMod4 r0 * OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 v
        = HurwitzMod.invMod4 r0 * (OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 v) := mul_assoc _ _ _
      _ = HurwitzMod.invMod4 r0 * (r0 * x4) := by rw [hmul]
      _ = x4 := by rw [← mul_assoc, HurwitzMod.invMod4_mul hr0_odd, one_mul]
  have hb1 : x4 ∈ OrderKind.doubleCoset k b₁ :=
    hmem_dc b₁ 1 Hurwitz.norm_one (by simpa using h1_hom)
  have hb2 : x4 ∈ OrderKind.doubleCoset k b₂ :=
    hmem_dc b₂ u hu_norm (hu_eq ▸ h2_hom)
  obtain ⟨b₀, _, huniq⟩ := OrderKind.existsUnique_doubleCoset k hx4_odd
  have hb_eq : b₁ = b₂ := (huniq b₁ hb1).trans (huniq b₂ hb2).symm
  subst hb_eq
  have hu_hom : OrderKind.inHom k b₁ b₁ u = true := by
    have h1 : OrderKind.inHom k b₁ b₁ (g₂ * g₁.conj) = true :=
      OrderKind.inHom_mul k h2_hom (OrderKind.inHom_conj_of_odd_norm k hg₁_odd h1_hom)
    have h2 : g₂ * g₁.conj = (g₁.norm : Hurwitz) * u := by
      rw [hu_eq, mul_assoc, Hurwitz.mul_conj, Hurwitz.intCast_mul_comm]
    rw [h2] at h1
    have h3 := OrderKind.inHom_intCast_mul k g₁.norm h1
    have hsq : ((g₁.norm * g₁.norm : ℤ) : ZMod 4) = 1 := by
      have : g₁.norm % 4 = 1 ∨ g₁.norm % 4 = 3 := by omega
      rcases this with h | h
      · rw [Int.cast_mul, zmod4_of_int_mod4 h]; decide
      · rw [Int.cast_mul, zmod4_of_int_mod4 h]; decide
    rw [OrderKind.inHom] at h3 ⊢
    have hrew : HurwitzMod.ofHurwitz 4 ((g₁.norm : Hurwitz) * ((g₁.norm : Hurwitz) * u)) =
        HurwitzMod.ofHurwitz 4 u := by
      rw [← mul_assoc, ← Int.cast_mul, map_mul, Hurwitz.ofHurwitz_intCast, hsq]
      rw [HurwitzMod.ofScalar_mul]; apply HurwitzMod.ext <;> simp [HurwitzMod.smulZ]
    rwa [hrew] at h3
  have hg₁_ne : g₁ ≠ 0 := by intro h; rw [h, Hurwitz.norm_zero] at hg₁_norm; omega
  have hcomm_u : u * β₁ = β₂ * u := by
    have h1 : (u * β₁) * g₁ = (β₂ * u) * g₁ := by
      calc (u * β₁) * g₁ = u * (β₁ * g₁) := mul_assoc _ _ _
        _ = u * (g₁ * α) := by rw [← h1_comm]
        _ = g₂ * α := by rw [← mul_assoc, hu_eq]
        _ = β₂ * g₂ := h2_comm
        _ = (β₂ * u) * g₁ := by rw [hu_eq, mul_assoc]
    have h2 : (u * β₁ - β₂ * u) * g₁ = 0 := by rw [sub_mul, h1, sub_self]
    exact sub_eq_zero.mp ((Hurwitz.mul_eq_zero_iff _ _).mp h2 |>.resolve_right hg₁_ne)
  exact ⟨rfl, u, hu_norm, hu_hom, hu_eq, hcomm_u⟩

end LeftHurwitzIdeal

end Conjectures.MathEncyclopedia.TunnellConverseOdd
