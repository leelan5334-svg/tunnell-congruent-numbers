import Conjectures.MathEncyclopedia.TunnellConverseOdd.HurwitzOrders

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
# Tunnell Ternary Representation Counts and Brandt Quadratic Identities

We establish the elementary bijections between Tunnell's ternary quadratic forms and oriented
Hurwitz embeddings `embSet k n a`, prove the `C_3 × {±1}^3` symmetry averaging identities on
`(ZMod 8)^3`, and deduce the exact Brandt-to-Tunnell quadratic identities for all four orders
`Rw, Ri, Rs2, Rs10`.
-/

/-- Tunnell ternary representation set for odd `n`. -/
def tunnellOddSet (n : ℕ) (t : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 2 * x ^ 2 + 1 * y ^ 2 + t * z ^ 2}

/-- Tunnell ternary representation set for even `n`. -/
def tunnellEvenSet (n : ℕ) (t : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + t * z ^ 2}

/-- Signed Tunnell difference `2 * T_odd(n, 32) - T_odd(n, 8)`. -/
noncomputable def tunnellOddDiff (n : ℕ) : ℤ :=
  2 * ((tunnellOddSet n 32).ncard : ℤ) - ((tunnellOddSet n 8).ncard : ℤ)

/-- Signed Tunnell difference `2 * T_even(n, 64) - T_even(n, 16)`. -/
noncomputable def tunnellEvenDiff (n : ℕ) : ℤ :=
  2 * ((tunnellEvenSet n 64).ncard : ℤ) - ((tunnellEvenSet n 16).ncard : ℤ)

/-- Finite `Finset` of all three-square triples `b^2 + c^2 + d^2 = n`. -/
def sq3Finset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ
    (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ))

lemma mem_sq3Finset_iff (n : ℕ) (t : ℤ × ℤ × ℤ) :
    t ∈ sq3Finset n ↔ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) := by
  simp only [sq3Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have bnd : ∀ u : ℤ, u ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ u ∧ u ≤ (n : ℤ) := fun u hu => by
    have s1 := sq_nonneg (u - 1)
    have s2 := sq_nonneg (u + 1)
    constructor <;> nlinarith
  exact ⟨bnd t.1 (by nlinarith [sq_nonneg t.2.1, sq_nonneg t.2.2]),
    bnd t.2.1 (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.2]),
    bnd t.2.2 (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1])⟩

private lemma ncard_image_finset_of_injOn {α β : Type*} [DecidableEq β]
    {F : Finset α} {f : α → β} (hinj : Set.InjOn f (F : Set α)) :
    (f '' (F : Set α)).ncard = F.card := by
  rw [← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

instance (k : OrderKind) : NeZero (OrderKind.classNum k) :=
  ⟨by cases k <;> decide⟩

/-- Oriented Hurwitz embeddings of `𝒪_K` into class `a` of order `k`. -/
def embSet : (k : OrderKind) → ℕ → Fin (OrderKind.classNum k) → Set Hurwitz
  | .Rw, n, a => {α : Hurwitz | α.trace = 1 ∧ 4 * α.norm = (n : ℤ) + 1 ∧
      OrderKind.inTarget8 .Rw (OrderKind.localParam .Rw n) a (HurwitzMod.ofHurwitz 8 α) = true}
  | .Ri, n, a => {α : Hurwitz | α.trace = 0 ∧ α.norm = (n : ℤ) ∧
      OrderKind.inTarget8 .Ri (OrderKind.localParam .Ri n) a (HurwitzMod.ofHurwitz 8 α) = true}
  | .Rs2, n, a => {α : Hurwitz | α.trace = 0 ∧ α.norm = (n : ℤ) ∧
      OrderKind.inTarget8 .Rs2 (OrderKind.localParam .Rs2 n) a (HurwitzMod.ofHurwitz 8 α) = true}
  | .Rs10, n, a => {α : Hurwitz | α.trace = 0 ∧ α.norm = (n : ℤ) ∧
      OrderKind.inTarget8 .Rs10 (OrderKind.localParam .Rs10 n) a (HurwitzMod.ofHurwitz 8 α) = true}

lemma embSet_Rw_equiv_sq3 {n : ℕ} (_hn : n % 8 = 3) (a : Fin (OrderKind.classNum .Rw)) :
    (embSet .Rw n a).ncard =
      ((sq3Finset n).filter (fun t =>
        t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 ∧
        OrderKind.inTarget8 .Rw (OrderKind.localParam .Rw n) a
          (HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd t.1 t.2.1 t.2.2)) = true)).card := by
  set F := (sq3Finset n).filter (fun t =>
    t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 ∧
    OrderKind.inTarget8 .Rw (OrderKind.localParam .Rw n) a
      (HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd t.1 t.2.1 t.2.2)) = true)
  have hImg : embSet .Rw n a = (fun t : ℤ × ℤ × ℤ => Hurwitz.ofHalfOdd t.1 t.2.1 t.2.2) '' (F : Set _) := by
    ext α
    simp only [embSet, Set.mem_image, Finset.mem_coe, F, Finset.mem_filter, mem_sq3Finset_iff]
    change (α.trace = 1 ∧ 4 * α.norm = (n : ℤ) + 1 ∧
      OrderKind.inTarget8 .Rw (OrderKind.localParam .Rw n) a (HurwitzMod.ofHurwitz 8 α) = true) ↔ _
    constructor
    · rintro ⟨htr, h4n, htarg⟩
      have htr' : 2 * α.c0 + α.c3 = 1 := htr
      have hc3 : α.c3 % 2 = 1 := by omega
      have heq : Hurwitz.ofHalfOdd (2 * α.c1 + α.c3) (2 * α.c2 + α.c3) α.c3 = α := by
        apply Hurwitz.ext <;> simp only [Hurwitz.ofHalfOdd, Hurwitz.ofHalfOdd4] <;> omega
      refine ⟨(2 * α.c1 + α.c3, 2 * α.c2 + α.c3, α.c3), ⟨?_, ?_, ?_, hc3, ?_⟩, heq⟩
      · have h4 := Hurwitz.four_mul_norm α
        rw [htr'] at h4
        dsimp only; linarith
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; rw [heq]; exact htarg
    · rintro ⟨⟨b, c, d⟩, ⟨hsum, hb, hc, hd, htarg⟩, rfl⟩
      dsimp only at hsum hb hc hd htarg ⊢
      refine ⟨Hurwitz.trace_ofHalfOdd hd, ?_, htarg⟩
      rw [Hurwitz.four_mul_norm_ofHalfOdd hb hc hd]
      linarith
  have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => Hurwitz.ofHalfOdd t.1 t.2.1 t.2.2) (F : Set _) := by
    intro ⟨b1, c1, d1⟩ h1 ⟨b2, c2, d2⟩ h2 heq
    simp only [Finset.mem_coe, F, Finset.mem_filter] at h1 h2
    have e1 := congrArg Hurwitz.c1 heq
    have e2 := congrArg Hurwitz.c2 heq
    have e3 := congrArg Hurwitz.c3 heq
    simp only [Hurwitz.ofHalfOdd, Hurwitz.ofHalfOdd4] at e1 e2 e3
    have hb1 : b1 % 2 = 1 := h1.2.1
    have hc1 : c1 % 2 = 1 := h1.2.2.1
    have hd1 : d1 % 2 = 1 := h1.2.2.2.1
    have hb2 : b2 % 2 = 1 := h2.2.1
    have hc2 : c2 % 2 = 1 := h2.2.2.1
    have hd2 : d2 % 2 = 1 := h2.2.2.2.1
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, e3⟩
  rw [hImg, ncard_image_finset_of_injOn hinj]

lemma embSet_pure_equiv_sq3 {k : OrderKind} (hk : k ≠ .Rw) (n : ℕ) (a : Fin (OrderKind.classNum k)) :
    (embSet k n a).ncard =
      ((sq3Finset n).filter (fun t =>
        OrderKind.inTarget8 k (OrderKind.localParam k n) a
          (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)).card := by
  set F := (sq3Finset n).filter (fun t =>
    OrderKind.inTarget8 k (OrderKind.localParam k n) a
      (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)
  have hImg : embSet k n a = (fun t : ℤ × ℤ × ℤ => Hurwitz.ofPureInt t.1 t.2.1 t.2.2) '' (F : Set _) := by
    ext α
    have hemb : α ∈ embSet k n a ↔ α.trace = 0 ∧ α.norm = (n : ℤ) ∧
        OrderKind.inTarget8 k (OrderKind.localParam k n) a (HurwitzMod.ofHurwitz 8 α) = true := by
      cases k with
      | Rw => exact absurd rfl hk
      | Ri => rfl
      | Rs2 => rfl
      | Rs10 => rfl
    rw [hemb]
    simp only [Set.mem_image, Finset.mem_coe, F, Finset.mem_filter, mem_sq3Finset_iff]
    constructor
    · rintro ⟨htr, hnorm, htarg⟩
      have htr' : 2 * α.c0 + α.c3 = 0 := htr
      have hc3 : α.c3 % 2 = 0 := by omega
      let b := α.c1 + α.c3 / 2
      let c := α.c2 + α.c3 / 2
      let d := α.c3 / 2
      have hα : Hurwitz.ofPureInt b c d = α := by
        apply Hurwitz.ext <;> simp only [Hurwitz.ofPureInt, Hurwitz.ofLipschitz, b, c, d] <;> omega
      refine ⟨(b, c, d), ⟨?_, by dsimp only; rw [hα]; exact htarg⟩, hα⟩
      have := Hurwitz.norm_ofPureInt b c d
      rw [hα, hnorm] at this
      exact this.symm
    · rintro ⟨⟨b, c, d⟩, ⟨hsum, htarg⟩, rfl⟩
      dsimp only at hsum htarg ⊢
      exact ⟨Hurwitz.trace_ofPureInt b c d, by rw [Hurwitz.norm_ofPureInt, hsum], htarg⟩
  have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => Hurwitz.ofPureInt t.1 t.2.1 t.2.2) (F : Set _) := by
    intro ⟨b1, c1, d1⟩ _ ⟨b2, c2, d2⟩ _ heq
    have e1 := congrArg Hurwitz.c1 heq
    have e2 := congrArg Hurwitz.c2 heq
    have e3 := congrArg Hurwitz.c3 heq
    simp only [Hurwitz.ofPureInt, Hurwitz.ofLipschitz] at e1 e2 e3
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  rw [hImg, ncard_image_finset_of_injOn hinj]

/-! ### `C_3 × {±1}^3` Symmetry Averaging on `(ZMod 8)^3` -/

/-- Apply cyclic permutation `p : Fin 3` and sign tuple `s ∈ {±1}^3` to a triple in `ℤ^3`. -/
private def symActZ (p : Fin 3) (s : ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match p.val with
  | 0 => (s.1 * t.1, s.2.1 * t.2.1, s.2.2 * t.2.2)
  | 1 => (s.1 * t.2.1, s.2.1 * t.2.2, s.2.2 * t.1)
  | _ => (s.1 * t.2.2, s.2.1 * t.1, s.2.2 * t.2.1)

private def symActZInv (p : Fin 3) (s : ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match p.val with
  | 0 => (s.1 * t.1, s.2.1 * t.2.1, s.2.2 * t.2.2)
  | 1 => (s.2.2 * t.2.2, s.1 * t.1, s.2.1 * t.2.1)
  | _ => (s.2.1 * t.2.1, s.2.2 * t.2.2, s.1 * t.1)

private def signs8List : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
   (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]

private def sym24Mod8 (t : ZMod 8 × ZMod 8 × ZMod 8) : List (ZMod 8 × ZMod 8 × ZMod 8) :=
  ([(t.1, t.2.1, t.2.2), (t.2.1, t.2.2, t.1), (t.2.2, t.1, t.2.1)] :
    List (ZMod 8 × ZMod 8 × ZMod 8)).flatMap fun u =>
  ([(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
    (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)] :
    List (ZMod 8 × ZMod 8 × ZMod 8)).map fun s => (s.1 * u.1, s.2.1 * u.2.1, s.2.2 * u.2.2)

private lemma sum_sq3_eq_of_sym24 {n : ℕ} (w1 w2 : ZMod 8 × ZMod 8 × ZMod 8 → ℤ)
    (havg : ∀ t ∈ sq3Finset n,
      ((sym24Mod8 ((t.1 : ZMod 8), (t.2.1 : ZMod 8), (t.2.2 : ZMod 8))).map w1).sum =
      ((sym24Mod8 ((t.1 : ZMod 8), (t.2.1 : ZMod 8), (t.2.2 : ZMod 8))).map w2).sum) :
    ∑ t ∈ sq3Finset n, w1 ((t.1 : ZMod 8), (t.2.1 : ZMod 8), (t.2.2 : ZMod 8)) =
    ∑ t ∈ sq3Finset n, w2 ((t.1 : ZMod 8), (t.2.1 : ZMod 8), (t.2.2 : ZMod 8)) := by
  have hbij : ∀ (w : ZMod 8 × ZMod 8 × ZMod 8 → ℤ) (p : Fin 3) (s : ℤ × ℤ × ℤ),
      s ∈ signs8List →
      ∑ t ∈ sq3Finset n, w ((symActZ p s t).1, (symActZ p s t).2.1, (symActZ p s t).2.2) =
      ∑ t ∈ sq3Finset n, w (t.1, t.2.1, t.2.2) := by
    intro w p s hs
    have hs1 : s.1 ^ 2 = 1 ∧ s.2.1 ^ 2 = 1 ∧ s.2.2 ^ 2 = 1 := by
      simp only [signs8List, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hsmul : ∀ (e a : ℤ), e ^ 2 = 1 → e * (e * a) = a := fun e a he => by
      calc e * (e * a) = e ^ 2 * a := by ring
        _ = a := by rw [he, one_mul]
    have hsq : ∀ t : ℤ × ℤ × ℤ,
        (symActZ p s t).1 ^ 2 + (symActZ p s t).2.1 ^ 2 + (symActZ p s t).2.2 ^ 2 =
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 := by
      intro ⟨a, b, c⟩
      fin_cases p <;>
        (simp only [symActZ]; rw [mul_pow, mul_pow, mul_pow, hs1.1, hs1.2.1, hs1.2.2]; ring)
    have hrl : ∀ t : ℤ × ℤ × ℤ, symActZ p s (symActZInv p s t) = t := by
      intro ⟨a, b, c⟩
      fin_cases p <;>
        (dsimp only [symActZ, symActZInv]; simp only [Prod.mk.injEq];
         exact ⟨hsmul _ _ hs1.1, hsmul _ _ hs1.2.1, hsmul _ _ hs1.2.2⟩)
    have hlr : ∀ t : ℤ × ℤ × ℤ, symActZInv p s (symActZ p s t) = t := by
      intro ⟨a, b, c⟩
      fin_cases p
      · dsimp only [symActZ, symActZInv]; simp only [Prod.mk.injEq]
        exact ⟨hsmul _ _ hs1.1, hsmul _ _ hs1.2.1, hsmul _ _ hs1.2.2⟩
      · dsimp only [symActZ, symActZInv]; simp only [Prod.mk.injEq]
        exact ⟨hsmul _ _ hs1.2.2, hsmul _ _ hs1.1, hsmul _ _ hs1.2.1⟩
      · dsimp only [symActZ, symActZInv]; simp only [Prod.mk.injEq]
        exact ⟨hsmul _ _ hs1.2.1, hsmul _ _ hs1.2.2, hsmul _ _ hs1.1⟩
    refine Finset.sum_bij (fun t _ => symActZ p s t) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht; rw [mem_sq3Finset_iff] at ht ⊢; rw [hsq]; exact ht
    · intro t1 _ t2 _ h; rw [← hlr t1, ← hlr t2, h]
    · intro u hu; refine ⟨symActZInv p s u, ?_, hrl u⟩
      rw [mem_sq3Finset_iff] at hu ⊢; rw [← hsq (symActZInv p s u), hrl]; exact hu
  let allPairs : List (Fin 3 × (ℤ × ℤ × ℤ)) :=
    ([(0 : Fin 3), 1, 2]).flatMap fun p => signs8List.map fun s => (p, s)
  have h24 : ∀ w : ZMod 8 × ZMod 8 × ZMod 8 → ℤ,
      24 * ∑ t ∈ sq3Finset n, w (t.1, t.2.1, t.2.2) =
      ∑ t ∈ sq3Finset n, ((sym24Mod8 (t.1, t.2.1, t.2.2)).map w).sum := by
    intro w
    have hstep : ∀ t : ℤ × ℤ × ℤ,
        ((sym24Mod8 (t.1, t.2.1, t.2.2)).map w).sum =
        (allPairs.map (fun ps =>
          w ((symActZ ps.1 ps.2 t).1, (symActZ ps.1 ps.2 t).2.1, (symActZ ps.1 ps.2 t).2.2))).sum := by
      intro ⟨a, b, c⟩
      simp [sym24Mod8, allPairs, signs8List, symActZ]
    simp_rw [hstep]
    have hswap : ∀ L : List (Fin 3 × (ℤ × ℤ × ℤ)),
        (∀ ps ∈ L, ps.2 ∈ signs8List) →
        ∑ t ∈ sq3Finset n, (L.map (fun ps =>
          w ((symActZ ps.1 ps.2 t).1, (symActZ ps.1 ps.2 t).2.1, (symActZ ps.1 ps.2 t).2.2))).sum =
        (L.length : ℤ) * ∑ t ∈ sq3Finset n, w (t.1, t.2.1, t.2.2) := by
      intro L hL
      induction L with
      | nil => simp
      | cons ps rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        rw [hbij w ps.1 ps.2 (hL ps (List.mem_cons_self ..)),
          ih (fun q hq => hL q (List.mem_cons_of_mem ps hq))]
        ring
    rw [hswap allPairs]
    · have hlen : (allPairs.length : ℤ) = 24 := by rfl
      rw [hlen]
    · intro ps hps
      simp only [allPairs, List.mem_flatMap, List.mem_map] at hps
      rcases hps with ⟨_, _, s, hs, rfl⟩
      exact hs
  have heq24 : 24 * ∑ t ∈ sq3Finset n, w1 (t.1, t.2.1, t.2.2) =
      24 * ∑ t ∈ sq3Finset n, w2 (t.1, t.2.1, t.2.2) := by
    rw [h24 w1, h24 w2]
    exact Finset.sum_congr rfl havg
  omega

private lemma dvd4_iff_zmod8 (u v : ℤ) :
    ((u : ZMod 8) = (v : ZMod 8) ∨ (u : ZMod 8) - (v : ZMod 8) = 4) ↔ 4 ∣ (u - v) := by
  constructor
  · intro h
    have hsub : ((u - v : ℤ) : ZMod 8) = 0 ∨ ((u - v : ℤ) : ZMod 8) = 4 := by
      push_cast; rcases h with h | h
      · left; exact sub_eq_zero.mpr h
      · right; exact h
    rcases hsub with h0 | h4
    · rcases Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff (u - v) 0 8).mp (by simpa using h0)) with ⟨k, hk⟩
      exact ⟨-2 * k, by omega⟩
    · rcases Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff (u - v) 4 8).mp (by simpa using h4)) with ⟨k, hk⟩
      exact ⟨1 - 2 * k, by omega⟩
  · rintro ⟨k, hk⟩
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · left; rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; exact ⟨-(k / 2), by omega⟩
    · right
      have : ((u - v : ℤ) : ZMod 8) = ((4 : ℤ) : ZMod 8) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; exact ⟨-((k - 1) / 2), by omega⟩
      simpa using this

private lemma dvd8_iff_zmod8 (u v : ℤ) : (u : ZMod 8) = (v : ZMod 8) ↔ 8 ∣ (u - v) := by
  constructor
  · intro h
    rcases Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff u v 8).mp h) with ⟨k, hk⟩
    exact ⟨-k, by omega⟩
  · rintro ⟨k, hk⟩
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨-k, by omega⟩

/-- Elementary bijection relating `tunnellOddDiff n` to a mod-8 weight on `sq3Finset n` (`n ≡ 3 mod 8`). -/
lemma tunnellOddDiff_eq_sum_sq3_mod8_3 {n : ℕ} (_hn : n % 8 = 3) :
    tunnellOddDiff n =
      ∑ t ∈ sq3Finset n,
        if (t.1 : ZMod 8) = (t.2.1 : ZMod 8) then (1 : ℤ)
        else if (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4 then (-1 : ℤ) else 0 := by
  let S32 := (sq3Finset n).filter (fun t => (t.1 : ZMod 8) = (t.2.1 : ZMod 8))
  let S8 := (sq3Finset n).filter (fun t =>
    (t.1 : ZMod 8) = (t.2.1 : ZMod 8) ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4)
  have hcard32 : (tunnellOddSet n 32).ncard = S32.card := by
    have hImg : tunnellOddSet n 32 =
        (fun t : ℤ × ℤ × ℤ => ((t.1 + t.2.1) / 2, t.2.2, (t.1 - t.2.1) / 8)) '' (S32 : Set _) := by
      ext ⟨x, y, z⟩
      simp only [Set.mem_image, Finset.mem_coe, S32, Finset.mem_filter, mem_sq3Finset_iff,
        dvd8_iff_zmod8]
      change ((n : ℤ) = 2 * x ^ 2 + 1 * y ^ 2 + 32 * z ^ 2) ↔ _
      constructor
      · intro h
        refine ⟨(x + 4 * z, x - 4 * z, y), ⟨by dsimp only; linarith, ⟨z, by dsimp only; ring⟩⟩, ?_⟩
        simp only [Prod.mk.injEq]; exact ⟨by omega, trivial, by omega⟩
      · rintro ⟨⟨b, c, d⟩, ⟨hsum, ⟨k, hk⟩⟩, heq⟩
        dsimp only at hsum hk
        have hx : x = (b + c) / 2 := (congrArg Prod.fst heq).symm
        have hy : y = d := (congrArg (fun p => p.2.1) heq).symm
        have hz : z = (b - c) / 8 := (congrArg (fun p => p.2.2) heq).symm
        have hb : b = x + 4 * z := by omega
        have hc : c = x - 4 * z := by omega
        rw [hb, hc, ← hy] at hsum
        linarith
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => ((t.1 + t.2.1) / 2, t.2.2, (t.1 - t.2.1) / 8))
        (S32 : Set _) := by
      intro ⟨b1, c1, d1⟩ h1 ⟨b2, c2, d2⟩ h2 heq
      simp only [Finset.mem_coe, S32, Finset.mem_filter, dvd8_iff_zmod8] at h1 h2
      rcases h1.2 with ⟨k1, hk1⟩; rcases h2.2 with ⟨k2, hk2⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg (fun p => p.2.1) heq
      have e3 := congrArg (fun p => p.2.2) heq
      dsimp only at e1 e2 e3
      simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, e2⟩
    rw [hImg, ncard_image_finset_of_injOn hinj]
  have hcard8 : (tunnellOddSet n 8).ncard = S8.card := by
    have hImg : tunnellOddSet n 8 =
        (fun t : ℤ × ℤ × ℤ => ((t.1 + t.2.1) / 2, t.2.2, (t.1 - t.2.1) / 4)) '' (S8 : Set _) := by
      ext ⟨x, y, z⟩
      simp only [Set.mem_image, Finset.mem_coe, S8, Finset.mem_filter, mem_sq3Finset_iff,
        dvd4_iff_zmod8]
      change ((n : ℤ) = 2 * x ^ 2 + 1 * y ^ 2 + 8 * z ^ 2) ↔ _
      constructor
      · intro h
        refine ⟨(x + 2 * z, x - 2 * z, y), ⟨by dsimp only; linarith, ⟨z, by dsimp only; ring⟩⟩, ?_⟩
        simp only [Prod.mk.injEq]; exact ⟨by omega, trivial, by omega⟩
      · rintro ⟨⟨b, c, d⟩, ⟨hsum, ⟨k, hk⟩⟩, heq⟩
        dsimp only at hsum hk
        have hx : x = (b + c) / 2 := (congrArg Prod.fst heq).symm
        have hy : y = d := (congrArg (fun p => p.2.1) heq).symm
        have hz : z = (b - c) / 4 := (congrArg (fun p => p.2.2) heq).symm
        have hb : b = x + 2 * z := by omega
        have hc : c = x - 2 * z := by omega
        rw [hb, hc, ← hy] at hsum
        linarith
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => ((t.1 + t.2.1) / 2, t.2.2, (t.1 - t.2.1) / 4))
        (S8 : Set _) := by
      intro ⟨b1, c1, d1⟩ h1 ⟨b2, c2, d2⟩ h2 heq
      simp only [Finset.mem_coe, S8, Finset.mem_filter, dvd4_iff_zmod8] at h1 h2
      rcases h1.2 with ⟨k1, hk1⟩; rcases h2.2 with ⟨k2, hk2⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg (fun p => p.2.1) heq
      have e3 := congrArg (fun p => p.2.2) heq
      dsimp only at e1 e2 e3
      simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, e2⟩
    rw [hImg, ncard_image_finset_of_injOn hinj]
  rw [tunnellOddDiff, hcard32, hcard8]
  have hS32_sum : (S32.card : ℤ) =
      ∑ t ∈ sq3Finset n, if (t.1 : ZMod 8) = (t.2.1 : ZMod 8) then (1 : ℤ) else 0 := by simp [S32]
  have hS8_sum : (S8.card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if (t.1 : ZMod 8) = (t.2.1 : ZMod 8) ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4
        then (1 : ℤ) else 0 := by simp [S8]
  rw [hS32_sum, hS8_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : (t.1 : ZMod 8) = (t.2.1 : ZMod 8)
  · simp [h1]
  · by_cases h2 : (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4
    · simp [h1, h2]
    · simp [h1, h2]

lemma tunnellOddDiff_eq_sum_sq3_mod8_1 {n : ℕ} (hn : n % 8 = 1) :
    tunnellOddDiff n =
      ∑ t ∈ sq3Finset n,
        if (t.1 : ZMod 8).val % 2 = 1 then
          (if (t.2.1 : ZMod 8) = (t.2.2 : ZMod 8) then (1 : ℤ)
           else if (t.2.1 : ZMod 8) - (t.2.2 : ZMod 8) = 4 then (-1 : ℤ) else 0)
        else 0 := by
  have hodd_forced : ∀ t ∈ sq3Finset n,
      ((t.2.1 : ZMod 8) = (t.2.2 : ZMod 8) ∨ (t.2.1 : ZMod 8) - (t.2.2 : ZMod 8) = 4) →
      (t.1 : ZMod 8).val % 2 = 1 := by
    intro ⟨b, c, d⟩ ht hcd
    rw [mem_sq3Finset_iff] at ht
    dsimp only at ht hcd ⊢
    rcases (dvd4_iff_zmod8 c d).mp hcd with ⟨k, hk⟩
    have hc_eq : c = d + 4 * k := by linarith
    have hb_odd : b % 2 = 1 := by
      by_contra hbe
      have hb2 : b = 2 * (b / 2) := by omega
      rcases Int.emod_two_eq_zero_or_one d with hd0 | hd1
      · have hd2 : d = 2 * (d / 2) := by omega
        have : (b ^ 2 + c ^ 2 + d ^ 2) % 4 = 0 := by rw [hb2, hc_eq, hd2]; ring_nf; omega
        omega
      · have hd2 : d = 2 * (d / 2) + 1 := by omega
        have : (b ^ 2 + c ^ 2 + d ^ 2) % 4 = 2 := by rw [hb2, hc_eq, hd2]; ring_nf; omega
        omega
    have hmod : (b : ZMod 8).val = (b % 8).toNat := by
      have h8 : ((b % 8).toNat : ZMod 8) = (b : ZMod 8) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ZMod.intCast_eq_intCast_iff]
        exact Int.mod_modEq b 8
      rw [← h8, ZMod.val_natCast_of_lt (by omega)]
    omega
  let S32 := (sq3Finset n).filter (fun t => (t.2.1 : ZMod 8) = (t.2.2 : ZMod 8))
  let S8 := (sq3Finset n).filter (fun t =>
    (t.2.1 : ZMod 8) = (t.2.2 : ZMod 8) ∨ (t.2.1 : ZMod 8) - (t.2.2 : ZMod 8) = 4)
  have hcard32 : (tunnellOddSet n 32).ncard = S32.card := by
    have hImg : tunnellOddSet n 32 =
        (fun t : ℤ × ℤ × ℤ => ((t.2.1 + t.2.2) / 2, t.1, (t.2.1 - t.2.2) / 8)) '' (S32 : Set _) := by
      ext ⟨x, y, z⟩
      simp only [Set.mem_image, Finset.mem_coe, S32, Finset.mem_filter, mem_sq3Finset_iff,
        dvd8_iff_zmod8]
      change ((n : ℤ) = 2 * x ^ 2 + 1 * y ^ 2 + 32 * z ^ 2) ↔ _
      constructor
      · intro h
        refine ⟨(y, x + 4 * z, x - 4 * z), ⟨by dsimp only; linarith, ⟨z, by dsimp only; ring⟩⟩, ?_⟩
        simp only [Prod.mk.injEq]; exact ⟨by omega, trivial, by omega⟩
      · rintro ⟨⟨b, c, d⟩, ⟨hsum, ⟨k, hk⟩⟩, heq⟩
        dsimp only at hsum hk
        have hx : x = (c + d) / 2 := (congrArg Prod.fst heq).symm
        have hy : y = b := (congrArg (fun p => p.2.1) heq).symm
        have hz : z = (c - d) / 8 := (congrArg (fun p => p.2.2) heq).symm
        have hc : c = x + 4 * z := by omega
        have hd : d = x - 4 * z := by omega
        rw [hc, hd, ← hy] at hsum
        linarith
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => ((t.2.1 + t.2.2) / 2, t.1, (t.2.1 - t.2.2) / 8))
        (S32 : Set _) := by
      intro ⟨b1, c1, d1⟩ h1 ⟨b2, c2, d2⟩ h2 heq
      simp only [Finset.mem_coe, S32, Finset.mem_filter, dvd8_iff_zmod8] at h1 h2
      rcases h1.2 with ⟨k1, hk1⟩; rcases h2.2 with ⟨k2, hk2⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg (fun p => p.2.1) heq
      have e3 := congrArg (fun p => p.2.2) heq
      dsimp only at e1 e2 e3
      simp only [Prod.mk.injEq]
      exact ⟨e2, by omega, by omega⟩
    rw [hImg, ncard_image_finset_of_injOn hinj]
  have hcard8 : (tunnellOddSet n 8).ncard = S8.card := by
    have hImg : tunnellOddSet n 8 =
        (fun t : ℤ × ℤ × ℤ => ((t.2.1 + t.2.2) / 2, t.1, (t.2.1 - t.2.2) / 4)) '' (S8 : Set _) := by
      ext ⟨x, y, z⟩
      simp only [Set.mem_image, Finset.mem_coe, S8, Finset.mem_filter, mem_sq3Finset_iff,
        dvd4_iff_zmod8]
      change ((n : ℤ) = 2 * x ^ 2 + 1 * y ^ 2 + 8 * z ^ 2) ↔ _
      constructor
      · intro h
        refine ⟨(y, x + 2 * z, x - 2 * z), ⟨by dsimp only; linarith, ⟨z, by dsimp only; ring⟩⟩, ?_⟩
        simp only [Prod.mk.injEq]; exact ⟨by omega, trivial, by omega⟩
      · rintro ⟨⟨b, c, d⟩, ⟨hsum, ⟨k, hk⟩⟩, heq⟩
        dsimp only at hsum hk
        have hx : x = (c + d) / 2 := (congrArg Prod.fst heq).symm
        have hy : y = b := (congrArg (fun p => p.2.1) heq).symm
        have hz : z = (c - d) / 4 := (congrArg (fun p => p.2.2) heq).symm
        have hc : c = x + 2 * z := by omega
        have hd : d = x - 2 * z := by omega
        rw [hc, hd, ← hy] at hsum
        linarith
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => ((t.2.1 + t.2.2) / 2, t.1, (t.2.1 - t.2.2) / 4))
        (S8 : Set _) := by
      intro ⟨b1, c1, d1⟩ h1 ⟨b2, c2, d2⟩ h2 heq
      simp only [Finset.mem_coe, S8, Finset.mem_filter, dvd4_iff_zmod8] at h1 h2
      rcases h1.2 with ⟨k1, hk1⟩; rcases h2.2 with ⟨k2, hk2⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg (fun p => p.2.1) heq
      have e3 := congrArg (fun p => p.2.2) heq
      dsimp only at e1 e2 e3
      simp only [Prod.mk.injEq]
      exact ⟨e2, by omega, by omega⟩
    rw [hImg, ncard_image_finset_of_injOn hinj]
  rw [tunnellOddDiff, hcard32, hcard8]
  have hS32_sum : (S32.card : ℤ) =
      ∑ t ∈ sq3Finset n, if (t.2.1 : ZMod 8) = (t.2.2 : ZMod 8) then (1 : ℤ) else 0 := by simp [S32]
  have hS8_sum : (S8.card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if (t.2.1 : ZMod 8) = (t.2.2 : ZMod 8) ∨ (t.2.1 : ZMod 8) - (t.2.2 : ZMod 8) = 4
        then (1 : ℤ) else 0 := by simp [S8]
  rw [hS32_sum, hS8_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h1 : (t.2.1 : ZMod 8) = (t.2.2 : ZMod 8)
  · have hodd := hodd_forced t ht (Or.inl h1)
    simp [h1, hodd]
  · by_cases h2 : (t.2.1 : ZMod 8) - (t.2.2 : ZMod 8) = 4
    · have hodd := hodd_forced t ht (Or.inr h2)
      simp [h1, h2, hodd]
    · simp [h1, h2]

lemma tunnellEvenDiff_eq_sum_sq3_mod8 {n : ℕ} (hn : n % 8 = 2) :
    tunnellEvenDiff n =
      ∑ t ∈ sq3Finset n,
        if (t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
            ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4) then
          (if (t.2.2 : ZMod 8) = 0 then (1 : ℤ)
           else if (t.2.2 : ZMod 8) = 4 then (-1 : ℤ) else 0)
        else 0 := by
  have h4iff : ∀ b c : ℤ,
      ((b : ZMod 8) - (c : ZMod 8) = 0 ∨ (b : ZMod 8) - (c : ZMod 8) = 4) ↔ 4 ∣ (b - c) := by
    intro b c
    simpa [sub_eq_zero] using dvd4_iff_zmod8 b c
  have hodd_iff : ∀ u : ℤ, (u : ZMod 8).val % 2 = 1 ↔ u % 2 = 1 := by
    intro u
    have h8 : ((u % 8).toNat : ZMod 8) = (u : ZMod 8) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ZMod.intCast_eq_intCast_iff]
      exact Int.mod_modEq u 8
    rw [← h8, ZMod.val_natCast_of_lt (by omega)]
    omega
  have hd0_iff : ∀ d : ℤ, (d : ZMod 8) = 0 ↔ 8 ∣ d := by
    intro d; simpa [sub_zero] using dvd8_iff_zmod8 d 0
  have hd4_iff : ∀ d : ℤ, ((d : ZMod 8) = 0 ∨ (d : ZMod 8) = 4) ↔ 4 ∣ d := by
    intro d; simpa [sub_zero] using h4iff d 0
  let S64 := (sq3Finset n).filter (fun t =>
    (t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
    ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4) ∧
    (t.2.2 : ZMod 8) = 0)
  let S16 := (sq3Finset n).filter (fun t =>
    (t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
    ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4) ∧
    ((t.2.2 : ZMod 8) = 0 ∨ (t.2.2 : ZMod 8) = 4))
  have hcard64 : (tunnellEvenSet n 64).ncard = S64.card := by
    have hImg : tunnellEvenSet n 64 =
        (fun t : ℤ × ℤ × ℤ => ((t.1 - t.2.1) / 4, (t.1 + t.2.1) / 2, t.2.2 / 8)) '' (S64 : Set _) := by
      ext ⟨x, y, z⟩
      simp only [Set.mem_image, Finset.mem_coe, S64, Finset.mem_filter, mem_sq3Finset_iff,
        hodd_iff, h4iff, hd0_iff]
      change ((n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2) ↔ _
      constructor
      · intro h
        have hy_odd : y % 2 = 1 := by
          by_contra hye
          have : y = 2 * (y / 2) := by omega
          have : (8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2) % 8 = 0 := by rw [this]; ring_nf; omega
          omega
        refine ⟨(y + 2 * x, y - 2 * x, 8 * z),
          ⟨by dsimp only; linarith, by dsimp only; omega, by dsimp only; omega,
            ⟨x, by dsimp only; ring⟩, ⟨z, rfl⟩⟩, ?_⟩
        simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
      · rintro ⟨⟨b, c, d⟩, ⟨hsum, hb, hc, ⟨k, hk⟩, ⟨m, hm⟩⟩, heq⟩
        dsimp only at hsum hb hc hk hm
        have hx : x = (b - c) / 4 := (congrArg Prod.fst heq).symm
        have hy : y = (b + c) / 2 := (congrArg (fun p => p.2.1) heq).symm
        have hz : z = d / 8 := (congrArg (fun p => p.2.2) heq).symm
        have hb' : b = y + 2 * x := by omega
        have hc' : c = y - 2 * x := by omega
        have hd' : d = 8 * z := by omega
        rw [hb', hc', hd'] at hsum; linarith
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => ((t.1 - t.2.1) / 4, (t.1 + t.2.1) / 2, t.2.2 / 8))
        (S64 : Set _) := by
      intro ⟨b1, c1, d1⟩ h1 ⟨b2, c2, d2⟩ h2 heq
      simp only [Finset.mem_coe, S64, Finset.mem_filter, h4iff, hd0_iff] at h1 h2
      rcases h1.2.2.2.1 with ⟨k1, hk1⟩; rcases h1.2.2.2.2 with ⟨m1, hm1⟩
      rcases h2.2.2.2.1 with ⟨k2, hk2⟩; rcases h2.2.2.2.2 with ⟨m2, hm2⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg (fun p => p.2.1) heq
      have e3 := congrArg (fun p => p.2.2) heq
      dsimp only at e1 e2 e3
      simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
    rw [hImg, ncard_image_finset_of_injOn hinj]
  have hcard16 : (tunnellEvenSet n 16).ncard = S16.card := by
    have hImg : tunnellEvenSet n 16 =
        (fun t : ℤ × ℤ × ℤ => ((t.1 - t.2.1) / 4, (t.1 + t.2.1) / 2, t.2.2 / 4)) '' (S16 : Set _) := by
      ext ⟨x, y, z⟩
      simp only [Set.mem_image, Finset.mem_coe, S16, Finset.mem_filter, mem_sq3Finset_iff,
        hodd_iff, h4iff, hd4_iff]
      change ((n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2) ↔ _
      constructor
      · intro h
        have hy_odd : y % 2 = 1 := by
          by_contra hye
          have : y = 2 * (y / 2) := by omega
          have : (8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2) % 8 = 0 := by rw [this]; ring_nf; omega
          omega
        refine ⟨(y + 2 * x, y - 2 * x, 4 * z),
          ⟨by dsimp only; linarith, by dsimp only; omega, by dsimp only; omega,
            ⟨x, by dsimp only; ring⟩, ⟨z, rfl⟩⟩, ?_⟩
        simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
      · rintro ⟨⟨b, c, d⟩, ⟨hsum, hb, hc, ⟨k, hk⟩, ⟨m, hm⟩⟩, heq⟩
        dsimp only at hsum hb hc hk hm
        have hx : x = (b - c) / 4 := (congrArg Prod.fst heq).symm
        have hy : y = (b + c) / 2 := (congrArg (fun p => p.2.1) heq).symm
        have hz : z = d / 4 := (congrArg (fun p => p.2.2) heq).symm
        have hb' : b = y + 2 * x := by omega
        have hc' : c = y - 2 * x := by omega
        have hd' : d = 4 * z := by omega
        rw [hb', hc', hd'] at hsum; linarith
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => ((t.1 - t.2.1) / 4, (t.1 + t.2.1) / 2, t.2.2 / 4))
        (S16 : Set _) := by
      intro ⟨b1, c1, d1⟩ h1 ⟨b2, c2, d2⟩ h2 heq
      simp only [Finset.mem_coe, S16, Finset.mem_filter, h4iff, hd4_iff] at h1 h2
      rcases h1.2.2.2.1 with ⟨k1, hk1⟩; rcases h1.2.2.2.2 with ⟨m1, hm1⟩
      rcases h2.2.2.2.1 with ⟨k2, hk2⟩; rcases h2.2.2.2.2 with ⟨m2, hm2⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg (fun p => p.2.1) heq
      have e3 := congrArg (fun p => p.2.2) heq
      dsimp only at e1 e2 e3
      simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
    rw [hImg, ncard_image_finset_of_injOn hinj]
  rw [tunnellEvenDiff, hcard64, hcard16]
  have hS64_sum : (S64.card : ℤ) = ∑ t ∈ sq3Finset n,
      if (t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
        ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4) ∧
        (t.2.2 : ZMod 8) = 0 then (1 : ℤ) else 0 := by simp [S64]
  have hS16_sum : (S16.card : ℤ) = ∑ t ∈ sq3Finset n,
      if (t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
        ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4) ∧
        ((t.2.2 : ZMod 8) = 0 ∨ (t.2.2 : ZMod 8) = 4) then (1 : ℤ) else 0 := by simp [S16]
  rw [hS64_sum, hS16_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h40 : (4 : ZMod 8) ≠ 0 := by decide
  by_cases hcond : (t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
      ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4)
  · by_cases hd0 : (t.2.2 : ZMod 8) = 0
    · simp [hcond, hd0]
    · by_cases hd4 : (t.2.2 : ZMod 8) = 4
      · simp [hcond, hd4, h40]
      · simp [hcond, hd0, hd4]
  · have hn1 : ¬((t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
        ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4) ∧
        (t.2.2 : ZMod 8) = 0) := fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
    have hn2 : ¬((t.1 : ZMod 8).val % 2 = 1 ∧ (t.2.1 : ZMod 8).val % 2 = 1 ∧
        ((t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 0 ∨ (t.1 : ZMod 8) - (t.2.1 : ZMod 8) = 4) ∧
        ((t.2.2 : ZMod 8) = 0 ∨ (t.2.2 : ZMod 8) = 4)) := fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
    simp [hcond, hn1, hn2]

private lemma sq_mod16_of_zmod8 (x : ℤ) :
    x ^ 2 % 16 = ((x : ZMod 8).val : ℤ) ^ 2 % 16 := by
  have h8 : ((x % 8).toNat : ZMod 8) = (x : ZMod 8) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ZMod.intCast_eq_intCast_iff]
    exact Int.mod_modEq x 8
  rw [← h8, ZMod.val_natCast_of_lt (by omega), Int.toNat_of_nonneg (by omega)]
  have hx : x = 8 * (x / 8) + x % 8 := by omega
  conv_lhs => rw [hx]
  have h1 : (8 * (x / 8) + x % 8) ^ 2 = (x % 8) ^ 2 + 16 * ((x / 8) * (4 * (x / 8) + x % 8)) := by ring
  rw [h1]
  omega

/-- Exact `R_w` embedding difference identity: `4 * (raw_0 - raw_1) = tunnellOddDiff n`. -/
lemma embDiff_Rw {n : ℕ} (hn : n % 8 = 3) :
    4 * (((embSet .Rw n 0).ncard : ℤ) - ((embSet .Rw n 1).ncard : ℤ)) = tunnellOddDiff n := by
  rw [embSet_Rw_equiv_sq3 hn 0, embSet_Rw_equiv_sq3 hn 1, tunnellOddDiff_eq_sum_sq3_mod8_3 hn]
  have hall_odd : ∀ t ∈ sq3Finset n, t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 := by
    intro ⟨b, c, d⟩ ht
    rw [mem_sq3Finset_iff] at ht
    dsimp only at ht ⊢
    have hsq : ∀ u : ℤ, u ^ 2 % 4 = if u % 2 = 0 then 0 else 1 := fun u => by
      rcases Int.emod_two_eq_zero_or_one u with h0 | h1
      · have : u = 2 * (u / 2) := by omega
        simp only [h0, ite_true]; rw [this]; ring_nf; omega
      · have : u = 2 * (u / 2) + 1 := by omega
        have hne : ¬ u % 2 = 0 := by omega
        simp only [hne, ite_false]; rw [this]; ring_nf; omega
    have hb := hsq b; have hc := hsq c; have hd := hsq d
    split_ifs at hb hc hd <;> omega
  set s := OrderKind.localParam .Rw n
  have hrew : ∀ a : Fin (OrderKind.classNum .Rw),
      (((sq3Finset n).filter (fun t =>
        t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 ∧
        OrderKind.inTarget8 .Rw s a
          (HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd t.1 t.2.1 t.2.2)) = true)).card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if (if a.val = 0 then
              (t.1 : ZMod 8) = s ∧ (t.2.1 : ZMod 8) = s ∧ (t.2.2 : ZMod 8) = s
            else
              (t.1 : ZMod 8) = 5 * s ∧ (t.2.1 : ZMod 8) = 7 * s ∧ (t.2.2 : ZMod 8) = 3 * s)
        then (1 : ℤ) else 0 := by
    intro a
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hb, hc, hd⟩ := hall_odd t ht
    have hsum := (mem_sq3Finset_iff n t).mp ht
    have hiff := OrderKind.inTarget8_Rw_iff hn hb hc hd hsum a
    simp only [hb, hc, hd, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    change (if OrderKind.inTarget8 .Rw (OrderKind.localParam .Rw n) a
        (HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd t.1 t.2.1 t.2.2)) = true then (1 : ℤ) else 0) = _
    simp only [hiff]
    rfl
  rw [hrew 0, hrew 1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  let wH : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    4 * ((if u.1 = s ∧ u.2.1 = s ∧ u.2.2 = s then (1 : ℤ) else 0) -
         (if u.1 = 5 * s ∧ u.2.1 = 7 * s ∧ u.2.2 = 3 * s then (1 : ℤ) else 0))
  let wT : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    if u.1 = u.2.1 then (1 : ℤ) else if u.1 - u.2.1 = 4 then (-1 : ℤ) else 0
  change ∑ t ∈ sq3Finset n, wH (t.1, t.2.1, t.2.2) = ∑ t ∈ sq3Finset n, wT (t.1, t.2.1, t.2.2)
  apply sum_sq3_eq_of_sym24
  intro t ht
  have hsum := (mem_sq3Finset_iff n t).mp ht
  have h16 : ((((t.1 : ZMod 8).val : ℤ) ^ 2 + ((t.2.1 : ZMod 8).val : ℤ) ^ 2 +
      ((t.2.2 : ZMod 8).val : ℤ) ^ 2) % 16) = (n % 16 : ℤ) := by
    have h1 := sq_mod16_of_zmod8 t.1
    have h2 := sq_mod16_of_zmod8 t.2.1
    have h3 := sq_mod16_of_zmod8 t.2.2
    omega
  have hs_rel : (s, (n % 16 : ℤ)) ∈ ([(1, 3), (7, 3), (3, 11), (5, 11)] : List (ZMod 8 × ℤ)) := by
    simp only [s, OrderKind.localParam, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    have h32 : n % 32 = 3 ∨ n % 32 = 11 ∨ n % 32 = 19 ∨ n % 32 = 27 := by omega
    rcases h32 with h | h | h | h <;> rw [h] <;> simp <;> omega
  have hdec : ∀ sm ∈ ([(1, 3), (7, 3), (3, 11), (5, 11)] : List (ZMod 8 × ℤ)),
      ∀ (B C D : ZMod 8),
      (((B.val : ℤ) ^ 2 + (C.val : ℤ) ^ 2 + (D.val : ℤ) ^ 2) % 16 = sm.2) →
      ((sym24Mod8 (B, C, D)).map (fun u =>
        4 * ((if u.1 = sm.1 ∧ u.2.1 = sm.1 ∧ u.2.2 = sm.1 then (1 : ℤ) else 0) -
             (if u.1 = 5 * sm.1 ∧ u.2.1 = 7 * sm.1 ∧ u.2.2 = 3 * sm.1 then (1 : ℤ) else 0)))).sum =
      ((sym24Mod8 (B, C, D)).map wT).sum := by
    decide
  exact hdec (s, (n % 16 : ℤ)) hs_rel (t.1 : ZMod 8) (t.2.1 : ZMod 8) (t.2.2 : ZMod 8) h16

/-- Exact `R_i` symmetry: `raw_1 = raw_2`. -/
lemma embCard_Ri_1_eq_2 {n : ℕ} (_hn : n % 8 = 1) :
    (embSet .Ri n 1).ncard = (embSet .Ri n 2).ncard := by
  rw [embSet_pure_equiv_sq3 (by decide) n 1, embSet_pure_equiv_sq3 (by decide) n 2]
  have hs : OrderKind.localParam .Ri n = 1 ∨ OrderKind.localParam .Ri n = 3 := by
    simp only [OrderKind.localParam]; split_ifs <;> simp
  refine Finset.card_bij (fun t _ => (t.1, t.2.1, -t.2.2)) ?_ ?_ ?_
  · intro ⟨b, c, d⟩ ht
    simp only [Finset.mem_filter, mem_sq3Finset_iff] at ht ⊢
    refine ⟨by linarith, ?_⟩
    rw [OrderKind.inTarget8_Ri_iff hs] at ht ⊢
    simp only [OrderKind.classNum] at ht ⊢
    norm_num at ht ⊢
    rcases ht.2 with ⟨hc, ⟨hb2, hd6⟩ | ⟨hb6, hd2⟩⟩
    · refine ⟨hc, Or.inl ⟨hb2, ?_⟩⟩; rw [hd6]; decide
    · refine ⟨hc, Or.inr ⟨hb6, ?_⟩⟩; rw [hd2]; decide
  · intro ⟨b1, c1, d1⟩ _ ⟨b2, c2, d2⟩ _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · intro ⟨b, c, d⟩ ht
    simp only [Finset.mem_filter, mem_sq3Finset_iff] at ht
    refine ⟨(b, c, -d), ?_, by simp⟩
    simp only [Finset.mem_filter, mem_sq3Finset_iff]
    refine ⟨by linarith, ?_⟩
    rw [OrderKind.inTarget8_Ri_iff hs] at ht ⊢
    simp only [OrderKind.classNum] at ht ⊢
    norm_num at ht ⊢
    rcases ht.2 with ⟨hc, ⟨hb2, hd2⟩ | ⟨hb6, hd6⟩⟩
    · refine ⟨hc, Or.inl ⟨hb2, ?_⟩⟩; rw [hd2]; decide
    · refine ⟨hc, Or.inr ⟨hb6, ?_⟩⟩; rw [hd6]; decide

/-- Exact `R_i` embedding difference identity: `2 * (raw_0 - raw_3) = tunnellOddDiff n`. -/
lemma embDiff_Ri {n : ℕ} (hn : n % 8 = 1) :
    2 * (((embSet .Ri n 0).ncard : ℤ) - ((embSet .Ri n 3).ncard : ℤ)) = tunnellOddDiff n := by
  rw [embSet_pure_equiv_sq3 (by decide) n 0, embSet_pure_equiv_sq3 (by decide) n 3,
    tunnellOddDiff_eq_sum_sq3_mod8_1 hn]
  set s := OrderKind.localParam .Ri n
  have hs : s = 1 ∨ s = 3 := by simp only [s, OrderKind.localParam]; split_ifs <;> simp
  have hrew0 : (((sq3Finset n).filter (fun t =>
      OrderKind.inTarget8 .Ri s 0 (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)).card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if (t.1 : ZMod 8) = s ∧ (((t.2.1 : ZMod 8) = 0 ∧ (t.2.2 : ZMod 8) = 0) ∨
            ((t.2.1 : ZMod 8) = 4 ∧ (t.2.2 : ZMod 8) = 4)) then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [OrderKind.inTarget8_Ri_iff hs, OrderKind.classNum]
  have hrew3 : (((sq3Finset n).filter (fun t =>
      OrderKind.inTarget8 .Ri s 3 (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)).card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if (t.1 : ZMod 8) = s ∧ (((t.2.1 : ZMod 8) = 0 ∧ (t.2.2 : ZMod 8) = 4) ∨
            ((t.2.1 : ZMod 8) = 4 ∧ (t.2.2 : ZMod 8) = 0)) then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [OrderKind.inTarget8_Ri_iff hs, OrderKind.classNum]
  rw [hrew0, hrew3, ← Finset.sum_sub_distrib, Finset.mul_sum]
  let wH : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    2 * ((if u.1 = s ∧ ((u.2.1 = 0 ∧ u.2.2 = 0) ∨ (u.2.1 = 4 ∧ u.2.2 = 4)) then (1 : ℤ) else 0) -
         (if u.1 = s ∧ ((u.2.1 = 0 ∧ u.2.2 = 4) ∨ (u.2.1 = 4 ∧ u.2.2 = 0)) then (1 : ℤ) else 0))
  let wT : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    if u.1.val % 2 = 1 then
      (if u.2.1 = u.2.2 then (1 : ℤ) else if u.2.1 - u.2.2 = 4 then (-1 : ℤ) else 0)
    else 0
  change ∑ t ∈ sq3Finset n, wH (t.1, t.2.1, t.2.2) = ∑ t ∈ sq3Finset n, wT (t.1, t.2.1, t.2.2)
  apply sum_sq3_eq_of_sym24
  intro t ht
  have hsum := (mem_sq3Finset_iff n t).mp ht
  have h16 : ((((t.1 : ZMod 8).val : ℤ) ^ 2 + ((t.2.1 : ZMod 8).val : ℤ) ^ 2 +
      ((t.2.2 : ZMod 8).val : ℤ) ^ 2) % 16) = (n % 16 : ℤ) := by
    have h1 := sq_mod16_of_zmod8 t.1
    have h2 := sq_mod16_of_zmod8 t.2.1
    have h3 := sq_mod16_of_zmod8 t.2.2
    omega
  have hs_rel : (s, (n % 16 : ℤ)) ∈ ([(1, 1), (3, 9)] : List (ZMod 8 × ℤ)) := by
    simp only [s, OrderKind.localParam, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    have : n % 16 = 1 ∨ n % 16 = 9 := by omega
    rcases this with h | h <;> simp [h] <;> omega
  have hdec : ∀ sm ∈ ([(1, 1), (3, 9)] : List (ZMod 8 × ℤ)),
      ∀ (B C D : ZMod 8),
      (((B.val : ℤ) ^ 2 + (C.val : ℤ) ^ 2 + (D.val : ℤ) ^ 2) % 16 = sm.2) →
      ((sym24Mod8 (B, C, D)).map (fun u =>
        2 * ((if u.1 = sm.1 ∧ ((u.2.1 = 0 ∧ u.2.2 = 0) ∨ (u.2.1 = 4 ∧ u.2.2 = 4)) then (1 : ℤ) else 0) -
             (if u.1 = sm.1 ∧ ((u.2.1 = 0 ∧ u.2.2 = 4) ∨ (u.2.1 = 4 ∧ u.2.2 = 0)) then (1 : ℤ) else 0)))).sum =
      ((sym24Mod8 (B, C, D)).map wT).sum := by
    decide
  exact hdec (s, (n % 16 : ℤ)) hs_rel (t.1 : ZMod 8) (t.2.1 : ZMod 8) (t.2.2 : ZMod 8) h16

/-- Exact `R_s2` embedding difference identity: `2 * (raw_0 - raw_1) = tunnellEvenDiff n`. -/
lemma embDiff_Rs2 {n : ℕ} (hn : n % 16 = 2) :
    2 * (((embSet .Rs2 n 0).ncard : ℤ) - ((embSet .Rs2 n 1).ncard : ℤ)) = tunnellEvenDiff n := by
  rw [embSet_pure_equiv_sq3 (by decide) n 0, embSet_pure_equiv_sq3 (by decide) n 1,
    tunnellEvenDiff_eq_sum_sq3_mod8 (by omega)]
  set s := OrderKind.localParam .Rs2 n
  have hs : s = 1 ∨ s = 3 := by simp only [s, OrderKind.localParam]; split_ifs <;> simp
  have hrew0 : (((sq3Finset n).filter (fun t =>
      OrderKind.inTarget8 .Rs2 s 0 (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)).card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if ((t.1 : ZMod 8) = s ∧ (t.2.1 : ZMod 8) = s ∧ (t.2.2 : ZMod 8) = 0) ∨
            ((t.1 : ZMod 8) = s + 4 ∧ (t.2.1 : ZMod 8) = s + 4 ∧ (t.2.2 : ZMod 8) = 0)
        then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [OrderKind.inTarget8_Rs2_iff hs, OrderKind.classNum]
  have hrew1 : (((sq3Finset n).filter (fun t =>
      OrderKind.inTarget8 .Rs2 s 1 (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)).card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if ((t.1 : ZMod 8) = 4 ∧ (t.2.1 : ZMod 8) = s ∧ (t.2.2 : ZMod 8) = -s) ∨
            ((t.1 : ZMod 8) = 4 ∧ (t.2.1 : ZMod 8) = s + 4 ∧ (t.2.2 : ZMod 8) = -s + 4)
        then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [OrderKind.inTarget8_Rs2_iff hs, OrderKind.classNum]
  rw [hrew0, hrew1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  let wH : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    2 * ((if (u.1 = s ∧ u.2.1 = s ∧ u.2.2 = 0) ∨ (u.1 = s + 4 ∧ u.2.1 = s + 4 ∧ u.2.2 = 0)
          then (1 : ℤ) else 0) -
         (if (u.1 = 4 ∧ u.2.1 = s ∧ u.2.2 = -s) ∨ (u.1 = 4 ∧ u.2.1 = s + 4 ∧ u.2.2 = -s + 4)
          then (1 : ℤ) else 0))
  let wT : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    if u.1.val % 2 = 1 ∧ u.2.1.val % 2 = 1 ∧ (u.1 - u.2.1 = 0 ∨ u.1 - u.2.1 = 4) then
      (if u.2.2 = 0 then (1 : ℤ) else if u.2.2 = 4 then (-1 : ℤ) else 0)
    else 0
  change ∑ t ∈ sq3Finset n, wH (t.1, t.2.1, t.2.2) = ∑ t ∈ sq3Finset n, wT (t.1, t.2.1, t.2.2)
  apply sum_sq3_eq_of_sym24
  intro t ht
  have hsum := (mem_sq3Finset_iff n t).mp ht
  have h16 : ((((t.1 : ZMod 8).val : ℤ) ^ 2 + ((t.2.1 : ZMod 8).val : ℤ) ^ 2 +
      ((t.2.2 : ZMod 8).val : ℤ) ^ 2) % 16) = 2 := by
    have h1 := sq_mod16_of_zmod8 t.1
    have h2 := sq_mod16_of_zmod8 t.2.1
    have h3 := sq_mod16_of_zmod8 t.2.2
    omega
  have hdec : ∀ s0 ∈ ([1, 3] : List (ZMod 8)),
      ∀ (B C D : ZMod 8),
      (((B.val : ℤ) ^ 2 + (C.val : ℤ) ^ 2 + (D.val : ℤ) ^ 2) % 16 = 2) →
      ((sym24Mod8 (B, C, D)).map (fun u =>
        2 * ((if (u.1 = s0 ∧ u.2.1 = s0 ∧ u.2.2 = 0) ∨ (u.1 = s0 + 4 ∧ u.2.1 = s0 + 4 ∧ u.2.2 = 0)
              then (1 : ℤ) else 0) -
             (if (u.1 = 4 ∧ u.2.1 = s0 ∧ u.2.2 = -s0) ∨ (u.1 = 4 ∧ u.2.1 = s0 + 4 ∧ u.2.2 = -s0 + 4)
              then (1 : ℤ) else 0)))).sum =
      ((sym24Mod8 (B, C, D)).map wT).sum := by
    decide
  exact hdec s (by simp [hs]) (t.1 : ZMod 8) (t.2.1 : ZMod 8) (t.2.2 : ZMod 8) h16

/-- Exact `R_s10` embedding difference identity: `2 * (raw_0 - raw_1) = tunnellEvenDiff n`. -/
lemma embDiff_Rs10 {n : ℕ} (hn : n % 16 = 10) :
    2 * (((embSet .Rs10 n 0).ncard : ℤ) - ((embSet .Rs10 n 1).ncard : ℤ)) = tunnellEvenDiff n := by
  rw [embSet_pure_equiv_sq3 (by decide) n 0, embSet_pure_equiv_sq3 (by decide) n 1,
    tunnellEvenDiff_eq_sum_sq3_mod8 (by omega)]
  set s := OrderKind.localParam .Rs10 n
  have hs : s = 1 ∨ s = 3 := by simp only [s, OrderKind.localParam]; split_ifs <;> simp
  have hrew0 : (((sq3Finset n).filter (fun t =>
      OrderKind.inTarget8 .Rs10 s 0 (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)).card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if ((t.1 : ZMod 8) = s ∧ (t.2.1 : ZMod 8) = 3 * s ∧ (t.2.2 : ZMod 8) = 0) ∨
            ((t.1 : ZMod 8) = s + 4 ∧ (t.2.1 : ZMod 8) = 3 * s + 4 ∧ (t.2.2 : ZMod 8) = 0)
        then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [OrderKind.inTarget8_Rs10_iff hs, OrderKind.classNum]
  have hrew1 : (((sq3Finset n).filter (fun t =>
      OrderKind.inTarget8 .Rs10 s 1 (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt t.1 t.2.1 t.2.2)) = true)).card : ℤ) =
      ∑ t ∈ sq3Finset n,
        if ((t.1 : ZMod 8) = 4 ∧ (t.2.1 : ZMod 8) = s ∧ (t.2.2 : ZMod 8) = 3 * s) ∨
            ((t.1 : ZMod 8) = 4 ∧ (t.2.1 : ZMod 8) = s + 4 ∧ (t.2.2 : ZMod 8) = 3 * s + 4)
        then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [OrderKind.inTarget8_Rs10_iff hs, OrderKind.classNum]
  rw [hrew0, hrew1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  let wH : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    2 * ((if (u.1 = s ∧ u.2.1 = 3 * s ∧ u.2.2 = 0) ∨ (u.1 = s + 4 ∧ u.2.1 = 3 * s + 4 ∧ u.2.2 = 0)
          then (1 : ℤ) else 0) -
         (if (u.1 = 4 ∧ u.2.1 = s ∧ u.2.2 = 3 * s) ∨ (u.1 = 4 ∧ u.2.1 = s + 4 ∧ u.2.2 = 3 * s + 4)
          then (1 : ℤ) else 0))
  let wT : ZMod 8 × ZMod 8 × ZMod 8 → ℤ := fun u =>
    if u.1.val % 2 = 1 ∧ u.2.1.val % 2 = 1 ∧ (u.1 - u.2.1 = 0 ∨ u.1 - u.2.1 = 4) then
      (if u.2.2 = 0 then (1 : ℤ) else if u.2.2 = 4 then (-1 : ℤ) else 0)
    else 0
  change ∑ t ∈ sq3Finset n, wH (t.1, t.2.1, t.2.2) = ∑ t ∈ sq3Finset n, wT (t.1, t.2.1, t.2.2)
  apply sum_sq3_eq_of_sym24
  intro t ht
  have hsum := (mem_sq3Finset_iff n t).mp ht
  have h16 : ((((t.1 : ZMod 8).val : ℤ) ^ 2 + ((t.2.1 : ZMod 8).val : ℤ) ^ 2 +
      ((t.2.2 : ZMod 8).val : ℤ) ^ 2) % 16) = 10 := by
    have h1 := sq_mod16_of_zmod8 t.1
    have h2 := sq_mod16_of_zmod8 t.2.1
    have h3 := sq_mod16_of_zmod8 t.2.2
    omega
  have hdec : ∀ s0 ∈ ([1, 3] : List (ZMod 8)),
      ∀ (B C D : ZMod 8),
      (((B.val : ℤ) ^ 2 + (C.val : ℤ) ^ 2 + (D.val : ℤ) ^ 2) % 16 = 10) →
      ((sym24Mod8 (B, C, D)).map (fun u =>
        2 * ((if (u.1 = s0 ∧ u.2.1 = 3 * s0 ∧ u.2.2 = 0) ∨ (u.1 = s0 + 4 ∧ u.2.1 = 3 * s0 + 4 ∧ u.2.2 = 0)
              then (1 : ℤ) else 0) -
             (if (u.1 = 4 ∧ u.2.1 = s0 ∧ u.2.2 = 3 * s0) ∨ (u.1 = 4 ∧ u.2.1 = s0 + 4 ∧ u.2.2 = 3 * s0 + 4)
              then (1 : ℤ) else 0)))).sum =
      ((sym24Mod8 (B, C, D)).map wT).sum := by
    decide
  exact hdec s (by simp [hs]) (t.1 : ZMod 8) (t.2.1 : ZMod 8) (t.2.2 : ZMod 8) h16

/-- Weighted embedding count vector `v_a = |Emb(a)| / w_a`. -/
noncomputable def embVec (k : OrderKind) (n : ℕ) (a : Fin (OrderKind.classNum k)) : ℚ :=
  ((embSet k n a).ncard : ℚ) / (OrderKind.unitCount k a : ℚ)

/-- Brandt quadratic pairing `∑_{a, b} v_a * v_b * H_1(a, b)`. -/
noncomputable def brandtQuad1 (k : OrderKind) (n : ℕ) : ℚ :=
  ∑ a : Fin (OrderKind.classNum k), ∑ b : Fin (OrderKind.classNum k),
    embVec k n a * embVec k n b * (OrderKind.H1 k a b : ℚ)

/-- Brandt quadratic pairing `∑_{a, b} v_a * v_b * H_5(a, b)`. -/
noncomputable def brandtQuad5 (k : OrderKind) (n : ℕ) : ℚ :=
  ∑ a : Fin (OrderKind.classNum k), ∑ b : Fin (OrderKind.classNum k),
    embVec k n a * embVec k n b * (OrderKind.H5 k a b : ℚ)

private lemma sum_univ_Rw (f : Fin (OrderKind.classNum .Rw) → ℚ) :
    ∑ a : Fin (OrderKind.classNum .Rw), f a = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin (OrderKind.classNum .Rw))) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma sum_univ_Rs2 (f : Fin (OrderKind.classNum .Rs2) → ℚ) :
    ∑ a : Fin (OrderKind.classNum .Rs2), f a = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin (OrderKind.classNum .Rs2))) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma sum_univ_Rs10 (f : Fin (OrderKind.classNum .Rs10) → ℚ) :
    ∑ a : Fin (OrderKind.classNum .Rs10), f a = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin (OrderKind.classNum .Rs10))) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma sum_univ_Ri (f : Fin (OrderKind.classNum .Ri) → ℚ) :
    ∑ a : Fin (OrderKind.classNum .Ri), f a = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (Fin (OrderKind.classNum .Ri))) = {0, 1, 2, 3} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- Exact Brandt-to-Tunnell identity for `n ≡ 3 (mod 8)` (`R_w`). -/
theorem brandtQuad_Rw_diff {n : ℕ} (hn : n % 8 = 3) :
    2 * (6 * brandtQuad1 .Rw n - brandtQuad5 .Rw n) = ((tunnellOddDiff n : ℚ) ^ 2) / 8 := by
  have hdiff : ((tunnellOddDiff n : ℚ)) =
      4 * (((embSet .Rw n 0).ncard : ℚ) - ((embSet .Rw n 1).ncard : ℚ)) := by
    exact_mod_cast (embDiff_Rw hn).symm
  have h100 : OrderKind.H1 .Rw 0 0 = 6 := by rw [OrderKind.H1_eq_diag]; decide
  have h101 : OrderKind.H1 .Rw 0 1 = 0 := by rw [OrderKind.H1_eq_diag]; decide
  have h110 : OrderKind.H1 .Rw 1 0 = 0 := by rw [OrderKind.H1_eq_diag]; decide
  have h111 : OrderKind.H1 .Rw 1 1 = 2 := by rw [OrderKind.H1_eq_diag]; decide
  have h500 : OrderKind.H5 .Rw 0 0 = 0 := by rw [OrderKind.H5_Rw]; decide
  have h501 : OrderKind.H5 .Rw 0 1 = 12 := by rw [OrderKind.H5_Rw]; decide
  have h510 : OrderKind.H5 .Rw 1 0 = 12 := by rw [OrderKind.H5_Rw]; decide
  have h511 : OrderKind.H5 .Rw 1 1 = 8 := by rw [OrderKind.H5_Rw]; decide
  have hw0 : OrderKind.unitCount .Rw 0 = 6 := by decide
  have hw1 : OrderKind.unitCount .Rw 1 = 2 := by decide
  simp only [brandtQuad1, brandtQuad5, sum_univ_Rw, embVec,
    h100, h101, h110, h111, h500, h501, h510, h511, hw0, hw1, hdiff]
  push_cast
  ring

/-- Exact Brandt-to-Tunnell identity for `n ≡ 1 (mod 8)` (`R_i`). -/
theorem brandtQuad_Ri_diff {n : ℕ} (hn : n % 8 = 1) :
    6 * brandtQuad1 .Ri n - brandtQuad5 .Ri n = ((tunnellOddDiff n : ℚ) ^ 2) / 4 := by
  have hdiff : ((tunnellOddDiff n : ℚ)) =
      2 * (((embSet .Ri n 0).ncard : ℚ) - ((embSet .Ri n 3).ncard : ℚ)) := by
    exact_mod_cast (embDiff_Ri hn).symm
  have h12 : ((embSet .Ri n 1).ncard : ℚ) = ((embSet .Ri n 2).ncard : ℚ) := by
    exact_mod_cast embCard_Ri_1_eq_2 hn
  have h1 : ∀ a b : Fin (OrderKind.classNum .Ri),
      OrderKind.H1 .Ri a b = if a.val = b.val then 4 else 0 := by
    intro a b; rw [OrderKind.H1_eq_diag]; fin_cases a <;> fin_cases b <;> decide
  have hw : ∀ a : Fin (OrderKind.classNum .Ri), OrderKind.unitCount .Ri a = 4 := fun _ => rfl
  have hv0 : ((0 : Fin (OrderKind.classNum .Ri)).val) = 0 := rfl
  have hv1 : ((1 : Fin (OrderKind.classNum .Ri)).val) = 1 := rfl
  have hv2 : ((2 : Fin (OrderKind.classNum .Ri)).val) = 2 := rfl
  have hv3 : ((3 : Fin (OrderKind.classNum .Ri)).val) = 3 := rfl
  simp only [brandtQuad1, brandtQuad5, sum_univ_Ri, embVec, h1, OrderKind.H5_Ri, hw,
    hv0, hv1, hv2, hv3, hdiff, h12]
  norm_num
  ring

/-- Exact Brandt-to-Tunnell identity for `n ≡ 2 (mod 16)` (`R_s2`). -/
theorem brandtQuad_Rs2_diff {n : ℕ} (hn : n % 16 = 2) :
    6 * brandtQuad1 .Rs2 n - brandtQuad5 .Rs2 n = ((tunnellEvenDiff n : ℚ) ^ 2) / 2 := by
  have hdiff : ((tunnellEvenDiff n : ℚ)) =
      2 * (((embSet .Rs2 n 0).ncard : ℚ) - ((embSet .Rs2 n 1).ncard : ℚ)) := by
    exact_mod_cast (embDiff_Rs2 hn).symm
  have h100 : OrderKind.H1 .Rs2 0 0 = 2 := by rw [OrderKind.H1_eq_diag]; decide
  have h101 : OrderKind.H1 .Rs2 0 1 = 0 := by rw [OrderKind.H1_eq_diag]; decide
  have h110 : OrderKind.H1 .Rs2 1 0 = 0 := by rw [OrderKind.H1_eq_diag]; decide
  have h111 : OrderKind.H1 .Rs2 1 1 = 2 := by rw [OrderKind.H1_eq_diag]; decide
  have h500 : OrderKind.H5 .Rs2 0 0 = 4 := by rw [OrderKind.H5_Rs2]; decide
  have h501 : OrderKind.H5 .Rs2 0 1 = 8 := by rw [OrderKind.H5_Rs2]; decide
  have h510 : OrderKind.H5 .Rs2 1 0 = 8 := by rw [OrderKind.H5_Rs2]; decide
  have h511 : OrderKind.H5 .Rs2 1 1 = 4 := by rw [OrderKind.H5_Rs2]; decide
  have hw0 : OrderKind.unitCount .Rs2 0 = 2 := rfl
  have hw1 : OrderKind.unitCount .Rs2 1 = 2 := rfl
  simp only [brandtQuad1, brandtQuad5, sum_univ_Rs2, embVec,
    h100, h101, h110, h111, h500, h501, h510, h511, hw0, hw1, hdiff]
  push_cast
  ring

/-- Exact Brandt-to-Tunnell identity for `n ≡ 10 (mod 16)` (`R_s10`). -/
theorem brandtQuad_Rs10_diff {n : ℕ} (hn : n % 16 = 10) :
    6 * brandtQuad1 .Rs10 n - brandtQuad5 .Rs10 n = ((tunnellEvenDiff n : ℚ) ^ 2) / 2 := by
  have hdiff : ((tunnellEvenDiff n : ℚ)) =
      2 * (((embSet .Rs10 n 0).ncard : ℚ) - ((embSet .Rs10 n 1).ncard : ℚ)) := by
    exact_mod_cast (embDiff_Rs10 hn).symm
  have h100 : OrderKind.H1 .Rs10 0 0 = 2 := by rw [OrderKind.H1_eq_diag]; decide
  have h101 : OrderKind.H1 .Rs10 0 1 = 0 := by rw [OrderKind.H1_eq_diag]; decide
  have h110 : OrderKind.H1 .Rs10 1 0 = 0 := by rw [OrderKind.H1_eq_diag]; decide
  have h111 : OrderKind.H1 .Rs10 1 1 = 2 := by rw [OrderKind.H1_eq_diag]; decide
  have h500 : OrderKind.H5 .Rs10 0 0 = 4 := by rw [OrderKind.H5_Rs10]; decide
  have h501 : OrderKind.H5 .Rs10 0 1 = 8 := by rw [OrderKind.H5_Rs10]; decide
  have h510 : OrderKind.H5 .Rs10 1 0 = 8 := by rw [OrderKind.H5_Rs10]; decide
  have h511 : OrderKind.H5 .Rs10 1 1 = 4 := by rw [OrderKind.H5_Rs10]; decide
  have hw0 : OrderKind.unitCount .Rs10 0 = 2 := rfl
  have hw1 : OrderKind.unitCount .Rs10 1 = 2 := rfl
  simp only [brandtQuad1, brandtQuad5, sum_univ_Rs10, embVec,
    h100, h101, h110, h111, h500, h501, h510, h511, hw0, hw1, hdiff]
  push_cast
  ring

end Conjectures.MathEncyclopedia.TunnellConverseOdd
