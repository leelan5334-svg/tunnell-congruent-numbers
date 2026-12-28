import Conjectures.MathEncyclopedia.TunnellConverseOdd.Hurwitz

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
# The Four Discriminant-32 Hurwitz Suborders and Mod-8 Orientation Targets

We define `OrderKind` (`Rw, Ri, Rs2, Rs10`), prove the double-coset decomposition
`R_u \ (ℋ/4ℋ)^× / ℋ^×`, compute the exact `H_1` and `H_5` Brandt matrices, and establish the
mod-8 orientation targets `inTarget8` together with their lift invariance, `O_a^×`-invariance,
and explicit `(b, c, d) mod 8` characterizations.
-/

/-- The four Hurwitz suborders `R = ℤ[gen] + 4ℋ` of discriminant 32 for `n ≡ 3, 1, 2, 10 (mod 16)`. -/
inductive OrderKind
  | Rw
  | Ri
  | Rs2
  | Rs10
  deriving DecidableEq

namespace OrderKind

/-- Generator of the order `R = ℤ[gen] + 4ℋ`. -/
def gen : OrderKind → Hurwitz
  | Rw => ⟨0, 0, 0, 1⟩
  | Ri => ⟨0, 1, 0, 0⟩
  | Rs2 => ⟨0, 1, 1, 0⟩
  | Rs10 => ⟨0, 1, 3, 0⟩

/-- Membership predicate for `R / 4ℋ ⊂ HurwitzMod 4` via explicit linear equations. -/
def inR4 : OrderKind → HurwitzMod 4 → Bool
  | Rw, x => decide (x.c1 = 0 ∧ x.c2 = 0)
  | Ri, x => decide (x.c2 = 0 ∧ x.c3 = 0)
  | Rs2, x => decide (x.c1 = x.c2 ∧ x.c3 = 0)
  | Rs10, x => decide (x.c1 + x.c2 = 0 ∧ x.c3 = 0)

/-- Membership predicate for `R / 8ℋ ⊂ HurwitzMod 8`. -/
def inR8 (k : OrderKind) (x : HurwitzMod 8) : Bool :=
  inR4 k (HurwitzMod.proj8to4 x)

lemma inR4_one (k : OrderKind) : inR4 k 1 = true := by
  cases k <;> decide

lemma inR4_add (k : OrderKind) {x y : HurwitzMod 4}
    (hx : inR4 k x = true) (hy : inR4 k y = true) : inR4 k (x + y) = true := by
  cases k <;> simp only [inR4, decide_eq_true_eq] at hx hy ⊢
  · exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  · exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  · exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  · exact ⟨by simp only [HurwitzMod.add_c1, HurwitzMod.add_c2]; linear_combination hx.1 + hy.1,
      by simp [hx.2, hy.2]⟩

lemma inR4_neg (k : OrderKind) {x : HurwitzMod 4} (hx : inR4 k x = true) :
    inR4 k (-x) = true := by
  cases k <;> simp only [inR4, decide_eq_true_eq] at hx ⊢
  · exact ⟨by simp [hx.1], by simp [hx.2]⟩
  · exact ⟨by simp [hx.1], by simp [hx.2]⟩
  · exact ⟨by simp [hx.1], by simp [hx.2]⟩
  · exact ⟨by simp only [HurwitzMod.neg_c1, HurwitzMod.neg_c2]; linear_combination -hx.1,
      by simp [hx.2]⟩

lemma inR4_mul (k : OrderKind) {x y : HurwitzMod 4}
    (hx : inR4 k x = true) (hy : inR4 k y = true) : inR4 k (x * y) = true := by
  cases k <;> simp only [inR4, decide_eq_true_eq] at hx hy ⊢
  · rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
    constructor <;> simp [hx1, hx2, hy1, hy2]
  · rcases hx with ⟨hx2, hx3⟩; rcases hy with ⟨hy2, hy3⟩
    constructor <;> simp [hx2, hx3, hy2, hy3]
  · rcases hx with ⟨hx12, hx3⟩; rcases hy with ⟨hy12, hy3⟩
    constructor
    · simp only [HurwitzMod.mul_c1, HurwitzMod.mul_c2, hx3, hy3, hx12, hy12]; ring
    · simp only [HurwitzMod.mul_c3, hx3, hy3, hx12, hy12]; ring
  · rcases hx with ⟨hx12, hx3⟩; rcases hy with ⟨hy12, hy3⟩
    have hx2 : x.c2 = -x.c1 := eq_neg_of_add_eq_zero_right hx12
    have hy2 : y.c2 = -y.c1 := eq_neg_of_add_eq_zero_right hy12
    constructor
    · simp only [HurwitzMod.mul_c1, HurwitzMod.mul_c2, hx3, hy3, hx2, hy2]; ring
    · simp only [HurwitzMod.mul_c3, hx3, hy3, hx2, hy2]; ring

lemma inR4_invMod4 (k : OrderKind) {x : HurwitzMod 4}
    (hx : inR4 k x = true) : inR4 k (HurwitzMod.invMod4 x) = true := by
  cases k <;> simp only [inR4, decide_eq_true_eq] at hx ⊢ <;>
    simp only [HurwitzMod.invMod4, HurwitzMod.smulZ, HurwitzMod.conj]
  · exact ⟨by simp [hx.1], by simp [hx.2]⟩
  · exact ⟨by simp [hx.1], by simp [hx.2]⟩
  · exact ⟨by simp [hx.1], by simp [hx.2]⟩
  · exact ⟨by linear_combination -x.norm * hx.1, by simp [hx.2]⟩

lemma inR4_iff_span (k : OrderKind) (x : HurwitzMod 4) :
    inR4 k x = true ↔ ∃ a b : ZMod 4,
      x = HurwitzMod.ofScalar a + HurwitzMod.smulZ b (HurwitzMod.ofHurwitz 4 (gen k)) := by
  cases k <;> simp only [inR4, decide_eq_true_eq, gen, HurwitzMod.ofHurwitz,
    HurwitzMod.ofScalar, HurwitzMod.smulZ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x.c0, x.c3, by apply HurwitzMod.ext <;> simp [h1, h2]⟩
    · rintro ⟨a, b, rfl⟩; simp
  · constructor
    · rintro ⟨h2, h3⟩
      exact ⟨x.c0, x.c1, by apply HurwitzMod.ext <;> simp [h2, h3]⟩
    · rintro ⟨a, b, rfl⟩; simp
  · constructor
    · rintro ⟨h12, h3⟩
      exact ⟨x.c0, x.c1, by apply HurwitzMod.ext <;> simp [h12, h3]⟩
    · rintro ⟨a, b, rfl⟩; simp
  · constructor
    · rintro ⟨h12, h3⟩
      have h2 : x.c2 = x.c1 * 3 := by
        have h4 : (3 : ZMod 4) = -1 := by decide
        rw [h4]; linear_combination h12
      refine ⟨x.c0, x.c1, ?_⟩
      apply HurwitzMod.ext <;> simp [h2, h3]
    · rintro ⟨a, b, rfl⟩
      have h4 : (1 : ZMod 4) + 3 = 0 := by decide
      constructor
      · simp; linear_combination b * h4
      · simp

/-- Duplicate-free list of units `R_u = (R / 4ℋ)^× ⊂ HurwitzMod 4`. -/
def RuList (k : OrderKind) : List (HurwitzMod 4) :=
  ([0, 1, 2, 3] : List (ZMod 4)).flatMap (fun a =>
    ([0, 1, 2, 3] : List (ZMod 4)).map (fun b =>
      HurwitzMod.ofScalar a + HurwitzMod.smulZ b (HurwitzMod.ofHurwitz 4 (gen k))))
    |>.filter (fun x => decide (HurwitzMod.IsOddNorm4 x))

lemma RuList_nodup (k : OrderKind) : (RuList k).Nodup := by
  cases k <;> decide

/-- Unit subgroup `R_u = (R / 4ℋ)^× ⊂ HurwitzMod 4`. -/
def RuFinset (k : OrderKind) : Finset (HurwitzMod 4) := ⟨RuList k, RuList_nodup k⟩

lemma mem_RuFinset_iff (k : OrderKind) (x : HurwitzMod 4) :
    x ∈ RuFinset k ↔ inR4 k x = true ∧ HurwitzMod.IsOddNorm4 x := by
  have h4mem : ∀ a : ZMod 4, a ∈ ([0, 1, 2, 3] : List (ZMod 4)) := by decide
  change x ∈ RuList k ↔ _
  rw [RuList, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, inR4_iff_span]
  constructor
  · rintro ⟨⟨a, _, hx⟩, ho⟩
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact ⟨⟨a, b, rfl⟩, ho⟩
  · rintro ⟨⟨a, b, rfl⟩, ho⟩
    exact ⟨⟨a, h4mem a, List.mem_map.mpr ⟨b, h4mem b, rfl⟩⟩, ho⟩

lemma card_RuFinset : ∀ k : OrderKind, (RuFinset k).card = match k with
    | Rw => 12 | Ri => 8 | Rs2 => 8 | Rs10 => 8 := by
  intro k; change (RuList k).length = _; cases k <;> decide

/-- Class number `h(R)` of each discriminant-32 Hurwitz suborder. -/
def classNum : OrderKind → ℕ
  | Rw => 2
  | Ri => 4
  | Rs2 => 2
  | Rs10 => 2

/-- Canonical double-coset representatives in `HurwitzMod 8` (all with `g_0 = 1`). -/
def rep8 : (k : OrderKind) → Fin (classNum k) → HurwitzMod 8
  | Rw, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | Rw, ⟨1, _⟩ => ⟨0, 0, 1, 1⟩
  | Ri, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | Ri, ⟨1, _⟩ => ⟨0, 0, 1, 1⟩
  | Ri, ⟨2, _⟩ => ⟨0, 1, 0, 1⟩
  | Ri, ⟨3, _⟩ => ⟨0, 1, 2, 0⟩
  | Rs2, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | Rs2, ⟨1, _⟩ => ⟨0, 1, 0, 1⟩
  | Rs10, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | Rs10, ⟨1, _⟩ => ⟨0, 0, 1, 1⟩

/-- Canonical double-coset representatives in `HurwitzMod 4`. -/
def rep4 (k : OrderKind) (a : Fin (classNum k)) : HurwitzMod 4 :=
  HurwitzMod.proj8to4 (rep8 k a)

lemma rep8_isOddNorm (k : OrderKind) (a : Fin (classNum k)) :
    HurwitzMod.IsOddNorm8 (rep8 k a) := by
  cases k <;> fin_cases a <;> decide

lemma rep4_isOddNorm (k : OrderKind) (a : Fin (classNum k)) :
    HurwitzMod.IsOddNorm4 (rep4 k a) :=
  (HurwitzMod.isOddNorm8_iff_proj _).mp (rep8_isOddNorm k a)

/-- Unit counts `w_a = |O_a^×|` for each ideal class `a`. -/
def unitCount : (k : OrderKind) → Fin (classNum k) → ℕ
  | Rw, ⟨0, _⟩ => 6
  | Rw, ⟨1, _⟩ => 2
  | Ri, _ => 4
  | Rs2, _ => 2
  | Rs10, _ => 2

lemma unitCount_pos (k : OrderKind) (a : Fin (classNum k)) : 0 < unitCount k a := by
  cases k <;> fin_cases a <;> decide

/-- Membership in `Hom_R(I_a, I_b) = { y ∈ ℋ | g_a * mod4 y * g_b⁻¹ ∈ R4 }`. -/
def inHom (k : OrderKind) (a b : Fin (classNum k)) (y : Hurwitz) : Bool :=
  inR4 k (rep4 k a * HurwitzMod.ofHurwitz 4 y * HurwitzMod.invMod4 (rep4 k b))

/-- Exact `H_1(a, b) = #{ y ∈ ℋ^× | y ∈ Hom_R(I_a, I_b) }`. -/
def H1 (k : OrderKind) (a b : Fin (classNum k)) : ℕ :=
  (Hurwitz.unitsFinset.filter (fun y => inHom k a b y = true)).card

/-- Exact `H_5(a, b) = #{ y ∈ ℋ | N(y) = 5, y ∈ Hom_R(I_a, I_b) }`. -/
def H5 (k : OrderKind) (a b : Fin (classNum k)) : ℕ :=
  (Hurwitz.norm5Finset.filter (fun y => inHom k a b y = true)).card

private lemma card_filter_mk (L : List Hurwitz) (hnd : L.Nodup) (p : Hurwitz → Bool) :
    ((⟨L, hnd⟩ : Finset Hurwitz).filter (fun y => p y = true)).card = L.countP p := by
  change (Multiset.filter (fun y => p y = true) (L : Multiset Hurwitz)).card = L.countP p
  rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  congr 1
  have hp : (fun y => decide (p y = true)) = p := by
    funext y
    cases p y <;> rfl
  rw [hp]

lemma H1_eq_countP (k : OrderKind) (a b : Fin (classNum k)) :
    H1 k a b = Hurwitz.unitsList.countP (inHom k a b) :=
  card_filter_mk Hurwitz.unitsList Hurwitz.unitsList_nodup (inHom k a b)

lemma H5_eq_countP (k : OrderKind) (a b : Fin (classNum k)) :
    H5 k a b = Hurwitz.norm5List.countP (inHom k a b) :=
  card_filter_mk Hurwitz.norm5List Hurwitz.norm5List_nodup (inHom k a b)

lemma H1_eq_diag (k : OrderKind) (a b : Fin (classNum k)) :
    H1 k a b = if a = b then unitCount k a else 0 := by
  rw [H1_eq_countP]
  cases k <;> fin_cases a <;> fin_cases b <;> decide

lemma H5_Rw : ∀ a b : Fin (classNum Rw), H5 Rw a b =
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 12 | 1, 0 => 12 | _, _ => 8 := by
  intro a b; rw [H5_eq_countP, Hurwitz.countP_norm5List]; fin_cases a <;> fin_cases b <;> decide

lemma H5_Ri : ∀ a b : Fin (classNum Ri), H5 Ri a b =
    match a.val, b.val with
    | 0, 0 => 8  | 0, 3 => 16
    | 1, 1 => 8  | 1, 2 => 16
    | 2, 1 => 16 | 2, 2 => 8
    | 3, 0 => 16 | 3, 3 => 8
    | _, _ => 0 := by
  intro a b; rw [H5_eq_countP, Hurwitz.countP_norm5List]; fin_cases a <;> fin_cases b <;> decide

lemma H5_Rs2 : ∀ a b : Fin (classNum Rs2), H5 Rs2 a b =
    if a = b then 4 else 8 := by
  intro a b; rw [H5_eq_countP, Hurwitz.countP_norm5List]; fin_cases a <;> fin_cases b <;> decide

lemma H5_Rs10 : ∀ a b : Fin (classNum Rs10), H5 Rs10 a b =
    if a = b then 4 else 8 := by
  intro a b; rw [H5_eq_countP, Hurwitz.countP_norm5List]; fin_cases a <;> fin_cases b <;> decide

/-! ### Exhaustiveness and Disjointness of Double Cosets `R_u \ (ℋ/4ℋ)^× / ℋ^×` -/

/-- The double coset `R_u * g_a * U_4 ⊆ (HurwitzMod 4)^×`. -/
def doubleCoset (k : OrderKind) (a : Fin (classNum k)) : Finset (HurwitzMod 4) :=
  ((RuFinset k) ×ˢ Hurwitz.unitsFinset).image
    (fun p => p.1 * rep4 k a * HurwitzMod.ofHurwitz 4 p.2)

lemma doubleCoset_subset_units4 (k : OrderKind) (a : Fin (classNum k)) :
    doubleCoset k a ⊆ HurwitzMod.units4Finset := by
  intro x hx
  simp only [doubleCoset, Finset.mem_image, Finset.mem_product] at hx
  rcases hx with ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
  simp only [HurwitzMod.units4Finset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hr' : HurwitzMod.IsOddNorm4 r := ((mem_RuFinset_iff k r).mp hr).2
  have hu' : HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 u) := by
    rw [HurwitzMod.IsOddNorm4, HurwitzMod.ofHurwitz_norm,
      (Hurwitz.mem_unitsFinset_iff u).mp hu]
    decide
  exact HurwitzMod.isOddNorm4_mul (HurwitzMod.isOddNorm4_mul hr' (rep4_isOddNorm k a)) hu'

lemma doubleCoset_disjoint (k : OrderKind) {a b : Fin (classNum k)} (hab : a ≠ b) :
    Disjoint (doubleCoset k a) (doubleCoset k b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  simp only [doubleCoset, Finset.mem_image, Finset.mem_product] at hxa hxb
  rcases hxa with ⟨⟨r1, u1⟩, ⟨hr1, hu1⟩, rfl⟩
  rcases hxb with ⟨⟨r2, u2⟩, ⟨hr2, hu2⟩, heq⟩
  have hr1' := (mem_RuFinset_iff k r1).mp hr1
  have hr2' := (mem_RuFinset_iff k r2).mp hr2
  have hu1_norm : u1.norm = 1 := (Hurwitz.mem_unitsFinset_iff u1).mp hu1
  have hu2_norm : u2.norm = 1 := (Hurwitz.mem_unitsFinset_iff u2).mp hu2
  have hu2_inv : u2 * u2.conj = 1 := by rw [Hurwitz.mul_conj, hu2_norm]; rfl
  have h12 : rep4 k a * HurwitzMod.ofHurwitz 4 (u1 * u2.conj) *
      HurwitzMod.invMod4 (rep4 k b) = HurwitzMod.invMod4 r1 * r2 := by
    have hmul : r1 * rep4 k a * HurwitzMod.ofHurwitz 4 u1 *
        HurwitzMod.ofHurwitz 4 u2.conj * HurwitzMod.invMod4 (rep4 k b) =
        r2 * rep4 k b * HurwitzMod.ofHurwitz 4 u2 *
        HurwitzMod.ofHurwitz 4 u2.conj * HurwitzMod.invMod4 (rep4 k b) := by
      rw [heq]
    have hlhs : HurwitzMod.ofHurwitz 4 u1 * HurwitzMod.ofHurwitz 4 u2.conj =
        HurwitzMod.ofHurwitz 4 (u1 * u2.conj) := (map_mul _ _ _).symm
    have hrhs : HurwitzMod.ofHurwitz 4 u2 * HurwitzMod.ofHurwitz 4 u2.conj = 1 := by
      rw [← map_mul, hu2_inv, map_one]
    have hstep : r1 * (rep4 k a * HurwitzMod.ofHurwitz 4 (u1 * u2.conj) *
        HurwitzMod.invMod4 (rep4 k b)) = r2 := by
      calc r1 * (rep4 k a * HurwitzMod.ofHurwitz 4 (u1 * u2.conj) *
              HurwitzMod.invMod4 (rep4 k b))
          = r1 * rep4 k a * HurwitzMod.ofHurwitz 4 u1 *
              HurwitzMod.ofHurwitz 4 u2.conj * HurwitzMod.invMod4 (rep4 k b) := by
            rw [← hlhs]; simp [mul_assoc]
        _ = r2 * rep4 k b * HurwitzMod.ofHurwitz 4 u2 *
              HurwitzMod.ofHurwitz 4 u2.conj * HurwitzMod.invMod4 (rep4 k b) := hmul
        _ = r2 * (rep4 k b * HurwitzMod.invMod4 (rep4 k b)) := by
            simp only [mul_assoc]; rw [← mul_assoc (HurwitzMod.ofHurwitz 4 u2), hrhs, one_mul]
        _ = r2 := by rw [HurwitzMod.mul_invMod4 (rep4_isOddNorm k b), mul_one]
    calc rep4 k a * HurwitzMod.ofHurwitz 4 (u1 * u2.conj) * HurwitzMod.invMod4 (rep4 k b)
        = HurwitzMod.invMod4 r1 * (r1 * (rep4 k a * HurwitzMod.ofHurwitz 4 (u1 * u2.conj) *
            HurwitzMod.invMod4 (rep4 k b))) := by
          rw [← mul_assoc, HurwitzMod.invMod4_mul hr1'.2, one_mul]
      _ = HurwitzMod.invMod4 r1 * r2 := by rw [hstep]
  have hmem : u1 * u2.conj ∈ Hurwitz.unitsFinset.filter (fun y => inHom k a b y = true) := by
    rw [Finset.mem_filter, Hurwitz.mem_unitsFinset_iff]
    refine ⟨by rw [Hurwitz.norm_mul, Hurwitz.norm_conj, hu1_norm, hu2_norm]; ring, ?_⟩
    rw [inHom, h12]
    exact inR4_mul k (inR4_invMod4 k hr1'.1) hr2'.1
  have hpos : 0 < H1 k a b := Finset.card_pos.mpr ⟨_, hmem⟩
  simp [H1_eq_diag, hab] at hpos

lemma card_doubleCoset_mul_unitCount (k : OrderKind) (a : Fin (classNum k)) :
    (doubleCoset k a).card * unitCount k a = (RuFinset k).card * 24 := by
  let f : HurwitzMod 4 × Hurwitz → HurwitzMod 4 :=
    fun p => p.1 * rep4 k a * HurwitzMod.ofHurwitz 4 p.2
  have htot : ((RuFinset k) ×ˢ Hurwitz.unitsFinset).card = (RuFinset k).card * 24 := by
    rw [Finset.card_product, Hurwitz.card_unitsFinset]
  rw [← htot]
  have hfib : ∀ x ∈ doubleCoset k a,
      (((RuFinset k) ×ˢ Hurwitz.unitsFinset).filter (fun p => f p = x)).card = unitCount k a := by
    intro x hx
    simp only [doubleCoset, Finset.mem_image, Finset.mem_product] at hx
    rcases hx with ⟨⟨r0, u0⟩, ⟨hr0, hu0⟩, rfl⟩
    have hr0' := (mem_RuFinset_iff k r0).mp hr0
    have hu0_norm : u0.norm = 1 := (Hurwitz.mem_unitsFinset_iff u0).mp hu0
    have hu0_inv : u0 * u0.conj = 1 := by rw [Hurwitz.mul_conj, hu0_norm]; rfl
    have hu0_inv' : u0.conj * u0 = 1 := by rw [Hurwitz.conj_mul_self, hu0_norm]; rfl
    have hdiag : unitCount k a = H1 k a a := by simp [H1_eq_diag]
    rw [hdiag, H1]
    refine Finset.card_bij (fun p _ => p.2 * u0.conj) ?_ ?_ ?_
    · intro ⟨r, u⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨hr, hu⟩, hfeq⟩
      have hr' := (mem_RuFinset_iff k r).mp hr
      have hu_norm : u.norm = 1 := (Hurwitz.mem_unitsFinset_iff u).mp hu
      refine ⟨(Hurwitz.mem_unitsFinset_iff _).mpr
        (by rw [Hurwitz.norm_mul, Hurwitz.norm_conj, hu_norm, hu0_norm]; ring), ?_⟩
      have h12 : rep4 k a * HurwitzMod.ofHurwitz 4 (u * u0.conj) *
          HurwitzMod.invMod4 (rep4 k a) = HurwitzMod.invMod4 r * r0 := by
        have hstep : r * (rep4 k a * HurwitzMod.ofHurwitz 4 (u * u0.conj) *
            HurwitzMod.invMod4 (rep4 k a)) = r0 := by
          calc r * (rep4 k a * HurwitzMod.ofHurwitz 4 (u * u0.conj) *
                  HurwitzMod.invMod4 (rep4 k a))
              = f (r, u) * HurwitzMod.ofHurwitz 4 u0.conj * HurwitzMod.invMod4 (rep4 k a) := by
                simp only [f, map_mul, mul_assoc]
            _ = f (r0, u0) * HurwitzMod.ofHurwitz 4 u0.conj * HurwitzMod.invMod4 (rep4 k a) := by
                rw [hfeq]
            _ = r0 * (rep4 k a * (HurwitzMod.ofHurwitz 4 (u0 * u0.conj) *
                  HurwitzMod.invMod4 (rep4 k a))) := by
                simp only [f, map_mul, mul_assoc]
            _ = r0 := by
                rw [hu0_inv, map_one, one_mul, HurwitzMod.mul_invMod4 (rep4_isOddNorm k a), mul_one]
        calc rep4 k a * HurwitzMod.ofHurwitz 4 (u * u0.conj) * HurwitzMod.invMod4 (rep4 k a)
            = HurwitzMod.invMod4 r * (r * (rep4 k a * HurwitzMod.ofHurwitz 4 (u * u0.conj) *
                HurwitzMod.invMod4 (rep4 k a))) := by
              rw [← mul_assoc, HurwitzMod.invMod4_mul hr'.2, one_mul]
          _ = HurwitzMod.invMod4 r * r0 := by rw [hstep]
      rw [inHom, h12]
      exact inR4_mul k (inR4_invMod4 k hr'.1) hr0'.1
    · intro ⟨r1, u1⟩ hp1 ⟨r2, u2⟩ hp2 hu_eq
      simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have hu : u1 = u2 := by
        calc u1 = u1 * (u0.conj * u0) := by rw [hu0_inv', mul_one]
          _ = (u1 * u0.conj) * u0 := (mul_assoc _ _ _).symm
          _ = (u2 * u0.conj) * u0 := by rw [hu_eq]
          _ = u2 := by rw [mul_assoc, hu0_inv', mul_one]
      have hfeq : f (r1, u1) = f (r2, u1) := hp1.2.trans (by rw [hu]; exact hp2.2.symm)
      have hu1_norm : u1.norm = 1 := (Hurwitz.mem_unitsFinset_iff u1).mp hp1.1.2
      have hu1_odd : HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 u1) := by
        rw [HurwitzMod.IsOddNorm4, HurwitzMod.ofHurwitz_norm, hu1_norm]; decide
      set t := rep4 k a * HurwitzMod.ofHurwitz 4 u1
      have ht_odd : HurwitzMod.IsOddNorm4 t := HurwitzMod.isOddNorm4_mul (rep4_isOddNorm k a) hu1_odd
      have hrt : r1 * t = r2 * t := by simpa only [f, t, mul_assoc] using hfeq
      have hr : r1 = r2 := by
        calc r1 = r1 * (t * HurwitzMod.invMod4 t) := by rw [HurwitzMod.mul_invMod4 ht_odd, mul_one]
          _ = (r1 * t) * HurwitzMod.invMod4 t := (mul_assoc _ _ _).symm
          _ = (r2 * t) * HurwitzMod.invMod4 t := by rw [hrt]
          _ = r2 := by rw [mul_assoc, HurwitzMod.mul_invMod4 ht_odd, mul_one]
      exact Prod.ext hr hu
    · intro y hy
      simp only [Finset.mem_filter] at hy
      have hy_norm : y.norm = 1 := (Hurwitz.mem_unitsFinset_iff y).mp hy.1
      have hy_odd : HurwitzMod.IsOddNorm4 (HurwitzMod.ofHurwitz 4 y) := by
        rw [HurwitzMod.IsOddNorm4, HurwitzMod.ofHurwitz_norm, hy_norm]; decide
      let r1 : HurwitzMod 4 :=
        r0 * HurwitzMod.invMod4 (rep4 k a * HurwitzMod.ofHurwitz 4 y * HurwitzMod.invMod4 (rep4 k a))
      have hr1_in : inR4 k r1 = true := inR4_mul k hr0'.1 (inR4_invMod4 k hy.2)
      have hr1_odd : HurwitzMod.IsOddNorm4 r1 :=
        HurwitzMod.isOddNorm4_mul hr0'.2
          (HurwitzMod.isOddNorm4_invMod4
            (HurwitzMod.isOddNorm4_mul
              (HurwitzMod.isOddNorm4_mul (rep4_isOddNorm k a) hy_odd)
              (HurwitzMod.isOddNorm4_invMod4 (rep4_isOddNorm k a))))
      refine ⟨(r1, y * u0), ?_, by rw [mul_assoc, hu0_inv, mul_one]⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(mem_RuFinset_iff k r1).mpr ⟨hr1_in, hr1_odd⟩,
        (Hurwitz.mem_unitsFinset_iff _).mpr (by rw [Hurwitz.norm_mul, hy_norm, hu0_norm]; ring)⟩, ?_⟩
      simp only [f, r1, map_mul]
      set w := rep4 k a * HurwitzMod.ofHurwitz 4 y * HurwitzMod.invMod4 (rep4 k a)
      have hw_odd : HurwitzMod.IsOddNorm4 w :=
        HurwitzMod.isOddNorm4_mul
          (HurwitzMod.isOddNorm4_mul (rep4_isOddNorm k a) hy_odd)
          (HurwitzMod.isOddNorm4_invMod4 (rep4_isOddNorm k a))
      have hw_mul : w * rep4 k a = rep4 k a * HurwitzMod.ofHurwitz 4 y := by
        simp only [w, mul_assoc, HurwitzMod.invMod4_mul (rep4_isOddNorm k a), mul_one]
      calc r0 * HurwitzMod.invMod4 w * rep4 k a *
              (HurwitzMod.ofHurwitz 4 y * HurwitzMod.ofHurwitz 4 u0)
          = r0 * HurwitzMod.invMod4 w * (w * rep4 k a) * HurwitzMod.ofHurwitz 4 u0 := by
            rw [hw_mul]; simp [mul_assoc]
        _ = r0 * (HurwitzMod.invMod4 w * w) * rep4 k a * HurwitzMod.ofHurwitz 4 u0 := by
            simp [mul_assoc]
        _ = r0 * rep4 k a * HurwitzMod.ofHurwitz 4 u0 := by
            rw [HurwitzMod.invMod4_mul hw_odd, mul_one]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := doubleCoset k a)
    (by intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Every unit `x ∈ (ℋ/4ℋ)^×` lies in a unique double coset `R_u * g_a * ℋ^×`. -/
theorem existsUnique_doubleCoset (k : OrderKind) {x : HurwitzMod 4}
    (hx : HurwitzMod.IsOddNorm4 x) :
    ∃! a : Fin (classNum k), x ∈ doubleCoset k a := by
  have hunion : (Finset.univ.biUnion (doubleCoset k)) = HurwitzMod.units4Finset := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨a, _, hya⟩
      exact doubleCoset_subset_units4 k a hya
    · rw [Finset.card_biUnion (fun a _ b _ hab => doubleCoset_disjoint k hab),
        HurwitzMod.card_units4Finset]
      have hcard_each : ∀ a : Fin (classNum k),
          (doubleCoset k a).card = ((RuFinset k).card * 24) / unitCount k a := by
        intro a
        have h := card_doubleCoset_mul_unitCount k a
        rw [← h, Nat.mul_div_cancel _ (unitCount_pos k a)]
      simp_rw [hcard_each, card_RuFinset]
      cases k <;> decide
  have hx_mem : x ∈ Finset.univ.biUnion (doubleCoset k) := by
    rw [hunion]; simp [HurwitzMod.units4Finset, hx]
  rcases Finset.mem_biUnion.mp hx_mem with ⟨a, _, hxa⟩
  refine ⟨a, hxa, fun b hxb => ?_⟩
  by_contra hba
  exact Finset.disjoint_left.mp (doubleCoset_disjoint k hba) hxb hxa

/-! ### Mod-8 Orientation Orbits `orb8List` and `inTarget8` -/

/-- Canonical local generator `ι_2(θ) mod 8` for each order and odd parameter `s : ZMod 8`. -/
def targ8 : OrderKind → ZMod 8 → HurwitzMod 8
  | Rw, s => ⟨(((1 - (s.val : ℤ)) / 2 : ℤ) : ZMod 8), 0, 0, s⟩
  | Ri, s => ⟨0, s, 0, 0⟩
  | Rs2, s => ⟨0, s, s, 0⟩
  | Rs10, s => ⟨0, s, 3 * s, 0⟩

/-- Helper `w ↦ 4 * w` lifting `HurwitzMod 2` into `4 * HurwitzMod 8`. -/
def fourMul (w : HurwitzMod 2) : HurwitzMod 8 :=
  ⟨4 * (w.c0.val : ZMod 8), 4 * (w.c1.val : ZMod 8),
   4 * (w.c2.val : ZMod 8), 4 * (w.c3.val : ZMod 8)⟩

lemma one_add_fourMul_sq (w : HurwitzMod 2) :
    (1 + fourMul w) * (1 + fourMul w) = 1 := by
  have h16 : ∀ a b : ZMod 2, (4 * (a.val : ZMod 8)) * (4 * (b.val : ZMod 8)) = 0 := by decide
  have h8 : ∀ a : ZMod 2, 4 * (a.val : ZMod 8) + 4 * (a.val : ZMod 8) = 0 := by decide
  have hmul0 : fourMul w * fourMul w = 0 := by
    apply HurwitzMod.ext <;> simp only [fourMul, HurwitzMod.mul_c0, HurwitzMod.mul_c1, HurwitzMod.mul_c2,
      HurwitzMod.mul_c3, HurwitzMod.zero_c0, HurwitzMod.zero_c1, HurwitzMod.zero_c2,
      HurwitzMod.zero_c3, h16] <;> ring
  have h2 : fourMul w + fourMul w = 0 := by
    apply HurwitzMod.ext <;> simp only [fourMul, HurwitzMod.add_c0, HurwitzMod.add_c1, HurwitzMod.add_c2,
      HurwitzMod.add_c3, HurwitzMod.zero_c0, HurwitzMod.zero_c1, HurwitzMod.zero_c2,
      HurwitzMod.zero_c3, h8]
  calc (1 + fourMul w) * (1 + fourMul w)
      = 1 + (fourMul w + fourMul w) + fourMul w * fourMul w := by noncomm_ring
    _ = 1 := by rw [h2, hmul0, add_zero, add_zero]

private lemma proj8to4_one_add_fourMul (w : HurwitzMod 2) :
    HurwitzMod.proj8to4 (1 + fourMul w) = 1 := by
  have h4 : ∀ a : ZMod 2, HurwitzMod.zmod8to4 (4 * (a.val : ZMod 8)) = 0 := by decide
  have h41 : ∀ a : ZMod 2, HurwitzMod.zmod8to4 (1 + 4 * (a.val : ZMod 8)) = 1 := by decide
  apply HurwitzMod.ext
  · change HurwitzMod.zmod8to4 (1 + 4 * (w.c0.val : ZMod 8)) = 1; exact h41 w.c0
  · change HurwitzMod.zmod8to4 (0 + 4 * (w.c1.val : ZMod 8)) = 0; rw [zero_add]; exact h4 w.c1
  · change HurwitzMod.zmod8to4 (0 + 4 * (w.c2.val : ZMod 8)) = 0; rw [zero_add]; exact h4 w.c2
  · change HurwitzMod.zmod8to4 (0 + 4 * (w.c3.val : ZMod 8)) = 0; rw [zero_add]; exact h4 w.c3

lemma one_add_fourMul_inR8 (k : OrderKind) (w : HurwitzMod 2) :
    inR8 k (1 + fourMul w) = true := by
  rw [inR8, proj8to4_one_add_fourMul, inR4_one]

lemma one_add_fourMul_isOddNorm8 (w : HurwitzMod 2) :
    HurwitzMod.IsOddNorm8 (1 + fourMul w) := by
  rw [HurwitzMod.isOddNorm8_iff_proj, proj8to4_one_add_fourMul]; decide

lemma invMod8_one_add_fourMul (w : HurwitzMod 2) :
    HurwitzMod.invMod8 (1 + fourMul w) = 1 + fourMul w := by
  have h := one_add_fourMul_sq w
  have hodd := one_add_fourMul_isOddNorm8 w
  calc HurwitzMod.invMod8 (1 + fourMul w)
      = HurwitzMod.invMod8 (1 + fourMul w) * 1 := (mul_one _).symm
    _ = HurwitzMod.invMod8 (1 + fourMul w) * ((1 + fourMul w) * (1 + fourMul w)) := by rw [h]
    _ = (HurwitzMod.invMod8 (1 + fourMul w) * (1 + fourMul w)) * (1 + fourMul w) :=
        (mul_assoc _ _ _).symm
    _ = 1 + fourMul w := by rw [HurwitzMod.invMod8_mul hodd, one_mul]

/-- The 16 elements of `HurwitzMod 2` as an explicit list for fast evaluation. -/
private def hurwitzMod2List : List (HurwitzMod 2) :=
  ([0, 1] : List (ZMod 2)).flatMap fun a =>
  ([0, 1] : List (ZMod 2)).flatMap fun b =>
  ([0, 1] : List (ZMod 2)).flatMap fun c =>
  ([0, 1] : List (ZMod 2)).map fun d => ⟨a, b, c, d⟩

private lemma mem_hurwitzMod2List (w : HurwitzMod 2) : w ∈ hurwitzMod2List := by
  rcases w with ⟨a, b, c, d⟩
  revert a b c d; decide

/-- The `R8^×`-conjugacy orbit of `targ8 k s` as a computable list. -/
def orb8List (k : OrderKind) (s : ZMod 8) : List (HurwitzMod 8) :=
  hurwitzMod2List.map (fun w => (1 + fourMul w) * targ8 k s * (1 + fourMul w))

/-- Target list in `HurwitzMod 8` for ideal class `a : Fin (classNum k)`. -/
def target8List (k : OrderKind) (s : ZMod 8) (a : Fin (classNum k)) : List (HurwitzMod 8) :=
  (orb8List k s).map (fun x => HurwitzMod.invMod8 (rep8 k a) * x * rep8 k a)

/-- Boolean membership in the `R8^×`-conjugacy orbit of `targ8 k s`. -/
def inOrb8 (k : OrderKind) (s : ZMod 8) (x : HurwitzMod 8) : Bool :=
  decide (x ∈ orb8List k s)

/-- Boolean membership in the oriented mod-8 target set for class `a`. -/
def inTarget8 (k : OrderKind) (s : ZMod 8) (a : Fin (classNum k)) (x : HurwitzMod 8) : Bool :=
  decide (x ∈ target8List k s a)

lemma inOrb8_iff_exists_r8 (k : OrderKind) (s : ZMod 8) (x : HurwitzMod 8) :
    inOrb8 k s x = true ↔
      ∃ r : HurwitzMod 8, inR8 k r = true ∧ HurwitzMod.IsOddNorm8 r ∧
        HurwitzMod.invMod8 r * targ8 k s * r = x := by
  rw [inOrb8, decide_eq_true_eq]
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
    refine ⟨1 + fourMul w, one_add_fourMul_inR8 k w, one_add_fourMul_isOddNorm8 w, ?_⟩
    rw [invMod8_one_add_fourMul]
  · rintro ⟨r, hr_in, hr_odd, rfl⟩
    have hspan := (inR4_iff_span k (HurwitzMod.proj8to4 r)).mp hr_in
    rcases hspan with ⟨a4, b4, hab4⟩
    let u : HurwitzMod 8 :=
      HurwitzMod.ofScalar (a4.val : ZMod 8) +
        HurwitzMod.smulZ (b4.val : ZMod 8) (HurwitzMod.ofHurwitz 8 (gen k))
    have hu_proj : HurwitzMod.proj8to4 u = HurwitzMod.proj8to4 r := by
      rw [hab4]
      have hcast3 : HurwitzMod.zmod8to4 (3 : ZMod 8) = 3 := by decide
      cases k <;> apply HurwitzMod.ext <;>
        simp [u, gen, HurwitzMod.proj8to4, HurwitzMod.ofScalar,
          HurwitzMod.smulZ, HurwitzMod.ofHurwitz, hcast3]
    have hu_odd : HurwitzMod.IsOddNorm8 u := by
      rw [HurwitzMod.isOddNorm8_iff_proj, hu_proj]
      exact (HurwitzMod.isOddNorm8_iff_proj r).mp hr_odd
    have hu_comm : u * targ8 k s = targ8 k s * u := by
      cases k <;> apply HurwitzMod.ext <;> simp [u, gen, targ8, HurwitzMod.ofScalar, HurwitzMod.smulZ,
        HurwitzMod.ofHurwitz] <;> ring
    have huinv_comm : HurwitzMod.invMod8 u * targ8 k s * u = targ8 k s := by
      rw [mul_assoc, ← hu_comm, ← mul_assoc, HurwitzMod.invMod8_mul hu_odd, one_mul]
    let z : HurwitzMod 8 := HurwitzMod.invMod8 u * r
    have hz_proj : HurwitzMod.proj8to4 z = 1 := by
      simp only [z, map_mul, HurwitzMod.proj8to4_invMod8, hu_proj]
      exact HurwitzMod.invMod4_mul ((HurwitzMod.isOddNorm8_iff_proj r).mp hr_odd)
    have hdiff4 : ∀ v : ZMod 8, HurwitzMod.zmod8to4 v = 0 →
        ∃ d : ZMod 2, v = 4 * (d.val : ZMod 8) := by
      intro v hv
      have hcheck : ∀ v0 : ZMod 8, HurwitzMod.zmod8to4 v0 = 0 →
          v0 = 4 * ((0 : ZMod 2).val : ZMod 8) ∨ v0 = 4 * ((1 : ZMod 2).val : ZMod 8) := by
        decide
      rcases hcheck v hv with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    have hdiff1 : ∀ v : ZMod 8, HurwitzMod.zmod8to4 v = 1 →
        ∃ d : ZMod 2, v = 1 + 4 * (d.val : ZMod 8) := by
      intro v hv
      have hcheck : ∀ v0 : ZMod 8, HurwitzMod.zmod8to4 v0 = 1 →
          v0 = 1 + 4 * ((0 : ZMod 2).val : ZMod 8) ∨ v0 = 1 + 4 * ((1 : ZMod 2).val : ZMod 8) := by
        decide
      rcases hcheck v hv with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨w0, hw0⟩ := hdiff1 z.c0 (congrArg HurwitzMod.c0 hz_proj)
    obtain ⟨w1, hw1⟩ := hdiff4 z.c1 (congrArg HurwitzMod.c1 hz_proj)
    obtain ⟨w2, hw2⟩ := hdiff4 z.c2 (congrArg HurwitzMod.c2 hz_proj)
    obtain ⟨w3, hw3⟩ := hdiff4 z.c3 (congrArg HurwitzMod.c3 hz_proj)
    let w : HurwitzMod 2 := ⟨w0, w1, w2, w3⟩
    have hz_eq : z = 1 + fourMul w := by apply HurwitzMod.ext <;> simp [fourMul, w, hw0, hw1, hw2, hw3]
    have hr_eq : r = u * (1 + fourMul w) := by
      calc r = (u * HurwitzMod.invMod8 u) * r := by rw [HurwitzMod.mul_invMod8 hu_odd, one_mul]
        _ = u * z := mul_assoc _ _ _
        _ = u * (1 + fourMul w) := by rw [hz_eq]
    rw [hr_eq, HurwitzMod.invMod8_mul_eq hu_odd (one_add_fourMul_isOddNorm8 w),
      invMod8_one_add_fourMul]
    have hsimp : (1 + fourMul w) * HurwitzMod.invMod8 u * targ8 k s * (u * (1 + fourMul w)) =
        (1 + fourMul w) * targ8 k s * (1 + fourMul w) := by
      calc (1 + fourMul w) * HurwitzMod.invMod8 u * targ8 k s * (u * (1 + fourMul w))
          = (1 + fourMul w) * (HurwitzMod.invMod8 u * targ8 k s * u) * (1 + fourMul w) := by
            simp [mul_assoc]
        _ = (1 + fourMul w) * targ8 k s * (1 + fourMul w) := by rw [huinv_comm]
    rw [hsimp]
    exact List.mem_map.mpr ⟨w, mem_hurwitzMod2List w, rfl⟩

lemma inOrb8_conj_r8 {k : OrderKind} {s : ZMod 8} {x r : HurwitzMod 8}
    (hr_in : inR8 k r = true) (hr_odd : HurwitzMod.IsOddNorm8 r) :
    inOrb8 k s (HurwitzMod.invMod8 r * x * r) = true ↔ inOrb8 k s x = true := by
  have fwd : ∀ r' : HurwitzMod 8, inR8 k r' = true → HurwitzMod.IsOddNorm8 r' →
      ∀ y, inOrb8 k s y = true → inOrb8 k s (HurwitzMod.invMod8 r' * y * r') = true := by
    intro r' hr'_in hr'_odd y hy
    rcases (inOrb8_iff_exists_r8 k s y).mp hy with ⟨r1, hr1_in, hr1_odd, rfl⟩
    rw [inOrb8_iff_exists_r8]
    refine ⟨r1 * r', ?_, HurwitzMod.isOddNorm8_mul hr1_odd hr'_odd, ?_⟩
    · rw [inR8, map_mul]; exact inR4_mul k hr1_in hr'_in
    · rw [HurwitzMod.invMod8_mul_eq hr1_odd hr'_odd]; simp [mul_assoc]
  constructor
  · intro h
    have hinv_in : inR8 k (HurwitzMod.invMod8 r) = true := by
      rw [inR8, HurwitzMod.proj8to4_invMod8]; exact inR4_invMod4 k hr_in
    have hinv_odd := HurwitzMod.isOddNorm8_invMod8 hr_odd
    have hback := fwd (HurwitzMod.invMod8 r) hinv_in hinv_odd _ h
    have hinv_inv : HurwitzMod.invMod8 (HurwitzMod.invMod8 r) = r := by
      calc HurwitzMod.invMod8 (HurwitzMod.invMod8 r)
          = HurwitzMod.invMod8 (HurwitzMod.invMod8 r) * (HurwitzMod.invMod8 r * r) := by
            rw [HurwitzMod.invMod8_mul hr_odd, mul_one]
        _ = (HurwitzMod.invMod8 (HurwitzMod.invMod8 r) * HurwitzMod.invMod8 r) * r :=
            (mul_assoc _ _ _).symm
        _ = r := by rw [HurwitzMod.invMod8_mul hinv_odd, one_mul]
    have hcancel : HurwitzMod.invMod8 (HurwitzMod.invMod8 r) *
        (HurwitzMod.invMod8 r * x * r) * HurwitzMod.invMod8 r = x := by
      rw [hinv_inv]
      calc r * (HurwitzMod.invMod8 r * x * r) * HurwitzMod.invMod8 r
          = (r * HurwitzMod.invMod8 r) * x * (r * HurwitzMod.invMod8 r) := by simp [mul_assoc]
        _ = x := by rw [HurwitzMod.mul_invMod8 hr_odd, one_mul, mul_one]
    rwa [hcancel] at hback
  · exact fwd r hr_in hr_odd x

/-- Target membership depends only on `rep4 k a` (invariant under all lifts `g` to `HurwitzMod 8`). -/
lemma inTarget8_iff_lift {k : OrderKind} {s : ZMod 8} {a : Fin (classNum k)}
    {g x : HurwitzMod 8} (hg : HurwitzMod.proj8to4 g = rep4 k a) :
    inTarget8 k s a x = true ↔ inOrb8 k s (g * x * HurwitzMod.invMod8 g) = true := by
  have hg_odd : HurwitzMod.IsOddNorm8 g := by
    rw [HurwitzMod.isOddNorm8_iff_proj, hg]; exact rep4_isOddNorm k a
  have ha_odd := rep8_isOddNorm k a
  have hr_in : inR8 k (g * HurwitzMod.invMod8 (rep8 k a)) = true := by
    rw [inR8, map_mul, hg, HurwitzMod.proj8to4_invMod8]
    change inR4 k (rep4 k a * HurwitzMod.invMod4 (rep4 k a)) = true
    rw [HurwitzMod.mul_invMod4 (rep4_isOddNorm k a), inR4_one]
  have hr_odd : HurwitzMod.IsOddNorm8 (g * HurwitzMod.invMod8 (rep8 k a)) :=
    HurwitzMod.isOddNorm8_mul hg_odd (HurwitzMod.isOddNorm8_invMod8 ha_odd)
  have hbase : inTarget8 k s a x = true ↔
      inOrb8 k s (rep8 k a * x * HurwitzMod.invMod8 (rep8 k a)) = true := by
    simp only [inTarget8, target8List, inOrb8, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : rep8 k a * (HurwitzMod.invMod8 (rep8 k a) * y * rep8 k a) *
          HurwitzMod.invMod8 (rep8 k a) = y := by
        calc rep8 k a * (HurwitzMod.invMod8 (rep8 k a) * y * rep8 k a) *
                HurwitzMod.invMod8 (rep8 k a)
            = (rep8 k a * HurwitzMod.invMod8 (rep8 k a)) * y *
                (rep8 k a * HurwitzMod.invMod8 (rep8 k a)) := by simp [mul_assoc]
          _ = y := by rw [HurwitzMod.mul_invMod8 ha_odd, one_mul, mul_one]
      rw [this]; exact hy
    · intro h
      refine ⟨rep8 k a * x * HurwitzMod.invMod8 (rep8 k a), h, ?_⟩
      calc HurwitzMod.invMod8 (rep8 k a) * (rep8 k a * x * HurwitzMod.invMod8 (rep8 k a)) *
              rep8 k a
          = (HurwitzMod.invMod8 (rep8 k a) * rep8 k a) * x *
              (HurwitzMod.invMod8 (rep8 k a) * rep8 k a) := by simp [mul_assoc]
        _ = x := by rw [HurwitzMod.invMod8_mul ha_odd, one_mul, mul_one]
  rw [hbase]
  have hrel : rep8 k a * x * HurwitzMod.invMod8 (rep8 k a) =
      HurwitzMod.invMod8 (g * HurwitzMod.invMod8 (rep8 k a)) *
        (g * x * HurwitzMod.invMod8 g) * (g * HurwitzMod.invMod8 (rep8 k a)) := by
    rw [HurwitzMod.invMod8_mul_eq hg_odd (HurwitzMod.isOddNorm8_invMod8 ha_odd)]
    have hinv_inv : HurwitzMod.invMod8 (HurwitzMod.invMod8 (rep8 k a)) = rep8 k a := by
      calc HurwitzMod.invMod8 (HurwitzMod.invMod8 (rep8 k a))
          = HurwitzMod.invMod8 (HurwitzMod.invMod8 (rep8 k a)) *
              (HurwitzMod.invMod8 (rep8 k a) * rep8 k a) := by
            rw [HurwitzMod.invMod8_mul ha_odd, mul_one]
        _ = (HurwitzMod.invMod8 (HurwitzMod.invMod8 (rep8 k a)) *
              HurwitzMod.invMod8 (rep8 k a)) * rep8 k a := (mul_assoc _ _ _).symm
        _ = rep8 k a := by rw [HurwitzMod.invMod8_mul (HurwitzMod.isOddNorm8_invMod8 ha_odd), one_mul]
    rw [hinv_inv]
    calc rep8 k a * x * HurwitzMod.invMod8 (rep8 k a)
        = rep8 k a * ((HurwitzMod.invMod8 g * g) * x * (HurwitzMod.invMod8 g * g)) *
            HurwitzMod.invMod8 (rep8 k a) := by
          rw [HurwitzMod.invMod8_mul hg_odd, one_mul, mul_one]
      _ = rep8 k a * HurwitzMod.invMod8 g * (g * x * HurwitzMod.invMod8 g) *
            (g * HurwitzMod.invMod8 (rep8 k a)) := by simp [mul_assoc]
  rw [hrel]
  exact inOrb8_conj_r8 hr_in hr_odd

/-- `inTarget8 k s a` is invariant under conjugation by units of `O_a` mod 8. -/
lemma inTarget8_conj_O {k : OrderKind} {s : ZMod 8} {a : Fin (classNum k)}
    {u x : HurwitzMod 8} (hu_odd : HurwitzMod.IsOddNorm8 u)
    (hu_in : inR4 k (rep4 k a * HurwitzMod.proj8to4 u * HurwitzMod.invMod4 (rep4 k a)) = true) :
    inTarget8 k s a (HurwitzMod.invMod8 u * x * u) = true ↔ inTarget8 k s a x = true := by
  have ha_odd := rep8_isOddNorm k a
  rw [inTarget8_iff_lift rfl, inTarget8_iff_lift rfl]
  let r : HurwitzMod 8 := rep8 k a * u * HurwitzMod.invMod8 (rep8 k a)
  have hr_in : inR8 k r = true := by
    rw [inR8]
    simpa only [r, map_mul, HurwitzMod.proj8to4_invMod8, rep4] using hu_in
  have hr_odd : HurwitzMod.IsOddNorm8 r :=
    HurwitzMod.isOddNorm8_mul (HurwitzMod.isOddNorm8_mul ha_odd hu_odd)
      (HurwitzMod.isOddNorm8_invMod8 ha_odd)
  have hrew : rep8 k a * (HurwitzMod.invMod8 u * x * u) * HurwitzMod.invMod8 (rep8 k a) =
      HurwitzMod.invMod8 r * (rep8 k a * x * HurwitzMod.invMod8 (rep8 k a)) * r := by
    have hr_inv : HurwitzMod.invMod8 r = rep8 k a * HurwitzMod.invMod8 u * HurwitzMod.invMod8 (rep8 k a) := by
      have hprod : (rep8 k a * HurwitzMod.invMod8 u * HurwitzMod.invMod8 (rep8 k a)) * r = 1 := by
        calc (rep8 k a * HurwitzMod.invMod8 u * HurwitzMod.invMod8 (rep8 k a)) *
                (rep8 k a * u * HurwitzMod.invMod8 (rep8 k a))
            = rep8 k a * HurwitzMod.invMod8 u *
                (HurwitzMod.invMod8 (rep8 k a) * rep8 k a) * u * HurwitzMod.invMod8 (rep8 k a) := by
              simp [mul_assoc]
          _ = rep8 k a * (HurwitzMod.invMod8 u * u) * HurwitzMod.invMod8 (rep8 k a) := by
              rw [HurwitzMod.invMod8_mul ha_odd, mul_one]; simp [mul_assoc]
          _ = 1 := by
              rw [HurwitzMod.invMod8_mul hu_odd, mul_one, HurwitzMod.mul_invMod8 ha_odd]
      calc HurwitzMod.invMod8 r = 1 * HurwitzMod.invMod8 r := (one_mul _).symm
        _ = ((rep8 k a * HurwitzMod.invMod8 u * HurwitzMod.invMod8 (rep8 k a)) * r) *
              HurwitzMod.invMod8 r := by rw [hprod]
        _ = rep8 k a * HurwitzMod.invMod8 u * HurwitzMod.invMod8 (rep8 k a) := by
            rw [mul_assoc, HurwitzMod.mul_invMod8 hr_odd, mul_one]
    rw [hr_inv]
    calc rep8 k a * (HurwitzMod.invMod8 u * x * u) * HurwitzMod.invMod8 (rep8 k a)
        = rep8 k a * HurwitzMod.invMod8 u *
            (HurwitzMod.invMod8 (rep8 k a) * rep8 k a) * x *
            (HurwitzMod.invMod8 (rep8 k a) * rep8 k a) * u * HurwitzMod.invMod8 (rep8 k a) := by
          rw [HurwitzMod.invMod8_mul ha_odd, mul_one, mul_one]; simp [mul_assoc]
      _ = rep8 k a * HurwitzMod.invMod8 u * HurwitzMod.invMod8 (rep8 k a) *
            (rep8 k a * x * HurwitzMod.invMod8 (rep8 k a)) * r := by
          simp only [r, mul_assoc]
  rw [hrew]
  exact inOrb8_conj_r8 hr_in hr_odd

/-! ### Exact Mod-8 `(b, c, d)` Characterizations of `inTarget8` -/

/-- Parameter `s(n) ∈ ZMod 8` selecting the local 2-adic orientation for each `n`. -/
def localParam : OrderKind → ℕ → ZMod 8
  | Rw, n => if n % 32 = 3 then 1 else if n % 32 = 27 then 3 else if n % 32 = 11 then 5 else 7
  | Ri, n => if n % 16 = 1 then 1 else 3
  | Rs2, n => if (n / 2) % 16 = 1 then 1 else 3
  | Rs10, n => if (n / 2) % 16 = 5 then 1 else 3

lemma inTarget8_Rw_iff {n : ℕ} (hn : n % 8 = 3) {b c d : ℤ}
    (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (hsum : b ^ 2 + c ^ 2 + d ^ 2 = n) (a : Fin (classNum Rw)) :
    inTarget8 Rw (localParam Rw n) a (HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd b c d)) = true ↔
      if a.val = 0 then
        (b : ZMod 8) = localParam Rw n ∧ (c : ZMod 8) = localParam Rw n ∧
          (d : ZMod 8) = localParam Rw n
      else
        (b : ZMod 8) = 5 * localParam Rw n ∧ (c : ZMod 8) = 7 * localParam Rw n ∧
          (d : ZMod 8) = 3 * localParam Rw n := by
  have hsq32 : (b % 16) ^ 2 + (c % 16) ^ 2 + (d % 16) ^ 2 ≡ (n % 32 : ℤ) [ZMOD 32] := by
    have sq_lift : ∀ u v : ℤ, u % 2 = 1 → u ≡ v [ZMOD 16] → u ^ 2 ≡ v ^ 2 [ZMOD 32] := by
      intro u v hu huv
      rw [Int.modEq_iff_dvd] at huv ⊢
      rcases huv with ⟨k, hk⟩
      have hv : v = u + 16 * k := by linarith
      exact ⟨k * (u + 8 * k), by rw [hv]; ring⟩
    have s1 := sq_lift b (b % 16) hb (Int.mod_modEq b 16).symm
    have s2 := sq_lift c (c % 16) hc (Int.mod_modEq c 16).symm
    have s3 := sq_lift d (d % 16) hd (Int.mod_modEq d 16).symm
    have htot := (s1.add s2).add s3
    rw [hsum] at htot
    exact htot.symm.trans (by exact_mod_cast (Int.mod_modEq (n : ℤ) 32).symm)
  have hof : HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd b c d) =
      HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd (b % 16) (c % 16) (d % 16)) := by
    have hdiv : ∀ u v : ℤ, u % 2 = 1 → v % 2 = 1 →
        (((u - v) / 2 : ℤ) : ZMod 8) = ((((u % 16) - (v % 16)) / 2 : ℤ) : ZMod 8) := by
      intro u v hu hv
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      exact ⟨v / 16 - u / 16, by omega⟩
    have hd_z8 : (d : ZMod 8) = ((d % 16 : ℤ) : ZMod 8) := by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; exact ⟨-(2 * (d / 16)), by omega⟩
    apply HurwitzMod.ext
    · exact hdiv 1 d (by omega) hd
    · exact hdiv b d hb hd
    · exact hdiv c d hc hd
    · exact hd_z8
  have hzb : (b : ZMod 8) = ((b % 16 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; exact ⟨-(2 * (b / 16)), by omega⟩
  have hzc : (c : ZMod 8) = ((c % 16 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; exact ⟨-(2 * (c / 16)), by omega⟩
  have hzd : (d : ZMod 8) = ((d % 16 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; exact ⟨-(2 * (d / 16)), by omega⟩
  rw [hof, hzb, hzc, hzd]
  have hb16 : b % 16 ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hc16 : c % 16 ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hd16 : d % 16 ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hrem : ((b % 16) ^ 2 + (c % 16) ^ 2 + (d % 16) ^ 2) % 32 = (n % 32 : ℤ) := by
    have h1 : ((b % 16) ^ 2 + (c % 16) ^ 2 + (d % 16) ^ 2) % 32 = ((n % 32 : ℤ)) % 32 := hsq32
    omega
  have hcheck : ∀ m ∈ ([3, 11, 19, 27] : List ℕ),
      ∀ B ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ),
      ∀ C ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ),
      ∀ D ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List ℤ),
      (B ^ 2 + C ^ 2 + D ^ 2) % 32 = (m : ℤ) →
      ∀ a0 : Fin (classNum Rw),
      (inTarget8 Rw (localParam Rw m) a0 (HurwitzMod.ofHurwitz 8 (Hurwitz.ofHalfOdd B C D)) = true ↔
        if a0.val = 0 then
          (B : ZMod 8) = localParam Rw m ∧ (C : ZMod 8) = localParam Rw m ∧
            (D : ZMod 8) = localParam Rw m
        else
          (B : ZMod 8) = 5 * localParam Rw m ∧ (C : ZMod 8) = 7 * localParam Rw m ∧
            (D : ZMod 8) = 3 * localParam Rw m) := by
    decide
  have hlp : localParam Rw n = localParam Rw (n % 32) := by
    simp [localParam]
  rw [hlp]
  exact hcheck (n % 32) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (b % 16) hb16 (c % 16) hc16 (d % 16) hd16 hrem a

private lemma ofHurwitz8_ofPureInt_eq (b c d : ℤ) :
    HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt b c d) =
      ⟨-(d : ZMod 8), (b : ZMod 8) - (d : ZMod 8), (c : ZMod 8) - (d : ZMod 8), 2 * (d : ZMod 8)⟩ := by
  apply HurwitzMod.ext <;> simp [HurwitzMod.ofHurwitz, Hurwitz.ofPureInt, Hurwitz.ofLipschitz]

lemma inTarget8_Ri_iff {s : ZMod 8} (hs : s = 1 ∨ s = 3) (b c d : ℤ) (a : Fin (classNum Ri)) :
    inTarget8 Ri s a (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt b c d)) = true ↔
      if a.val = 0 then
        (b : ZMod 8) = s ∧ (((c : ZMod 8) = 0 ∧ (d : ZMod 8) = 0) ∨
          ((c : ZMod 8) = 4 ∧ (d : ZMod 8) = 4))
      else if a.val = 1 then
        (c : ZMod 8) = 4 - s ∧ (((b : ZMod 8) = 2 ∧ (d : ZMod 8) = 6) ∨
          ((b : ZMod 8) = 6 ∧ (d : ZMod 8) = 2))
      else if a.val = 2 then
        (c : ZMod 8) = 4 - s ∧ (((b : ZMod 8) = 2 ∧ (d : ZMod 8) = 2) ∨
          ((b : ZMod 8) = 6 ∧ (d : ZMod 8) = 6))
      else
        (b : ZMod 8) = s ∧ (((c : ZMod 8) = 0 ∧ (d : ZMod 8) = 4) ∨
          ((c : ZMod 8) = 4 ∧ (d : ZMod 8) = 0)) := by
  rw [ofHurwitz8_ofPureInt_eq]
  generalize (b : ZMod 8) = B
  generalize (c : ZMod 8) = C
  generalize (d : ZMod 8) = D
  have ha : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ ∨ a = ⟨2, by decide⟩ ∨ a = ⟨3, by decide⟩ := by
    fin_cases a <;> simp
  rcases hs with rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;> (revert B C D; decide)

lemma inTarget8_Rs2_iff {s : ZMod 8} (hs : s = 1 ∨ s = 3) (b c d : ℤ) (a : Fin (classNum Rs2)) :
    inTarget8 Rs2 s a (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt b c d)) = true ↔
      if a.val = 0 then
        ((b : ZMod 8) = s ∧ (c : ZMod 8) = s ∧ (d : ZMod 8) = 0) ∨
          ((b : ZMod 8) = s + 4 ∧ (c : ZMod 8) = s + 4 ∧ (d : ZMod 8) = 0)
      else
        ((b : ZMod 8) = 4 ∧ (c : ZMod 8) = s ∧ (d : ZMod 8) = -s) ∨
          ((b : ZMod 8) = 4 ∧ (c : ZMod 8) = s + 4 ∧ (d : ZMod 8) = -s + 4) := by
  rw [ofHurwitz8_ofPureInt_eq]
  generalize (b : ZMod 8) = B
  generalize (c : ZMod 8) = C
  generalize (d : ZMod 8) = D
  have hdec : ∀ s0 ∈ ([1, 3] : List (ZMod 8)),
      ∀ (B C D : ZMod 8) (a0 : Fin (classNum Rs2)),
      inTarget8 Rs2 s0 a0 ⟨-D, B - D, C - D, 2 * D⟩ = true ↔
        if a0.val = 0 then (B = s0 ∧ C = s0 ∧ D = 0) ∨ (B = s0 + 4 ∧ C = s0 + 4 ∧ D = 0)
        else (B = 4 ∧ C = s0 ∧ D = -s0) ∨ (B = 4 ∧ C = s0 + 4 ∧ D = -s0 + 4) := by
    decide
  exact hdec s (by simp [hs]) B C D a

lemma inTarget8_Rs10_iff {s : ZMod 8} (hs : s = 1 ∨ s = 3) (b c d : ℤ) (a : Fin (classNum Rs10)) :
    inTarget8 Rs10 s a (HurwitzMod.ofHurwitz 8 (Hurwitz.ofPureInt b c d)) = true ↔
      if a.val = 0 then
        ((b : ZMod 8) = s ∧ (c : ZMod 8) = 3 * s ∧ (d : ZMod 8) = 0) ∨
          ((b : ZMod 8) = s + 4 ∧ (c : ZMod 8) = 3 * s + 4 ∧ (d : ZMod 8) = 0)
      else
        ((b : ZMod 8) = 4 ∧ (c : ZMod 8) = s ∧ (d : ZMod 8) = 3 * s) ∨
          ((b : ZMod 8) = 4 ∧ (c : ZMod 8) = s + 4 ∧ (d : ZMod 8) = 3 * s + 4) := by
  rw [ofHurwitz8_ofPureInt_eq]
  generalize (b : ZMod 8) = B
  generalize (c : ZMod 8) = C
  generalize (d : ZMod 8) = D
  have hdec : ∀ s0 ∈ ([1, 3] : List (ZMod 8)),
      ∀ (B C D : ZMod 8) (a0 : Fin (classNum Rs10)),
      inTarget8 Rs10 s0 a0 ⟨-D, B - D, C - D, 2 * D⟩ = true ↔
        if a0.val = 0 then (B = s0 ∧ C = 3 * s0 ∧ D = 0) ∨ (B = s0 + 4 ∧ C = 3 * s0 + 4 ∧ D = 0)
        else (B = 4 ∧ C = s0 ∧ D = 3 * s0) ∨ (B = 4 ∧ C = s0 + 4 ∧ D = 3 * s0 + 4) := by
    decide
  exact hdec s (by simp [hs]) B C D a

end OrderKind

end Conjectures.MathEncyclopedia.TunnellConverseOdd
