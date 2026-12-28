import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossEmbed
import Mathlib.Tactic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open scoped nonZeroDivisors

set_option maxHeartbeats 3000000

/-!
# The `ClassGroup (QuadRing n)`-Torsor on Oriented Hurwitz Embeddings

Importing `GrossEmbed`, we prove Gross's local-global torsor theorem without adeles:
1. Transitivity at 2 via mod-8 intertwiner lifting and explicit polynomial intertwiners
   (`exists_odd_intertwiner` and `exists_primitive_odd_intertwiner`).
2. Ideal recovery from any primitive odd-norm intertwiner via six exact polynomial 2x2 minor
   identities and Bezout's identity (`exists_odd_ideal_of_primitive_intertwiner`).
3. Simple transitivity of `ClassGroup (QuadRing n)` on oriented embeddings modulo `O_a^×`
   (`classAct_bijective`).
4. Exact weighted orbit-sum formulas (`sum_embSet_weighted_eq_sum_classGroup`,
   `sum_embVec_eq_classNumber_div_units`, and `sum_embSet_pair_weighted_eq_sum_classGroup`).
-/

section Transitivity

private lemma comm_mod2_ij_c3_zero :
    ∀ (d2 : HurwitzMod 2),
      d2 * (⟨0, 1, 1, 0⟩ : HurwitzMod 2) = (⟨0, 1, 1, 0⟩ : HurwitzMod 2) * d2 → d2.c3 = 0 := by
  decide

private lemma two_mul_eq_zero_of_zmod4to2_eq_zero :
    ∀ x : ZMod 4, HurwitzMod.zmod4to2 x = 0 → (2 : ZMod 4) * x = 0 := by
  decide

private lemma centralizer_Rs2_two_mul :
    ∀ (s : ZMod 8) (d4 : HurwitzMod 4), (s = 1 ∨ s = 3) →
      HurwitzMod.proj4to2 d4 * HurwitzMod.proj4to2 (HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 s)) =
        HurwitzMod.proj4to2 (HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 s)) * HurwitzMod.proj4to2 d4 →
      OrderKind.inR4 .Rs2
        (HurwitzMod.ofScalar (2 : ZMod 4) * d4 * HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 s)) = true := by
  intro s d4 hs hcomm
  have h4 : (4 : ZMod 4) = 0 := rfl
  rcases hs with rfl | rfl
  · have h2c3 : (2 : ZMod 4) * d4.c3 = 0 :=
      two_mul_eq_zero_of_zmod4to2_eq_zero d4.c3 (comm_mod2_ij_c3_zero (HurwitzMod.proj4to2 d4) hcomm)
    have ht : HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 1) = ⟨0, 1, 1, 0⟩ := by decide
    rw [ht, HurwitzMod.ofScalar_mul, OrderKind.inR4, decide_eq_true_eq]
    change (2 * d4.c0 * 1 + 2 * d4.c1 * 0 - 2 * d4.c1 * 1 + 2 * d4.c2 * 1 + 2 * d4.c2 * 0 +
        2 * d4.c3 * 1 - 2 * d4.c3 * 1 =
      2 * d4.c0 * 1 - 2 * d4.c1 * 1 - 2 * d4.c1 * 0 + 2 * d4.c2 * 0 + 2 * d4.c2 * 1 +
        2 * d4.c2 * 0 + 2 * d4.c3 * 1) ∧
      (2 * d4.c0 * 0 + 2 * (2 * d4.c1) * 1 + 2 * d4.c1 * 0 - 2 * (2 * d4.c2) * 1 - 2 * d4.c2 * 0 +
        2 * d4.c3 * 0 - 2 * d4.c3 * 1 + 2 * d4.c3 * 1 + 2 * d4.c3 * 0 = 0)
    constructor
    · linear_combination -h2c3
    · linear_combination (d4.c1 - d4.c2) * h4
  · have h2c3 : (2 : ZMod 4) * d4.c3 = 0 :=
      two_mul_eq_zero_of_zmod4to2_eq_zero d4.c3 (comm_mod2_ij_c3_zero (HurwitzMod.proj4to2 d4) hcomm)
    have ht : HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 3) = ⟨0, 3, 3, 0⟩ := by decide
    rw [ht, HurwitzMod.ofScalar_mul, OrderKind.inR4, decide_eq_true_eq]
    change (2 * d4.c0 * 3 + 2 * d4.c1 * 0 - 2 * d4.c1 * 3 + 2 * d4.c2 * 3 + 2 * d4.c2 * 0 +
        2 * d4.c3 * 3 - 2 * d4.c3 * 3 =
      2 * d4.c0 * 3 - 2 * d4.c1 * 3 - 2 * d4.c1 * 0 + 2 * d4.c2 * 0 + 2 * d4.c2 * 3 +
        2 * d4.c2 * 0 + 2 * d4.c3 * 3) ∧
      (2 * d4.c0 * 0 + 2 * (2 * d4.c1) * 3 + 2 * d4.c1 * 0 - 2 * (2 * d4.c2) * 3 - 2 * d4.c2 * 0 +
        2 * d4.c3 * 0 - 2 * d4.c3 * 3 + 2 * d4.c3 * 3 + 2 * d4.c3 * 0 = 0)
    constructor
    · linear_combination -3 * h2c3
    · linear_combination 3 * (d4.c1 - d4.c2) * h4

private lemma centralizer_Rs10_two_mul :
    ∀ (s : ZMod 8) (d4 : HurwitzMod 4), (s = 1 ∨ s = 3) →
      HurwitzMod.proj4to2 d4 * HurwitzMod.proj4to2 (HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 s)) =
        HurwitzMod.proj4to2 (HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 s)) * HurwitzMod.proj4to2 d4 →
      OrderKind.inR4 .Rs10
        (HurwitzMod.ofScalar (2 : ZMod 4) * d4 * HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 s)) = true := by
  intro s d4 hs hcomm
  have h4 : (4 : ZMod 4) = 0 := rfl
  rcases hs with rfl | rfl
  · have h2c3 : (2 : ZMod 4) * d4.c3 = 0 :=
      two_mul_eq_zero_of_zmod4to2_eq_zero d4.c3 (comm_mod2_ij_c3_zero (HurwitzMod.proj4to2 d4) hcomm)
    have ht : HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 1) = ⟨0, 1, 3, 0⟩ := by decide
    rw [ht, HurwitzMod.ofScalar_mul, OrderKind.inR4, decide_eq_true_eq]
    change ((2 * d4.c0 * 1 + 2 * d4.c1 * 0 - 2 * d4.c1 * 3 + 2 * d4.c2 * 1 + 2 * d4.c2 * 0 +
        2 * d4.c3 * 1 - 2 * d4.c3 * 3) +
      (2 * d4.c0 * 3 - 2 * d4.c1 * 3 - 2 * d4.c1 * 0 + 2 * d4.c2 * 0 + 2 * d4.c2 * 1 +
        2 * d4.c2 * 0 + 2 * d4.c3 * 1) = 0) ∧
      (2 * d4.c0 * 0 + 2 * (2 * d4.c1) * 3 + 2 * d4.c1 * 0 - 2 * (2 * d4.c2) * 1 - 2 * d4.c2 * 0 +
        2 * d4.c3 * 0 - 2 * d4.c3 * 1 + 2 * d4.c3 * 3 + 2 * d4.c3 * 0 = 0)
    constructor
    · linear_combination (2 * d4.c0 - 3 * d4.c1 + d4.c2) * h4 - h2c3
    · linear_combination (3 * d4.c1 - d4.c2 + d4.c3) * h4
  · have h2c3 : (2 : ZMod 4) * d4.c3 = 0 :=
      two_mul_eq_zero_of_zmod4to2_eq_zero d4.c3 (comm_mod2_ij_c3_zero (HurwitzMod.proj4to2 d4) hcomm)
    have ht : HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 3) = ⟨0, 3, 1, 0⟩ := by decide
    rw [ht, HurwitzMod.ofScalar_mul, OrderKind.inR4, decide_eq_true_eq]
    change ((2 * d4.c0 * 3 + 2 * d4.c1 * 0 - 2 * d4.c1 * 1 + 2 * d4.c2 * 3 + 2 * d4.c2 * 0 +
        2 * d4.c3 * 3 - 2 * d4.c3 * 1) +
      (2 * d4.c0 * 1 - 2 * d4.c1 * 1 - 2 * d4.c1 * 0 + 2 * d4.c2 * 0 + 2 * d4.c2 * 3 +
        2 * d4.c2 * 0 + 2 * d4.c3 * 3) = 0) ∧
      (2 * d4.c0 * 0 + 2 * (2 * d4.c1) * 1 + 2 * d4.c1 * 0 - 2 * (2 * d4.c2) * 3 - 2 * d4.c2 * 0 +
        2 * d4.c3 * 0 - 2 * d4.c3 * 3 + 2 * d4.c3 * 1 + 2 * d4.c3 * 0 = 0)
    constructor
    · linear_combination (2 * d4.c0 - d4.c1 + 3 * d4.c2 + 2 * d4.c3) * h4 + h2c3
    · linear_combination (d4.c1 - 3 * d4.c2 - d4.c3) * h4

private lemma exists_mod8_intertwiner {k : OrderKind} {n : ℕ}
    {a b : Fin (OrderKind.classNum k)} {α β : Hurwitz}
    (hα : α ∈ embSet k n a) (hβ : β ∈ embSet k n b) :
    ∃ q : Hurwitz,
      q.norm % 2 = 1 ∧
      OrderKind.inHom k b a q = true ∧
      HurwitzMod.ofHurwitz 8 (β * q) = HurwitzMod.ofHurwitz 8 (q * α) := by
  have htα : OrderKind.inTarget8 k (OrderKind.localParam k n) a (HurwitzMod.ofHurwitz 8 α) = true := by
    cases k <;> exact hα.2.2
  have htβ : OrderKind.inTarget8 k (OrderKind.localParam k n) b (HurwitzMod.ofHurwitz 8 β) = true := by
    cases k <;> exact hβ.2.2
  rw [OrderKind.inTarget8_iff_lift rfl, OrderKind.inOrb8_iff_exists_r8] at htα htβ
  rcases htα with ⟨ra, hra_in, hra_odd, hra_eq⟩
  rcases htβ with ⟨rb, hrb_in, hrb_odd, hrb_eq⟩
  have ha8_odd := OrderKind.rep8_isOddNorm k a
  have hb8_odd := OrderKind.rep8_isOddNorm k b
  let q8 : HurwitzMod 8 :=
    HurwitzMod.invMod8 (OrderKind.rep8 k b) * HurwitzMod.invMod8 rb * ra * OrderKind.rep8 k a
  let q : Hurwitz := ⟨(q8.c0.val : ℤ), (q8.c1.val : ℤ), (q8.c2.val : ℤ), (q8.c3.val : ℤ)⟩
  have hq8 : HurwitzMod.ofHurwitz 8 q = q8 := by
    apply HurwitzMod.ext <;> simp [HurwitzMod.ofHurwitz, q]
  have hq8_odd : HurwitzMod.IsOddNorm8 q8 :=
    HurwitzMod.isOddNorm8_mul
      (HurwitzMod.isOddNorm8_mul
        (HurwitzMod.isOddNorm8_mul (HurwitzMod.isOddNorm8_invMod8 hb8_odd)
          (HurwitzMod.isOddNorm8_invMod8 hrb_odd))
        hra_odd)
      ha8_odd
  refine ⟨q, (HurwitzMod.isOddNorm8_ofHurwitz_iff q).mp (hq8.symm ▸ hq8_odd), ?_, ?_⟩
  · rw [OrderKind.inHom, ← HurwitzMod.proj8to4_ofHurwitz, hq8]
    have hrep : ∀ c, HurwitzMod.proj8to4 (OrderKind.rep8 k c) = OrderKind.rep4 k c := fun _ => rfl
    have hrew : OrderKind.rep4 k b * HurwitzMod.proj8to4 q8 * HurwitzMod.invMod4 (OrderKind.rep4 k a) =
        HurwitzMod.invMod4 (HurwitzMod.proj8to4 rb) * HurwitzMod.proj8to4 ra := by
      simp only [q8, map_mul, HurwitzMod.proj8to4_invMod8, hrep]
      simp only [mul_assoc]
      rw [← mul_assoc (OrderKind.rep4 k b),
        HurwitzMod.mul_invMod4 (OrderKind.rep4_isOddNorm k b), one_mul,
        HurwitzMod.mul_invMod4 (OrderKind.rep4_isOddNorm k a), mul_one]
    rw [hrew]
    exact OrderKind.inR4_mul k (OrderKind.inR4_invMod4 k hrb_in) hra_in
  · rw [map_mul, map_mul, hq8]
    have hβ8 : HurwitzMod.ofHurwitz 8 β =
        HurwitzMod.invMod8 (OrderKind.rep8 k b) *
          (HurwitzMod.invMod8 rb * OrderKind.targ8 k (OrderKind.localParam k n) * rb) *
          OrderKind.rep8 k b := by
      rw [hrb_eq]
      simp only [mul_assoc]
      rw [← mul_assoc (HurwitzMod.invMod8 (OrderKind.rep8 k b)),
        HurwitzMod.invMod8_mul hb8_odd, one_mul, mul_one]
    have hα8 : HurwitzMod.ofHurwitz 8 α =
        HurwitzMod.invMod8 (OrderKind.rep8 k a) *
          (HurwitzMod.invMod8 ra * OrderKind.targ8 k (OrderKind.localParam k n) * ra) *
          OrderKind.rep8 k a := by
      rw [hra_eq]
      simp only [mul_assoc]
      rw [← mul_assoc (HurwitzMod.invMod8 (OrderKind.rep8 k a)),
        HurwitzMod.invMod8_mul ha8_odd, one_mul, mul_one]
    rw [hβ8, hα8]
    simp only [q8, mul_assoc]
    rw [← mul_assoc (OrderKind.rep8 k b), HurwitzMod.mul_invMod8 hb8_odd, one_mul,
      ← mul_assoc rb, HurwitzMod.mul_invMod8 hrb_odd, one_mul,
      ← mul_assoc (OrderKind.rep8 k a), HurwitzMod.mul_invMod8 ha8_odd, one_mul,
      ← mul_assoc ra, HurwitzMod.mul_invMod8 hra_odd, one_mul]

private lemma exists_div_eight_of_ofHurwitz8_eq {x y : Hurwitz}
    (h : HurwitzMod.ofHurwitz 8 x = HurwitzMod.ofHurwitz 8 y) :
    ∃ δ : Hurwitz, x - y = (8 : Hurwitz) * δ := by
  have hd : ∀ a b : ℤ, (a : ZMod 8) = (b : ZMod 8) → ∃ c : ℤ, a - b = 8 * c := fun a b hab => by
    have h0 : ((a - b : ℤ) : ZMod 8) = 0 := by rw [Int.cast_sub, hab, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 8).mp h0
  obtain ⟨d0, hd0⟩ := hd x.c0 y.c0 (congrArg HurwitzMod.c0 h)
  obtain ⟨d1, hd1⟩ := hd x.c1 y.c1 (congrArg HurwitzMod.c1 h)
  obtain ⟨d2, hd2⟩ := hd x.c2 y.c2 (congrArg HurwitzMod.c2 h)
  obtain ⟨d3, hd3⟩ := hd x.c3 y.c3 (congrArg HurwitzMod.c3 h)
  refine ⟨⟨d0, d1, d2, d3⟩, ?_⟩
  rw [show (8 : Hurwitz) = ((8 : ℤ) : Hurwitz) from rfl, Hurwitz.intCast_eq]
  apply Hurwitz.ext <;> simp [hd0, hd1, hd2, hd3]

private lemma sq_eq_neg_nat_of_pure {n : ℕ} {x : Hurwitz} (htr : x.trace = 0) (hnm : x.norm = (n : ℤ)) :
    x * x = -(n : Hurwitz) := by
  have hc := Hurwitz.charpoly x
  rw [sq, htr, Int.cast_zero, zero_mul, sub_zero, hnm, Int.cast_natCast] at hc
  calc x * x = (x * x + (n : Hurwitz)) - (n : Hurwitz) := by abel
    _ = -(n : Hurwitz) := by rw [hc, zero_sub]

private lemma exists_odd_intertwiner_even_alg {n : ℕ} (hn2 : n % 8 = 2)
    {α β q δ : Hurwitz}
    (hα_tr : α.trace = 0) (hα_nm : α.norm = (n : ℤ))
    (hβ_tr : β.trace = 0) (hβ_nm : β.norm = (n : ℤ))
    (hδ : β * q - q * α = (8 : Hurwitz) * δ) :
    let m : ℕ := n / 2
    let g : Hurwitz := (m : Hurwitz) * q - (2 : Hurwitz) * δ * α
    g * α = β * g ∧ β * δ + δ * α = 0 := by
  intro m g
  have hnm_eq : n = 2 * m := by omega
  have hα2 : α * α = -(n : Hurwitz) := sq_eq_neg_nat_of_pure hα_tr hα_nm
  have hβ2 : β * β = -(n : Hurwitz) := sq_eq_neg_nat_of_pure hβ_tr hβ_nm
  have h4g : (4 : Hurwitz) * g = (n : Hurwitz) * q - β * q * α := by
    have h8δ : (8 : Hurwitz) * δ = β * q - q * α := hδ.symm
    have h2m : (2 : Hurwitz) * (m : Hurwitz) = (n : Hurwitz) := by
      rw [show (2 : Hurwitz) = ((2 : ℕ) : Hurwitz) from rfl, ← Nat.cast_mul, ← hnm_eq]
    have hqn : q * (-(n : Hurwitz)) = -((n : Hurwitz) * q) := by
      rw [mul_neg, ← Hurwitz.natCast_mul_comm n q]
    calc (4 : Hurwitz) * g
        = 2 * ((2 : Hurwitz) * (m : Hurwitz) * q) - ((8 : Hurwitz) * δ) * α := by
          dsimp only [g]; noncomm_ring
      _ = 2 * ((n : Hurwitz) * q) - (β * q - q * α) * α := by rw [h2m, h8δ]
      _ = 2 * ((n : Hurwitz) * q) - β * q * α + q * (α * α) := by noncomm_ring
      _ = 2 * ((n : Hurwitz) * q) - β * q * α - (n : Hurwitz) * q := by rw [hα2, hqn]; abel
      _ = (n : Hurwitz) * q - β * q * α := by noncomm_ring
  have hcomm : g * α = β * g := by
    have h4comm : ((4 : ℤ) : Hurwitz) * (g * α) = ((4 : ℤ) : Hurwitz) * (β * g) := by
      have h4β : (4 : Hurwitz) * β = β * (4 : Hurwitz) := Hurwitz.natCast_mul_comm 4 β
      have hqn : q * (-(n : Hurwitz)) = -((n : Hurwitz) * q) := by
        rw [mul_neg, ← Hurwitz.natCast_mul_comm n q]
      calc ((4 : ℤ) : Hurwitz) * (g * α) = ((4 : Hurwitz) * g) * α := by
            rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, mul_assoc]
        _ = ((n : Hurwitz) * q - β * q * α) * α := by rw [h4g]
        _ = (n : Hurwitz) * q * α - β * (q * (α * α)) := by noncomm_ring
        _ = (n : Hurwitz) * q * α + β * ((n : Hurwitz) * q) := by rw [hα2, hqn]; noncomm_ring
        _ = β * ((n : Hurwitz) * q) - (-(n : Hurwitz)) * q * α := by noncomm_ring
        _ = β * ((n : Hurwitz) * q - β * q * α) := by rw [← hβ2]; noncomm_ring
        _ = β * ((4 : Hurwitz) * g) := by rw [← h4g]
        _ = ((4 : ℤ) : Hurwitz) * (β * g) := by
            rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, ← mul_assoc, ← h4β, mul_assoc]
    exact Hurwitz.intCast_mul_cancel (c := 4) (by norm_num) h4comm
  have hanti : β * δ + δ * α = 0 := by
    have h8a : ((8 : ℤ) : Hurwitz) * (β * δ + δ * α) = ((8 : ℤ) : Hurwitz) * 0 := by
      have h8β : (8 : Hurwitz) * β = β * (8 : Hurwitz) := Hurwitz.natCast_mul_comm 8 β
      have hqn : q * (-(n : Hurwitz)) = -(n : Hurwitz) * q := by
        rw [mul_neg, neg_mul, ← Hurwitz.natCast_mul_comm n q]
      calc ((8 : ℤ) : Hurwitz) * (β * δ + δ * α)
          = β * ((8 : Hurwitz) * δ) + ((8 : Hurwitz) * δ) * α := by
            rw [show ((8 : ℤ) : Hurwitz) = (8 : Hurwitz) from rfl, mul_add,
              ← mul_assoc (8 : Hurwitz) β, h8β, mul_assoc β, ← mul_assoc (8 : Hurwitz) δ]
        _ = β * (β * q - q * α) + (β * q - q * α) * α := by rw [← hδ]
        _ = (β * β) * q - q * (α * α) := by noncomm_ring
        _ = 0 := by rw [hβ2, hα2, hqn, sub_self]
        _ = ((8 : ℤ) : Hurwitz) * 0 := (mul_zero _).symm
    exact Hurwitz.intCast_mul_cancel (c := 8) (by norm_num) h8a
  exact ⟨hcomm, hanti⟩

private lemma exists_odd_intertwiner_even {k : OrderKind} {n : ℕ}
    (hk : k = .Rs2 ∨ k = .Rs10) (hn2 : n % 8 = 2)
    {a b : Fin (OrderKind.classNum k)} {α β q δ : Hurwitz}
    (hα : α ∈ embSet k n a) (hβ : β ∈ embSet k n b)
    (hα_tr : α.trace = 0) (hα_nm : α.norm = (n : ℤ))
    (hβ_tr : β.trace = 0) (hβ_nm : β.norm = (n : ℤ))
    (hq_odd : q.norm % 2 = 1) (hq_hom : OrderKind.inHom k b a q = true)
    (hδ : β * q - q * α = (8 : Hurwitz) * δ) :
    ∃ g : Hurwitz, g * α = β * g ∧ OrderKind.inHom k b a g = true ∧ g.norm % 2 = 1 := by
  set m : ℕ := n / 2
  have hm_odd : m % 2 = 1 := by omega
  let g : Hurwitz := (m : Hurwitz) * q - (2 : Hurwitz) * δ * α
  obtain ⟨hcomm, hanti⟩ := exists_odd_intertwiner_even_alg hn2 hα_tr hα_nm hβ_tr hβ_nm hδ
  have hhom_2δα : OrderKind.inHom k b a ((2 : Hurwitz) * δ * α) = true := by
    rw [OrderKind.inHom]
    have ha4_odd := OrderKind.rep4_isOddNorm k a
    have hb4_odd := OrderKind.rep4_isOddNorm k b
    let d4 : HurwitzMod 4 :=
      OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 δ * HurwitzMod.invMod4 (OrderKind.rep4 k a)
    have htα := embSet_proj4_eq_targ4 hα
    have htβ := embSet_proj4_eq_targ4 hβ
    have hrew : OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 ((2 : Hurwitz) * δ * α) *
        HurwitzMod.invMod4 (OrderKind.rep4 k a) =
        HurwitzMod.ofScalar (2 : ZMod 4) * d4 *
          HurwitzMod.proj8to4 (OrderKind.targ8 k (OrderKind.localParam k n)) := by
      rw [← htα, map_mul, map_mul, show (2 : Hurwitz) = ((2 : ℕ) : Hurwitz) from rfl,
        Hurwitz.ofHurwitz_natCast 4 2, Nat.cast_ofNat]
      dsimp only [d4]
      simp only [mul_assoc]
      rw [← mul_assoc (OrderKind.rep4 k b), ← HurwitzMod.ofScalar_mul_comm]
      simp only [mul_assoc]
      rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 k a)) (OrderKind.rep4 k a),
        HurwitzMod.invMod4_mul ha4_odd, one_mul]
    rw [hrew]
    have hcomm2 : HurwitzMod.proj4to2 d4 *
          HurwitzMod.proj4to2 (HurwitzMod.proj8to4 (OrderKind.targ8 k (OrderKind.localParam k n))) =
        HurwitzMod.proj4to2 (HurwitzMod.proj8to4 (OrderKind.targ8 k (OrderKind.localParam k n))) *
          HurwitzMod.proj4to2 d4 := by
      have h0 := congrArg (fun z => HurwitzMod.proj4to2
        (OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 z * HurwitzMod.invMod4 (OrderKind.rep4 k a))) hanti
      rw [map_add, mul_add, add_mul, map_zero, mul_zero, zero_mul, map_add, map_zero] at h0
      have h1 : OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 (β * δ) *
          HurwitzMod.invMod4 (OrderKind.rep4 k a) =
          HurwitzMod.proj8to4 (OrderKind.targ8 k (OrderKind.localParam k n)) * d4 := by
        rw [← htβ, map_mul]; dsimp only [d4]; simp only [mul_assoc]
        rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 k b)),
          HurwitzMod.invMod4_mul hb4_odd, one_mul]
      have h2 : OrderKind.rep4 k b * HurwitzMod.ofHurwitz 4 (δ * α) *
          HurwitzMod.invMod4 (OrderKind.rep4 k a) =
          d4 * HurwitzMod.proj8to4 (OrderKind.targ8 k (OrderKind.localParam k n)) := by
        rw [← htα, map_mul]; dsimp only [d4]; simp only [mul_assoc]
        rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 k a)),
          HurwitzMod.invMod4_mul ha4_odd, one_mul]
      rw [h1, h2, map_mul HurwitzMod.proj4to2 _ d4, map_mul HurwitzMod.proj4to2 d4] at h0
      generalize HurwitzMod.proj4to2 d4 = d2 at h0 ⊢
      generalize HurwitzMod.proj4to2 (HurwitzMod.proj8to4 (OrderKind.targ8 k (OrderKind.localParam k n))) = t2 at h0 ⊢
      have hneg2 : ∀ u v : HurwitzMod 2, u + v = 0 → v = u := fun u v huv => by
        have huu : u + u = 0 := by apply HurwitzMod.ext <;> simp [CharTwo.add_self_eq_zero]
        calc v = 0 + v := (zero_add v).symm
          _ = (u + u) + v := by rw [huu]
          _ = u + (u + v) := add_assoc _ _ _
          _ = u := by rw [huv, add_zero]
      exact hneg2 (t2 * d2) (d2 * t2) h0
    rcases hk with rfl | rfl
    · have hs : OrderKind.localParam .Rs2 n = 1 ∨ OrderKind.localParam .Rs2 n = 3 := by
        simp only [OrderKind.localParam]; split_ifs <;> simp
      exact centralizer_Rs2_two_mul _ d4 hs hcomm2
    · have hs : OrderKind.localParam .Rs10 n = 1 ∨ OrderKind.localParam .Rs10 n = 3 := by
        simp only [OrderKind.localParam]; split_ifs <;> simp
      exact centralizer_Rs10_two_mul _ d4 hs hcomm2
  have hhom : OrderKind.inHom k b a g = true :=
    OrderKind.inHom_sub k (OrderKind.inHom_intCast_mul k (m : ℤ) hq_hom) hhom_2δα
  have hodd : g.norm % 2 = 1 := by
    have hmod2 : HurwitzMod.proj4to2 (HurwitzMod.ofHurwitz 4 g) =
        HurwitzMod.proj4to2 (HurwitzMod.ofHurwitz 4 q) := by
      dsimp only [g]
      rw [map_sub, map_mul, map_mul, map_mul,
        Hurwitz.ofHurwitz_natCast 4 m, show (2 : Hurwitz) = ((2 : ℕ) : Hurwitz) from rfl,
        Hurwitz.ofHurwitz_natCast 4 2]
      have hm2 : HurwitzMod.proj4to2 (HurwitzMod.ofScalar (m : ZMod 4)) = 1 := by
        have : m % 4 = 1 ∨ m % 4 = 3 := by omega
        rcases this with h | h
        · rw [zmod4_of_nat_mod4 h]; decide
        · rw [zmod4_of_nat_mod4 h]; decide
      have h20 : HurwitzMod.proj4to2 (HurwitzMod.ofScalar ((2 : ℕ) : ZMod 4)) = 0 := by decide
      rw [map_sub, map_mul, map_mul, map_mul, hm2, h20, one_mul, zero_mul, zero_mul, sub_zero]
    have hnm2 := congrArg HurwitzMod.norm hmod2
    rw [HurwitzMod.proj4to2_norm, HurwitzMod.proj4to2_norm,
      HurwitzMod.ofHurwitz_norm, HurwitzMod.ofHurwitz_norm] at hnm2
    have hq2 : HurwitzMod.zmod4to2 (q.norm : ZMod 4) = 1 := by
      have : q.norm % 4 = 1 ∨ q.norm % 4 = 3 := by omega
      rcases this with h | h
      · rw [zmod4_of_int_mod4 h]; decide
      · rw [zmod4_of_int_mod4 h]; decide
    rw [hq2] at hnm2
    have hg4 : g.norm % 4 = 0 ∨ g.norm % 4 = 1 ∨ g.norm % 4 = 2 ∨ g.norm % 4 = 3 := by omega
    rcases hg4 with h | h | h | h
    · exfalso; rw [zmod4_of_int_mod4 h] at hnm2; exact absurd hnm2 (by decide)
    · omega
    · exfalso; rw [zmod4_of_int_mod4 h] at hnm2; exact absurd hnm2 (by decide)
    · omega
  exact ⟨g, hcomm, hhom, hodd⟩

/-- Explicit odd-norm intertwiner `g ∈ Hom_R(I_b, I_a)` with `g * α = β * g`. -/
theorem exists_odd_intertwiner {k : OrderKind} {n : ℕ}
    (hm : OrderMatches k n) {a b : Fin (OrderKind.classNum k)}
    {α β : Hurwitz} (hα : α ∈ embSet k n a) (hβ : β ∈ embSet k n b) :
    ∃ g : Hurwitz, g * α = β * g ∧ OrderKind.inHom k b a g = true ∧ g.norm % 2 = 1 := by
  obtain ⟨q, hq_odd, hq_hom, hq_mod8⟩ := exists_mod8_intertwiner hα hβ
  obtain ⟨δ, hδ⟩ := exists_div_eight_of_ofHurwitz8_eq hq_mod8
  cases k
  · -- Rw: n % 8 = 3, g = n * q + 8 * δ * (1 - 2 * α)
    have h3 : n % 8 = 3 := hm
    have hsq_rw : ∀ x : Hurwitz, x.trace = 1 → 4 * x.norm = (n : ℤ) + 1 →
        (2 * x - 1) * (2 * x - 1) = -(n : Hurwitz) := fun x htr h4n => by
      have hc := Hurwitz.charpoly x
      rw [sq, htr, Int.cast_one, one_mul] at hc
      have h4nm : (4 : Hurwitz) * (x.norm : Hurwitz) = (n : Hurwitz) + 1 := by
        rw [show (4 : Hurwitz) = ((4 : ℤ) : Hurwitz) from rfl, ← Int.cast_mul, h4n,
          Int.cast_add, Int.cast_natCast, Int.cast_one]
      calc (2 * x - 1) * (2 * x - 1)
          = (4 : Hurwitz) * (x * x - x + (x.norm : Hurwitz)) - (4 : Hurwitz) * (x.norm : Hurwitz) + 1 := by
            noncomm_ring
        _ = -(n : Hurwitz) := by rw [hc, mul_zero, zero_sub, h4nm]; abel
    have hα2 := hsq_rw α hα.1 hα.2.1
    have hβ2 := hsq_rw β hβ.1 hβ.2.1
    let g : Hurwitz := (n : Hurwitz) * q + (8 : Hurwitz) * δ * (1 - 2 * α)
    have h2g : (2 : Hurwitz) * g = (n : Hurwitz) * q - (2 * β - 1) * q * (2 * α - 1) := by
      have h8δ : (8 : Hurwitz) * δ = β * q - q * α := hδ.symm
      have hqn : q * (-(n : Hurwitz)) = -((n : Hurwitz) * q) := by
        rw [mul_neg, ← Hurwitz.natCast_mul_comm n q]
      calc (2 : Hurwitz) * g
          = 2 * ((n : Hurwitz) * q) - 2 * ((8 : Hurwitz) * δ) * (2 * α - 1) := by
            dsimp only [g]; noncomm_ring
        _ = (n : Hurwitz) * q + (n : Hurwitz) * q - (2 * β * q - 2 * q * α) * (2 * α - 1) := by
            rw [h8δ]; noncomm_ring
        _ = (n : Hurwitz) * q - (2 * β - 1) * q * (2 * α - 1) +
            ((n : Hurwitz) * q + q * ((2 * α - 1) * (2 * α - 1))) := by noncomm_ring
        _ = (n : Hurwitz) * q - (2 * β - 1) * q * (2 * α - 1) := by
            rw [hα2, hqn, add_neg_cancel, add_zero]
    have hcomm : g * α = β * g := by
      have h4comm : ((4 : ℤ) : Hurwitz) * (g * α) = ((4 : ℤ) : Hurwitz) * (β * g) := by
        have hstep : ((2 : Hurwitz) * g) * (2 * α - 1) = (2 * β - 1) * ((2 : Hurwitz) * g) := by
          have h2 : q * (-(n : Hurwitz)) = -(n : Hurwitz) * q := by
            rw [mul_neg, neg_mul, ← Hurwitz.natCast_mul_comm n q]
          calc ((2 : Hurwitz) * g) * (2 * α - 1)
              = (n : Hurwitz) * q * (2 * α - 1) - (2 * β - 1) * (q * ((2 * α - 1) * (2 * α - 1))) := by
                rw [h2g]; noncomm_ring
            _ = (n : Hurwitz) * q * (2 * α - 1) + ((2 * β - 1) * (n : Hurwitz)) * q := by
                rw [hα2, h2]; noncomm_ring
            _ = (2 * β - 1) * ((n : Hurwitz) * q) - (-(n : Hurwitz)) * q * (2 * α - 1) := by
                noncomm_ring
            _ = (2 * β - 1) * ((2 : Hurwitz) * g) := by
                rw [h2g, ← hβ2]; noncomm_ring
        calc ((4 : ℤ) : Hurwitz) * (g * α)
            = ((2 : Hurwitz) * g) * (2 * α - 1) + (2 : Hurwitz) * g := by
              rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl]; noncomm_ring
          _ = (2 * β - 1) * ((2 : Hurwitz) * g) + (2 : Hurwitz) * g := by rw [hstep]
          _ = ((4 : ℤ) : Hurwitz) * (β * g) := by
              rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl]; noncomm_ring
      exact Hurwitz.intCast_mul_cancel (c := 4) (by norm_num) h4comm
    have hmod4 : HurwitzMod.ofHurwitz 4 g = HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * q) := by
      dsimp only [g]
      rw [map_add, map_mul _ ((8 : Hurwitz) * δ), map_mul _ (8 : Hurwitz),
        show (8 : Hurwitz) = ((8 : ℕ) : Hurwitz) from rfl,
        Hurwitz.ofHurwitz_natCast 4 8, show ((8 : ℕ) : ZMod 4) = 0 by decide]
      change HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * q) + 0 * _ * _ = _
      rw [zero_mul, zero_mul, add_zero]
    have hhom : OrderKind.inHom .Rw b a g = true := by
      rw [OrderKind.inHom, hmod4]
      exact OrderKind.inHom_intCast_mul .Rw (n : ℤ) hq_hom
    have hodd : g.norm % 2 = 1 := by
      rw [← HurwitzMod.isOddNorm4_ofHurwitz_iff, hmod4, map_mul, Hurwitz.ofHurwitz_natCast 4 n]
      have hn_odd4 : HurwitzMod.IsOddNorm4 (HurwitzMod.ofScalar (n : ZMod 4)) := by
        rw [zmod4_of_nat_mod4 (show n % 4 = 3 by omega)]; decide
      exact HurwitzMod.isOddNorm4_mul hn_odd4 ((HurwitzMod.isOddNorm4_ofHurwitz_iff q).mpr hq_odd)
    exact ⟨g, hcomm, hhom, hodd⟩
  · -- Ri: n % 8 = 1, g = n * q - 4 * δ * α
    have h1 : n % 8 = 1 := hm
    have hα2 : α * α = -(n : Hurwitz) := sq_eq_neg_nat_of_pure hα.1 hα.2.1
    have hβ2 : β * β = -(n : Hurwitz) := sq_eq_neg_nat_of_pure hβ.1 hβ.2.1
    let g : Hurwitz := (n : Hurwitz) * q - (4 : Hurwitz) * δ * α
    have h2g : (2 : Hurwitz) * g = (n : Hurwitz) * q - β * q * α := by
      have h8δ : (8 : Hurwitz) * δ = β * q - q * α := hδ.symm
      have hqn : q * (-(n : Hurwitz)) = -((n : Hurwitz) * q) := by
        rw [mul_neg, ← Hurwitz.natCast_mul_comm n q]
      calc (2 : Hurwitz) * g = 2 * ((n : Hurwitz) * q) - ((8 : Hurwitz) * δ) * α := by
            dsimp only [g]; noncomm_ring
        _ = 2 * ((n : Hurwitz) * q) - (β * q - q * α) * α := by rw [h8δ]
        _ = 2 * ((n : Hurwitz) * q) - β * q * α + q * (α * α) := by noncomm_ring
        _ = (n : Hurwitz) * q - β * q * α := by rw [hα2, hqn]; noncomm_ring
    have hcomm : g * α = β * g := by
      have h2comm : ((2 : ℤ) : Hurwitz) * (g * α) = ((2 : ℤ) : Hurwitz) * (β * g) := by
        have h2β : (2 : Hurwitz) * β = β * (2 : Hurwitz) := Hurwitz.natCast_mul_comm 2 β
        have hqn : q * (-(n : Hurwitz)) = -((n : Hurwitz) * q) := by
          rw [mul_neg, ← Hurwitz.natCast_mul_comm n q]
        calc ((2 : ℤ) : Hurwitz) * (g * α) = ((2 : Hurwitz) * g) * α := by
              rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl, mul_assoc]
          _ = ((n : Hurwitz) * q - β * q * α) * α := by rw [h2g]
          _ = (n : Hurwitz) * q * α - β * (q * (α * α)) := by noncomm_ring
          _ = (n : Hurwitz) * q * α + β * ((n : Hurwitz) * q) := by rw [hα2, hqn]; noncomm_ring
          _ = β * ((n : Hurwitz) * q) - (-(n : Hurwitz)) * q * α := by noncomm_ring
          _ = β * ((n : Hurwitz) * q - β * q * α) := by rw [← hβ2]; noncomm_ring
          _ = β * ((2 : Hurwitz) * g) := by rw [← h2g]
          _ = ((2 : ℤ) : Hurwitz) * (β * g) := by
              rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl, ← mul_assoc, ← h2β, mul_assoc]
      exact Hurwitz.intCast_mul_cancel (c := 2) (by norm_num) h2comm
    have hmod4 : HurwitzMod.ofHurwitz 4 g = HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * q) := by
      dsimp only [g]
      rw [map_sub, map_mul _ ((4 : Hurwitz) * δ), map_mul _ (4 : Hurwitz),
        show (4 : Hurwitz) = ((4 : ℕ) : Hurwitz) from rfl,
        Hurwitz.ofHurwitz_natCast 4 4, show ((4 : ℕ) : ZMod 4) = 0 by decide]
      change HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * q) - 0 * _ * _ = _
      rw [zero_mul, zero_mul, sub_zero]
    have hhom : OrderKind.inHom .Ri b a g = true := by
      rw [OrderKind.inHom, hmod4]
      exact OrderKind.inHom_intCast_mul .Ri (n : ℤ) hq_hom
    have hodd : g.norm % 2 = 1 := by
      rw [← HurwitzMod.isOddNorm4_ofHurwitz_iff, hmod4, map_mul, Hurwitz.ofHurwitz_natCast 4 n]
      have hn_odd4 : HurwitzMod.IsOddNorm4 (HurwitzMod.ofScalar (n : ZMod 4)) := by
        rw [zmod4_of_nat_mod4 (show n % 4 = 1 by omega)]; decide
      exact HurwitzMod.isOddNorm4_mul hn_odd4 ((HurwitzMod.isOddNorm4_ofHurwitz_iff q).mpr hq_odd)
    exact ⟨g, hcomm, hhom, hodd⟩
  · exact exists_odd_intertwiner_even (Or.inl rfl) (by simp only [OrderMatches] at hm; omega)
      hα hβ hα.1 hα.2.1 hβ.1 hβ.2.1 hq_odd hq_hom hδ
  · exact exists_odd_intertwiner_even (Or.inr rfl) (by simp only [OrderMatches] at hm; omega)
      hα hβ hα.1 hα.2.1 hβ.1 hβ.2.1 hq_odd hq_hom hδ

/-- Content (gcd of all 4 coordinates) of a Hurwitz quaternion. -/
def Hurwitz.content (g : Hurwitz) : ℕ :=
  Nat.gcd (Nat.gcd g.c0.natAbs g.c1.natAbs) (Nat.gcd g.c2.natAbs g.c3.natAbs)

lemma exists_primitive_odd_intertwiner {k : OrderKind} {n : ℕ}
    (hm : OrderMatches k n) {a b : Fin (OrderKind.classNum k)}
    {α β : Hurwitz} (hα : α ∈ embSet k n a) (hβ : β ∈ embSet k n b) :
    ∃ g₁ : Hurwitz, g₁ * α = β * g₁ ∧ OrderKind.inHom k b a g₁ = true ∧
      g₁.norm % 2 = 1 ∧ g₁.content = 1 := by
  obtain ⟨g, hcomm, hhom, hodd⟩ := exists_odd_intertwiner hm hα hβ
  set d : ℕ := g.content
  have hg_ne : g ≠ 0 := by intro h; rw [h, Hurwitz.norm_zero] at hodd; omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    simp only [d, Hurwitz.content, Nat.gcd_eq_zero_iff] at hd0
    rcases hd0 with ⟨⟨h0', h1'⟩, ⟨h2', h3'⟩⟩
    exact hg_ne (by apply Hurwitz.ext <;> simp [Int.natAbs_eq_zero.mp h0', Int.natAbs_eq_zero.mp h1',
      Int.natAbs_eq_zero.mp h2', Int.natAbs_eq_zero.mp h3'])
  have hd0 : (d : ℤ) ∣ g.c0 := Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hd1 : (d : ℤ) ∣ g.c1 := Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hd2 : (d : ℤ) ∣ g.c2 := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hd3 : (d : ℤ) ∣ g.c3 := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  obtain ⟨e0, he0⟩ := hd0
  obtain ⟨e1, he1⟩ := hd1
  obtain ⟨e2, he2⟩ := hd2
  obtain ⟨e3, he3⟩ := hd3
  let g₁ : Hurwitz := ⟨e0, e1, e2, e3⟩
  have hg_eq : g = (d : Hurwitz) * g₁ := by
    rw [Hurwitz.natCast_eq]; apply Hurwitz.ext <;> simp [g₁, he0, he1, he2, he3]
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hg₁_comm : g₁ * α = β * g₁ := by
    apply Hurwitz.intCast_mul_cancel hd_ne
    have h1 := Hurwitz.intCast_mul_comm (d : ℤ) β
    calc ((d : ℤ) : Hurwitz) * (g₁ * α) = g * α := by rw [← mul_assoc, Int.cast_natCast, ← hg_eq]
      _ = β * g := hcomm
      _ = β * (((d : ℤ) : Hurwitz) * g₁) := by rw [Int.cast_natCast, hg_eq]
      _ = ((d : ℤ) : Hurwitz) * (β * g₁) := by rw [← mul_assoc, ← h1, mul_assoc]
  have hgn : g.norm = ((d : ℤ) ^ 2) * g₁.norm := by
    rw [hg_eq, Hurwitz.norm_mul]
    have hdn : (d : Hurwitz).norm = (d : ℤ) ^ 2 := by
      rw [Hurwitz.natCast_eq]; simp [Hurwitz.norm]
    rw [hdn]
  have hd_odd : d % 2 = 1 := by
    by_contra hev
    have hd2' : 2 ∣ (d : ℤ) := by omega
    rcases hd2' with ⟨k, hk⟩
    have : g.norm = 2 * (2 * k ^ 2 * g₁.norm) := by rw [hgn, hk]; ring
    omega
  have hg₁_odd : g₁.norm % 2 = 1 := by
    by_contra hev
    have : 2 ∣ g₁.norm := by omega
    rcases this with ⟨k, hk⟩
    have : g.norm = 2 * ((d : ℤ) ^ 2 * k) := by rw [hgn, hk]; ring
    omega
  have hg₁_hom : OrderKind.inHom k b a g₁ = true := by
    have h1 := OrderKind.inHom_intCast_mul k (d : ℤ) hhom
    rw [OrderKind.inHom] at h1 ⊢
    have hsq : ((d * d : ℕ) : ZMod 4) = 1 := by
      have : d % 4 = 1 ∨ d % 4 = 3 := by omega
      rcases this with h | h
      · rw [Nat.cast_mul, zmod4_of_nat_mod4 h]; decide
      · rw [Nat.cast_mul, zmod4_of_nat_mod4 h]; decide
    have hrew : HurwitzMod.ofHurwitz 4 (((d : ℤ) : Hurwitz) * g) = HurwitzMod.ofHurwitz 4 g₁ := by
      rw [hg_eq, Int.cast_natCast d, ← mul_assoc, ← Nat.cast_mul, map_mul,
        Hurwitz.ofHurwitz_natCast 4 (d * d), hsq, HurwitzMod.ofScalar_mul]
      apply HurwitzMod.ext <;> simp [HurwitzMod.smulZ]
    rwa [hrew] at h1
  have hg₁_prim : g₁.content = 1 := by
    have hmul : d * g₁.content = d := by
      calc d * g₁.content
          = Nat.gcd (d * Nat.gcd g₁.c0.natAbs g₁.c1.natAbs)
              (d * Nat.gcd g₁.c2.natAbs g₁.c3.natAbs) := (Nat.gcd_mul_left d _ _).symm
        _ = Nat.gcd (Nat.gcd (d * g₁.c0.natAbs) (d * g₁.c1.natAbs))
              (Nat.gcd (d * g₁.c2.natAbs) (d * g₁.c3.natAbs)) := by
            rw [← Nat.gcd_mul_left d g₁.c0.natAbs, ← Nat.gcd_mul_left d g₁.c2.natAbs]
        _ = d := by
            have hc0 : g.c0.natAbs = d * e0.natAbs := by rw [he0, Int.natAbs_mul, Int.natAbs_natCast]
            have hc1 : g.c1.natAbs = d * e1.natAbs := by rw [he1, Int.natAbs_mul, Int.natAbs_natCast]
            have hc2 : g.c2.natAbs = d * e2.natAbs := by rw [he2, Int.natAbs_mul, Int.natAbs_natCast]
            have hc3 : g.c3.natAbs = d * e3.natAbs := by rw [he3, Int.natAbs_mul, Int.natAbs_natCast]
            change Nat.gcd (Nat.gcd (d * e0.natAbs) (d * e1.natAbs))
              (Nat.gcd (d * e2.natAbs) (d * e3.natAbs)) = d
            rw [← hc0, ← hc1, ← hc2, ← hc3]; rfl
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.trans (mul_one d).symm)
  exact ⟨g₁, hg₁_comm, hg₁_hom, hg₁_odd, hg₁_prim⟩

/-- The six exact polynomial 2x2 minor identities for `(g.conj, α * g.conj)` when `g * α = β * g`. -/
private lemma minor_dvd_norm_of_intertwine {g α β : Hurwitz}
    (hodd : g.norm % 2 = 1) (hcomm : g * α = β * g) :
    let v := g.conj
    let w := α * v
    g.norm ∣ (v.c0 * w.c1 - v.c1 * w.c0) ∧
    g.norm ∣ (v.c0 * w.c2 - v.c2 * w.c0) ∧
    g.norm ∣ (v.c0 * w.c3 - v.c3 * w.c0) ∧
    g.norm ∣ (v.c1 * w.c2 - v.c2 * w.c1) ∧
    g.norm ∣ (v.c1 * w.c3 - v.c3 * w.c1) ∧
    g.norm ∣ (v.c2 * w.c3 - v.c3 * w.c2) := by
  intro v w
  have hg_ne : g ≠ 0 := by intro h; rw [h, Hurwitz.norm_zero] at hodd; omega
  have hN_ne : g.norm ≠ 0 := mt (Hurwitz.norm_eq_zero_iff g).mp hg_ne
  have hNβ : (g.norm : Hurwitz) * β = g * α * g.conj := by
    calc (g.norm : Hurwitz) * β = β * (g.norm : Hurwitz) := Hurwitz.intCast_mul_comm _ _
      _ = β * (g * g.conj) := by rw [Hurwitz.mul_conj]
      _ = (β * g) * g.conj := (mul_assoc _ _ _).symm
      _ = g * α * g.conj := by rw [hcomm]
  have hb1 : g.norm * β.c1 = (g * α * g.conj).c1 := by
    have := congrArg Hurwitz.c1 hNβ; rw [Hurwitz.intCast_eq] at this
    simpa [Hurwitz.mul_c1] using this
  have hb2 : g.norm * β.c2 = (g * α * g.conj).c2 := by
    have := congrArg Hurwitz.c2 hNβ; rw [Hurwitz.intCast_eq] at this
    simpa [Hurwitz.mul_c2] using this
  have hb3 : g.norm * β.c3 = (g * α * g.conj).c3 := by
    have := congrArg Hurwitz.c3 hNβ; rw [Hurwitz.intCast_eq] at this
    simpa [Hurwitz.mul_c3] using this
  have hdiv4 : ∀ m : ℤ, g.norm ∣ 4 * m → g.norm ∣ m := fun m hm => by
    have hcop : IsCoprime g.norm 4 := by
      have hcopN : Nat.Coprime g.norm.natAbs 4 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 2
      exact (Int.isCoprime_iff_gcd_eq_one).mpr hcopN
    exact hcop.dvd_of_dvd_mul_left hm
  have hid01 : 4 * (v.c0 * w.c1 - v.c1 * w.c0) =
      g.norm * (2 * α.c1 - 2 * α.c2 - α.c3 + 2 * β.c1 + 2 * β.c2 + β.c3) := by
    apply mul_left_cancel₀ hN_ne
    have hpoly : g.norm * (4 * (v.c0 * w.c1 - v.c1 * w.c0)) =
        g.norm * (g.norm * (2 * α.c1 - 2 * α.c2 - α.c3) +
          2 * (g.norm * β.c1) + 2 * (g.norm * β.c2) + (g.norm * β.c3)) := by
      rw [hb1, hb2, hb3]
      simp only [v, w, Hurwitz.conj, Hurwitz.norm, Hurwitz.mul_c0, Hurwitz.mul_c1, Hurwitz.mul_c2,
        Hurwitz.mul_c3]
      ring
    linarith [hpoly]
  have hid02 : 4 * (v.c0 * w.c2 - v.c2 * w.c0) =
      g.norm * (2 * α.c1 + 2 * α.c2 + α.c3 - 2 * β.c1 + 2 * β.c2 - β.c3) := by
    apply mul_left_cancel₀ hN_ne
    have hpoly : g.norm * (4 * (v.c0 * w.c2 - v.c2 * w.c0)) =
        g.norm * (g.norm * (2 * α.c1 + 2 * α.c2 + α.c3) -
          2 * (g.norm * β.c1) + 2 * (g.norm * β.c2) - (g.norm * β.c3)) := by
      rw [hb1, hb2, hb3]
      simp only [v, w, Hurwitz.conj, Hurwitz.norm, Hurwitz.mul_c0, Hurwitz.mul_c1, Hurwitz.mul_c2,
        Hurwitz.mul_c3]
      ring
    linarith [hpoly]
  have hid03 : 4 * (v.c0 * w.c3 - v.c3 * w.c0) = g.norm * (2 * α.c3 + 2 * β.c3) := by
    apply mul_left_cancel₀ hN_ne
    have hpoly : g.norm * (4 * (v.c0 * w.c3 - v.c3 * w.c0)) =
        g.norm * (g.norm * (2 * α.c3) + 2 * (g.norm * β.c3)) := by
      rw [hb3]
      simp only [v, w, Hurwitz.conj, Hurwitz.norm, Hurwitz.mul_c0, Hurwitz.mul_c1, Hurwitz.mul_c2,
        Hurwitz.mul_c3]
      ring
    linarith [hpoly]
  have hid12 : 4 * (v.c1 * w.c2 - v.c2 * w.c1) =
      g.norm * (2 * α.c1 + 2 * α.c2 + 3 * α.c3 - 2 * β.c1 - 2 * β.c2 - 3 * β.c3) := by
    apply mul_left_cancel₀ hN_ne
    have hpoly : g.norm * (4 * (v.c1 * w.c2 - v.c2 * w.c1)) =
        g.norm * (g.norm * (2 * α.c1 + 2 * α.c2 + 3 * α.c3) -
          2 * (g.norm * β.c1) - 2 * (g.norm * β.c2) - 3 * (g.norm * β.c3)) := by
      rw [hb1, hb2, hb3]
      simp only [v, w, Hurwitz.conj, Hurwitz.norm, Hurwitz.mul_c0, Hurwitz.mul_c1, Hurwitz.mul_c2,
        Hurwitz.mul_c3]
      ring
    linarith [hpoly]
  have hid13 : 4 * (v.c1 * w.c3 - v.c3 * w.c1) =
      g.norm * (-4 * α.c2 - 2 * α.c3 + 4 * β.c2 + 2 * β.c3) := by
    apply mul_left_cancel₀ hN_ne
    have hpoly : g.norm * (4 * (v.c1 * w.c3 - v.c3 * w.c1)) =
        g.norm * (g.norm * (-4 * α.c2 - 2 * α.c3) + 4 * (g.norm * β.c2) + 2 * (g.norm * β.c3)) := by
      rw [hb2, hb3]
      simp only [v, w, Hurwitz.conj, Hurwitz.norm, Hurwitz.mul_c0, Hurwitz.mul_c1, Hurwitz.mul_c2,
        Hurwitz.mul_c3]
      ring
    linarith [hpoly]
  have hid23 : 4 * (v.c2 * w.c3 - v.c3 * w.c2) =
      g.norm * (4 * α.c1 + 2 * α.c3 - 4 * β.c1 - 2 * β.c3) := by
    apply mul_left_cancel₀ hN_ne
    have hpoly : g.norm * (4 * (v.c2 * w.c3 - v.c3 * w.c2)) =
        g.norm * (g.norm * (4 * α.c1 + 2 * α.c3) - 4 * (g.norm * β.c1) - 2 * (g.norm * β.c3)) := by
      rw [hb1, hb3]
      simp only [v, w, Hurwitz.conj, Hurwitz.norm, Hurwitz.mul_c0, Hurwitz.mul_c1, Hurwitz.mul_c2,
        Hurwitz.mul_c3]
      ring
    linarith [hpoly]
  exact ⟨hdiv4 _ ⟨_, hid01⟩, hdiv4 _ ⟨_, hid02⟩, hdiv4 _ ⟨_, hid03⟩,
    hdiv4 _ ⟨_, hid12⟩, hdiv4 _ ⟨_, hid13⟩, hdiv4 _ ⟨_, hid23⟩⟩

private lemma exists_bezout4 {a0 a1 a2 a3 : ℤ}
    (hg : Nat.gcd (Nat.gcd a0.natAbs a1.natAbs) (Nat.gcd a2.natAbs a3.natAbs) = 1) :
    ∃ u0 u1 u2 u3 : ℤ, u0 * a0 + u1 * a1 + u2 * a2 + u3 * a3 = 1 := by
  set g01 : ℕ := Nat.gcd a0.natAbs a1.natAbs
  set g23 : ℕ := Nat.gcd a2.natAbs a3.natAbs
  have h01 : (g01 : ℤ) = a0 * Int.gcdA a0 a1 + a1 * Int.gcdB a0 a1 := Int.gcd_eq_gcd_ab a0 a1
  have h23 : (g23 : ℤ) = a2 * Int.gcdA a2 a3 + a3 * Int.gcdB a2 a3 := Int.gcd_eq_gcd_ab a2 a3
  have hall : (1 : ℤ) = (g01 : ℤ) * Int.gcdA (g01 : ℤ) (g23 : ℤ) +
      (g23 : ℤ) * Int.gcdB (g01 : ℤ) (g23 : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (g01 : ℤ) (g23 : ℤ)
    have hg' : Int.gcd (g01 : ℤ) (g23 : ℤ) = 1 := by
      simpa [Int.gcd, g01, g23] using hg
    rwa [hg', Nat.cast_one] at h
  refine ⟨Int.gcdA a0 a1 * Int.gcdA (g01 : ℤ) (g23 : ℤ),
    Int.gcdB a0 a1 * Int.gcdA (g01 : ℤ) (g23 : ℤ),
    Int.gcdA a2 a3 * Int.gcdB (g01 : ℤ) (g23 : ℤ),
    Int.gcdB a2 a3 * Int.gcdB (g01 : ℤ) (g23 : ℤ), ?_⟩
  linear_combination -hall - Int.gcdA (g01 : ℤ) (g23 : ℤ) * h01 - Int.gcdB (g01 : ℤ) (g23 : ℤ) * h23

/-- Every primitive odd-norm intertwiner `g₁` (`g₁ * α = β * g₁`) comes from an odd-norm ideal
`𝔞` of `QuadRing n` via `ℋ * embedQuad α 𝔞 = ℋ * g₁`. -/
theorem exists_odd_ideal_of_primitive_intertwiner {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a b : Fin (OrderKind.classNum k)} {α β g₁ : Hurwitz}
    (hα : α ∈ embSet k n a) (hβ : β ∈ embSet k n b)
    (hcomm : g₁ * α = β * g₁) (hodd : g₁.norm % 2 = 1) (hprim : g₁.content = 1) :
    ∃ 𝔞 : Ideal (QuadRing n),
      Ideal.absNorm 𝔞 = g₁.normNat ∧
      (∀ z : Hurwitz, z ∈ hurwitzLeftIdeal
          (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2) 𝔞 ↔
        ∃ h : Hurwitz, z = h * g₁) := by
  let φ := embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
  let ψ := embedQuad n β (embSet_trace_norm hm hβ).1 (embSet_trace_norm hm hβ).2
  have hcomm_all : ∀ x : QuadRing n, g₁ * φ x = ψ x * g₁ := fun x => by
    change g₁ * ((x.re : Hurwitz) + (x.im : Hurwitz) * α) =
      ((x.re : Hurwitz) + (x.im : Hurwitz) * β) * g₁
    rw [mul_add, add_mul, ← Hurwitz.intCast_mul_comm x.re g₁, ← mul_assoc,
      ← Hurwitz.intCast_mul_comm x.im g₁, mul_assoc, hcomm, mul_assoc]
  let 𝔞 : Ideal (QuadRing n) :=
    { add_mem' := by
        rintro x y ⟨hx, hxe⟩ ⟨hy, hye⟩
        exact ⟨hx + hy, by rw [map_add, hxe, hye, add_mul]⟩
      carrier := { x | ∃ h : Hurwitz, φ x = h * g₁ }
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r x ⟨h, hx⟩
        refine ⟨h * ψ r, ?_⟩
        change φ (r * x) = h * ψ r * g₁
        rw [mul_comm r x, map_mul, hx, mul_assoc, hcomm_all r, ← mul_assoc] }
  set N : ℕ := g₁.normNat
  have hN_cast : (N : ℤ) = g₁.norm := Hurwitz.normNat_cast g₁
  have hg₁_ne : g₁ ≠ 0 := by intro h; rw [h, Hurwitz.norm_zero] at hodd; omega
  have hN_pos : 0 < N := by
    have := Hurwitz.norm_pos_of_ne_zero hg₁_ne; omega
  have hN_mem : (N : QuadRing n) ∈ 𝔞 := by
    refine ⟨g₁.conj, ?_⟩
    rw [map_natCast, ← Int.cast_natCast N, hN_cast, Hurwitz.conj_mul_self]
  have h𝔞_ne : 𝔞 ≠ ⊥ := by
    intro h0
    have : (N : QuadRing n) = 0 := by rwa [h0, Ideal.mem_bot] at hN_mem
    have : (N : ℤ) = 0 := by
      have := congrArg QuadraticAlgebra.re this
      simpa using this
    omega
  have hconj_prim : Nat.gcd (Nat.gcd g₁.conj.c0.natAbs g₁.conj.c1.natAbs)
      (Nat.gcd g₁.conj.c2.natAbs g₁.conj.c3.natAbs) = 1 := by
    by_contra hne
    set d := Nat.gcd (Nat.gcd g₁.conj.c0.natAbs g₁.conj.c1.natAbs)
      (Nat.gcd g₁.conj.c2.natAbs g₁.conj.c3.natAbs)
    have hd1 : d ∣ g₁.c1.natAbs := by
      have : d ∣ g₁.conj.c1.natAbs := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      simpa [Hurwitz.conj] using this
    have hd2 : d ∣ g₁.c2.natAbs := by
      have : d ∣ g₁.conj.c2.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
      simpa [Hurwitz.conj] using this
    have hd3 : d ∣ g₁.c3.natAbs := by
      have : d ∣ g₁.conj.c3.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
      simpa [Hurwitz.conj] using this
    have hd03 : (d : ℤ) ∣ g₁.c0 + g₁.c3 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hd0 : d ∣ g₁.c0.natAbs := by
      have h : (d : ℤ) ∣ g₁.c0 := by
        have := dvd_sub hd03 (Int.natCast_dvd.mpr hd3)
        simpa using this
      exact Int.natCast_dvd.mp h
    have hd_all : d ∣ g₁.content :=
      Nat.dvd_gcd (Nat.dvd_gcd hd0 hd1) (Nat.dvd_gcd hd2 hd3)
    rw [hprim] at hd_all
    exact hne (Nat.dvd_one.mp hd_all)
  obtain ⟨u0, u1, u2, u3, hbez⟩ := exists_bezout4 hconj_prim
  set v := g₁.conj
  set w := α * v
  obtain ⟨m01, m02, m03, m12, m13, m23⟩ := minor_dvd_norm_of_intertwine hodd hcomm
  set r : ℤ := u0 * w.c0 + u1 * w.c1 + u2 * w.c2 + u3 * w.c3
  have hdiv_coord : ∀ j : Fin 4, g₁.norm ∣
      match j with
      | ⟨0, _⟩ => w.c0 - r * v.c0
      | ⟨1, _⟩ => w.c1 - r * v.c1
      | ⟨2, _⟩ => w.c2 - r * v.c2
      | ⟨3, _⟩ => w.c3 - r * v.c3 := by
    intro j; fin_cases j
    · have : w.c0 - r * v.c0 = -(u1 * (v.c0 * w.c1 - v.c1 * w.c0) +
          u2 * (v.c0 * w.c2 - v.c2 * w.c0) + u3 * (v.c0 * w.c3 - v.c3 * w.c0)) := by
        dsimp only [r]; linear_combination -w.c0 * hbez
      rw [this]
      exact dvd_neg.mpr (dvd_add (dvd_add (dvd_mul_of_dvd_right m01 _) (dvd_mul_of_dvd_right m02 _))
        (dvd_mul_of_dvd_right m03 _))
    · have : w.c1 - r * v.c1 = u0 * (v.c0 * w.c1 - v.c1 * w.c0) -
          u2 * (v.c1 * w.c2 - v.c2 * w.c1) - u3 * (v.c1 * w.c3 - v.c3 * w.c1) := by
        dsimp only [r]; linear_combination -w.c1 * hbez
      rw [this]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right m01 _) (dvd_mul_of_dvd_right m12 _))
        (dvd_mul_of_dvd_right m13 _)
    · have : w.c2 - r * v.c2 = u0 * (v.c0 * w.c2 - v.c2 * w.c0) +
          u1 * (v.c1 * w.c2 - v.c2 * w.c1) - u3 * (v.c2 * w.c3 - v.c3 * w.c2) := by
        dsimp only [r]; linear_combination -w.c2 * hbez
      rw [this]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right m02 _) (dvd_mul_of_dvd_right m12 _))
        (dvd_mul_of_dvd_right m23 _)
    · have : w.c3 - r * v.c3 = u0 * (v.c0 * w.c3 - v.c3 * w.c0) +
          u1 * (v.c1 * w.c3 - v.c3 * w.c1) + u2 * (v.c2 * w.c3 - v.c3 * w.c2) := by
        dsimp only [r]; linear_combination -w.c3 * hbez
      rw [this]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right m03 _) (dvd_mul_of_dvd_right m13 _))
        (dvd_mul_of_dvd_right m23 _)
  obtain ⟨q0, hq0⟩ := hdiv_coord 0
  obtain ⟨q1, hq1⟩ := hdiv_coord 1
  obtain ⟨q2, hq2⟩ := hdiv_coord 2
  obtain ⟨q3, hq3⟩ := hdiv_coord 3
  let h_r : Hurwitz := ⟨q0, q1, q2, q3⟩
  have hωr_mem : QuadraticAlgebra.omega - (r : QuadRing n) ∈ 𝔞 := by
    refine ⟨h_r, ?_⟩
    rw [map_sub, embedQuad_omega, embedQuad_intCast]
    have hmul_v : (α - (r : Hurwitz)) * g₁.conj = (g₁.norm : Hurwitz) * h_r := by
      have hr_v : (r : Hurwitz) * v = ⟨r * v.c0, r * v.c1, r * v.c2, r * v.c3⟩ := by
        rw [Hurwitz.intCast_eq]; apply Hurwitz.ext <;> simp
      rw [sub_mul, show α * g₁.conj = w from rfl, show (r : Hurwitz) * g₁.conj = (r : Hurwitz) * v from rfl,
        hr_v, Hurwitz.intCast_eq g₁.norm]
      apply Hurwitz.ext <;> simp [h_r, hq0, hq1, hq2, hq3]
    have hmul_N : (g₁.norm : Hurwitz) * (α - (r : Hurwitz)) = (g₁.norm : Hurwitz) * (h_r * g₁) := by
      calc (g₁.norm : Hurwitz) * (α - (r : Hurwitz))
          = (α - (r : Hurwitz)) * (g₁.norm : Hurwitz) := Hurwitz.intCast_mul_comm _ _
        _ = (α - (r : Hurwitz)) * (g₁.conj * g₁) := by rw [Hurwitz.conj_mul_self]
        _ = ((α - (r : Hurwitz)) * g₁.conj) * g₁ := (mul_assoc _ _ _).symm
        _ = (g₁.norm : Hurwitz) * (h_r * g₁) := by rw [hmul_v, mul_assoc]
    exact Hurwitz.intCast_mul_cancel (mt (Hurwitz.norm_eq_zero_iff g₁).mp hg₁_ne) hmul_N
  have hnorm_le : Ideal.absNorm 𝔞 ≤ N := by
    let f : Fin N → QuadRing n ⧸ 𝔞 := fun k => Ideal.Quotient.mk 𝔞 (k.1 : QuadRing n)
    have hf_surj : Function.Surjective f := by
      intro q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      set s : ℤ := x.re + x.im * r
      have hmod_nonneg : 0 ≤ s % (N : ℤ) := Int.emod_nonneg s (by omega)
      have hmod_lt : s % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos s (by omega)
      refine ⟨⟨(s % (N : ℤ)).toNat, by omega⟩, ?_⟩
      dsimp only [f]
      rw [Ideal.Quotient.eq]
      have hcast : (((s % (N : ℤ)).toNat : ℕ) : ℤ) = s % (N : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      have hdiff : (((s % (N : ℤ)).toNat : QuadRing n) - x) =
          -(x.im : QuadRing n) * (QuadraticAlgebra.omega - (r : QuadRing n)) -
          ((s / (N : ℤ) : ℤ) : QuadRing n) * (N : QuadRing n) := by
        ext
        · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
            QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.im_neg, QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_intCast,
            QuadraticAlgebra.omega, Int.cast_id, mul_zero, add_zero, sub_zero, zero_sub]
          have hdiv := Int.emod_add_mul_ediv s (N : ℤ)
          rw [hcast]; dsimp only [s] at hdiv ⊢; linarith
        · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg,
            QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_sub,
            QuadraticAlgebra.re_neg, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.omega, Int.cast_id]
          ring
      rw [hdiff]
      exact 𝔞.sub_mem (𝔞.mul_mem_left _ hωr_mem) (𝔞.mul_mem_left _ hN_mem)
    have hcard_le : Nat.card (QuadRing n ⧸ 𝔞) ≤ Nat.card (Fin N) :=
      Nat.card_le_card_of_surjective f hf_surj
    rw [Ideal.absNorm_apply]
    change Nat.card (QuadRing n ⧸ 𝔞) ≤ N
    exact hcard_le.trans_eq (Nat.card_fin N)
  obtain ⟨g₂, hg₂_gen, hg₂_norm⟩ := exists_ideal_gen_norm_eq (embedQuad_star _ _) h𝔞_ne
  have hL_sub : ∀ z, z ∈ hurwitzLeftIdeal φ 𝔞 → ∃ h : Hurwitz, z = h * g₁ := by
    rintro z ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons hd tl ih =>
      obtain ⟨h1, hh1⟩ := hl hd (List.mem_cons_self ..)
      obtain ⟨h2, hh2⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      refine ⟨hd.1 * h1 + h2, ?_⟩
      simp only [List.map_cons, List.sum_cons, hh1, hh2, add_mul, mul_assoc]
  obtain ⟨c, hc⟩ := hL_sub g₂ ((hg₂_gen g₂).mpr ⟨1, (one_mul g₂).symm⟩)
  have hnorm_eq : Ideal.absNorm 𝔞 = N := by
    have h1 : (Ideal.absNorm 𝔞 : ℤ) = c.norm * (N : ℤ) := by
      rw [← hg₂_norm, hc, Hurwitz.norm_mul, hN_cast]
    have hc_pos : 0 < c.norm := by
      have hpos : (0 : ℤ) < (Ideal.absNorm 𝔞 : ℤ) := by
        have := Ideal.absNorm_eq_zero_iff.not.mpr h𝔞_ne; omega
      nlinarith
    have hc_le : c.norm ≤ 1 := by nlinarith
    have hc1 : c.norm = 1 := by omega
    rw [hc1, one_mul] at h1
    exact_mod_cast h1
  have hc_norm : c.norm = 1 := by
    have h1 : (Ideal.absNorm 𝔞 : ℤ) = c.norm * (N : ℤ) := by
      rw [← hg₂_norm, hc, Hurwitz.norm_mul, hN_cast]
    rw [hnorm_eq] at h1
    nlinarith
  have hc_inv : c.conj * c = 1 := by rw [Hurwitz.conj_mul_self, hc_norm]; rfl
  refine ⟨𝔞, hnorm_eq, fun z => ?_⟩
  rw [hg₂_gen]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h * c, by rw [hc, mul_assoc]⟩
  · rintro ⟨h, rfl⟩; exact ⟨h * c.conj, by rw [hc, ← mul_assoc, mul_assoc h, hc_inv, mul_one]⟩

end Transitivity

section ClassGroupTorsor

/-- An oriented embedding point `(a, α)` with `α ∈ embSet k n a`. -/
abbrev EmbPt (k : OrderKind) (n : ℕ) :=
  Σ a : Fin (OrderKind.classNum k), { α : Hurwitz // α ∈ embSet k n a }

/-- `O_a^×`-conjugacy equivalence on `EmbPt k n`. -/
def EmbRel (k : OrderKind) (n : ℕ) (p q : EmbPt k n) : Prop :=
  ∃ (_hab : p.1 = q.1) (u : Hurwitz),
    u.norm = 1 ∧ OrderKind.inHom k p.1 p.1 u = true ∧ u * p.2.1 = q.2.1 * u

def embSetoid (k : OrderKind) (n : ℕ) : Setoid (EmbPt k n) where
  r := EmbRel k n
  iseqv :=
    { refl := fun p => ⟨rfl, 1, Hurwitz.norm_one, OrderKind.inHom_one k p.1, by simp⟩
      symm := by
        rintro ⟨a, α⟩ ⟨b, β⟩ ⟨rfl, u, hu_norm, hu_hom, hu_comm⟩
        have hu_odd : u.norm % 2 = 1 := by rw [hu_norm]; norm_num
        have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hu_norm]; rfl
        have hu_inv' : u * u.conj = 1 := by rw [Hurwitz.mul_conj, hu_norm]; rfl
        refine ⟨rfl, u.conj, by rw [Hurwitz.norm_conj, hu_norm],
          OrderKind.inHom_conj_of_odd_norm k hu_odd hu_hom, ?_⟩
        calc u.conj * β.1 = (u.conj * β.1) * (u * u.conj) := by rw [hu_inv', mul_one]
          _ = u.conj * (β.1 * u) * u.conj := by simp only [mul_assoc]
          _ = u.conj * (u * α.1) * u.conj := by rw [← hu_comm]
          _ = (u.conj * u) * α.1 * u.conj := by simp only [mul_assoc]
          _ = α.1 * u.conj := by rw [hu_inv, one_mul]
      trans := by
        rintro ⟨a, α⟩ ⟨b, β⟩ ⟨c, γ⟩ ⟨rfl, u1, h1n, h1h, h1c⟩ ⟨rfl, u2, h2n, h2h, h2c⟩
        refine ⟨rfl, u2 * u1, by rw [Hurwitz.norm_mul, h2n, h1n, mul_one],
          OrderKind.inHom_mul k h2h h1h, ?_⟩
        calc (u2 * u1) * α.1 = u2 * (u1 * α.1) := mul_assoc _ _ _
          _ = u2 * (β.1 * u1) := by rw [h1c]
          _ = (u2 * β.1) * u1 := (mul_assoc _ _ _).symm
          _ = (γ.1 * u2) * u1 := by rw [h2c]
          _ = γ.1 * (u2 * u1) := mul_assoc _ _ _ }

/-- Orbits of oriented embeddings modulo `O_a^×`. -/
abbrev EmbOrb (k : OrderKind) (n : ℕ) := Quotient (embSetoid k n)

/-- Action of an odd-norm ideal `𝔞` on `EmbPt k n`, well-defined into `EmbOrb k n`. -/
noncomputable def idealActPt {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    (𝔞 : Ideal (QuadRing n)) (hodd : Odd (Ideal.absNorm 𝔞)) (p : EmbPt k n) : EmbOrb k n :=
  let h := exists_aligned_ideal_gen hm p.2.2 hodd
  Quotient.mk (embSetoid k n)
    ⟨h.choose, ⟨h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.2.2.2.2⟩⟩

lemma idealActPt_eq_of_gen {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {𝔞 : Ideal (QuadRing n)} (hodd : Odd (Ideal.absNorm 𝔞)) (p : EmbPt k n)
    {b : Fin (OrderKind.classNum k)} {g β : Hurwitz} (hβ : β ∈ embSet k n b)
    (hg_gen : ∀ z, z ∈ hurwitzLeftIdeal
        (embedQuad n p.2.1 (embSet_trace_norm hm p.2.2).1 (embSet_trace_norm hm p.2.2).2) 𝔞 ↔
      ∃ h, z = h * g)
    (hg_norm : g.norm = (Ideal.absNorm 𝔞 : ℤ))
    (hg_hom : OrderKind.inHom k b p.1 g = true) (hg_comm : g * p.2.1 = β * g) :
    idealActPt hm 𝔞 hodd p = Quotient.mk (embSetoid k n) ⟨b, ⟨β, hβ⟩⟩ := by
  dsimp only [idealActPt]
  set h := exists_aligned_ideal_gen hm p.2.2 hodd
  obtain ⟨hb, u, hun, huh, _, huc⟩ := aligned_ideal_gen_unique hm p.2.2 hodd
    h.choose_spec.choose_spec.choose_spec.1 hg_gen
    h.choose_spec.choose_spec.choose_spec.2.1 hg_norm
    h.choose_spec.choose_spec.choose_spec.2.2.1 hg_hom
    h.choose_spec.choose_spec.choose_spec.2.2.2.1 hg_comm
  exact Quotient.sound ⟨hb, u, hun, huh, huc⟩

/-- Well-defined action of an odd-norm ideal `𝔞` on `EmbOrb k n`. -/
noncomputable def idealAct {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    (𝔞 : Ideal (QuadRing n)) (hodd : Odd (Ideal.absNorm 𝔞)) : EmbOrb k n → EmbOrb k n :=
  Quotient.lift (idealActPt hm 𝔞 hodd) (by
    rintro ⟨a, ⟨α, hα⟩⟩ ⟨a', ⟨α', hα'⟩⟩ ⟨rfl, u, hu_norm, hu_hom, hu_comm⟩
    obtain ⟨b, g, β, hg_gen, hg_norm, hg_hom, hg_comm, hβ⟩ :=
      exists_aligned_ideal_gen hm hα hodd
    have hu_inv : u * u.conj = 1 := by rw [Hurwitz.mul_conj, hu_norm]; rfl
    have hu_inv' : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hu_norm]; rfl
    have hu_odd : u.norm % 2 = 1 := by rw [hu_norm]; norm_num
    have hconj_hom : OrderKind.inHom k a a u.conj = true :=
      OrderKind.inHom_conj_of_odd_norm k hu_odd hu_hom
    let g' := g * u.conj
    have hφ' : ∀ x : QuadRing n,
        embedQuad n α' (embSet_trace_norm hm hα').1 (embSet_trace_norm hm hα').2 x =
          u * embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2 x * u.conj := by
      intro x
      change ((x.re : Hurwitz) + (x.im : Hurwitz) * α') =
        u * ((x.re : Hurwitz) + (x.im : Hurwitz) * α) * u.conj
      have hα'_eq : α' = u * α * u.conj := by
        calc α' = (α' * u) * u.conj := by rw [mul_assoc, hu_inv, mul_one]
          _ = u * α * u.conj := by rw [← hu_comm]
      rw [hα'_eq, mul_add, add_mul, ← Hurwitz.intCast_mul_comm x.re u, mul_assoc (x.re : Hurwitz),
        hu_inv, mul_one, ← mul_assoc u, ← Hurwitz.intCast_mul_comm x.im u]
      simp only [mul_assoc]
    have hg'_gen : ∀ z, z ∈ hurwitzLeftIdeal
        (embedQuad n α' (embSet_trace_norm hm hα').1 (embSet_trace_norm hm hα').2) 𝔞 ↔
        ∃ h, z = h * g' := by
      intro z
      constructor
      · rintro ⟨l, hl, hz⟩
        have hzu : z * u ∈ hurwitzLeftIdeal
            (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2) 𝔞 := by
          refine ⟨l.map (fun p => (p.1 * u, p.2)), fun p hp => ?_, ?_⟩
          · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hl q hq
          · rw [hz]; clear hz hl
            induction l with
            | nil => simp
            | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons, add_mul]
              rw [ih, hφ' hd.2]
              simp only [mul_assoc, hu_inv', mul_one]
        obtain ⟨h, hh⟩ := (hg_gen (z * u)).mp hzu
        refine ⟨h, ?_⟩
        calc z = (z * u) * u.conj := by rw [mul_assoc, hu_inv, mul_one]
          _ = h * g' := by rw [hh, mul_assoc]
      · rintro ⟨h, rfl⟩
        have hhg : h * g ∈ hurwitzLeftIdeal
            (embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2) 𝔞 :=
          (hg_gen (h * g)).mpr ⟨h, rfl⟩
        rcases hhg with ⟨l, hl, hheq⟩
        refine ⟨l.map (fun p => (p.1 * u.conj, p.2)), fun p hp => ?_, ?_⟩
        · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hl q hq
        · calc h * g' = (h * g) * u.conj := (mul_assoc _ _ _).symm
            _ = (l.map fun p => p.1 * embedQuad n α _ _ p.2).sum * u.conj := by rw [hheq]
            _ = _ := by
              clear hheq hl
              induction l with
              | nil => simp
              | cons hd tl ih =>
                simp only [List.map_cons, List.sum_cons, add_mul]
                rw [ih, hφ' hd.2]
                simp only [mul_assoc]
                rw [← mul_assoc u.conj, hu_inv', one_mul]
    have hg'_norm : g'.norm = (Ideal.absNorm 𝔞 : ℤ) := by
      simp only [g', Hurwitz.norm_mul, Hurwitz.norm_conj, hu_norm, mul_one, hg_norm]
    have hg'_hom : OrderKind.inHom k b a g' = true := OrderKind.inHom_mul k hg_hom hconj_hom
    have hg'_comm : g' * α' = β * g' := by
      calc g' * α' = g * (u.conj * (α' * u) * u.conj) := by
            simp only [g', mul_assoc]; rw [hu_inv, mul_one]
        _ = g * (u.conj * (u * α) * u.conj) := by rw [← hu_comm]
        _ = (g * α) * u.conj := by simp only [← mul_assoc]; rw [mul_assoc g, hu_inv', mul_one]
        _ = β * g' := by rw [hg_comm, mul_assoc]
    rw [idealActPt_eq_of_gen hm hodd ⟨a, ⟨α, hα⟩⟩ hβ hg_gen hg_norm hg_hom hg_comm,
      idealActPt_eq_of_gen hm hodd ⟨a, ⟨α', hα'⟩⟩ hβ hg'_gen hg'_norm hg'_hom hg'_comm])

lemma idealAct_mul {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {𝔞 𝔟 : Ideal (QuadRing n)} (h𝔞 : Odd (Ideal.absNorm 𝔞)) (h𝔟 : Odd (Ideal.absNorm 𝔟))
    (x : EmbOrb k n) :
    idealAct hm (𝔞 * 𝔟) (by rw [map_mul]; exact h𝔞.mul h𝔟) x =
      idealAct hm 𝔞 h𝔞 (idealAct hm 𝔟 h𝔟 x) := by
  refine Quotient.inductionOn x fun ⟨a, ⟨α, hα⟩⟩ => ?_
  obtain ⟨b, g₁, β, hg₁_gen, hg₁_norm, hg₁_hom, hg₁_comm, hβ⟩ :=
    exists_aligned_ideal_gen hm hα h𝔟
  obtain ⟨c, g₂, γ, hg₂_gen, hg₂_norm, hg₂_hom, hg₂_comm, hγ⟩ :=
    exists_aligned_ideal_gen hm hβ h𝔞
  let φα := embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
  let φβ := embedQuad n β (embSet_trace_norm hm hβ).1 (embSet_trace_norm hm hβ).2
  have hg₁_all : ∀ r : QuadRing n, g₁ * φα r = φβ r * g₁ := fun r => by
    change g₁ * ((r.re : Hurwitz) + (r.im : Hurwitz) * α) =
      ((r.re : Hurwitz) + (r.im : Hurwitz) * β) * g₁
    rw [mul_add, add_mul, ← Hurwitz.intCast_mul_comm r.re g₁, ← mul_assoc,
      ← Hurwitz.intCast_mul_comm r.im g₁, mul_assoc, hg₁_comm, mul_assoc]
  have h𝔞𝔟_ne : 𝔞 * 𝔟 ≠ ⊥ := by
    intro h0; have := map_mul Ideal.absNorm 𝔞 𝔟; rw [h0, Ideal.absNorm_bot] at this
    exact Nat.not_odd_zero (this ▸ h𝔞.mul h𝔟)
  obtain ⟨g₁₂, hg₁₂_gen, hg₁₂_norm⟩ := exists_ideal_gen_norm_eq (embedQuad_star _ _) h𝔞𝔟_ne
  have hsub : ∀ z, z ∈ hurwitzLeftIdeal φα (𝔞 * 𝔟) → ∃ h, z = h * (g₂ * g₁) := by
    rintro z ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons hd tl ih =>
      obtain ⟨h2, hh2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      obtain ⟨s, hs, hds⟩ := ideal_mul_mem_exists_list (hl hd (List.mem_cons_self ..))
      have hterm : ∃ h1, φα hd.2 = h1 * (g₂ * g₁) := by
        rw [hds]; clear hds
        induction s with
        | nil => exact ⟨0, by simp⟩
        | cons pq st ihs =>
          obtain ⟨h_tail, hh_tail⟩ := ihs (fun r hr => hs r (List.mem_cons_of_mem _ hr))
          obtain ⟨hp, hq⟩ := hs pq (List.mem_cons_self ..)
          obtain ⟨k1, hk1⟩ := (hg₁_gen (φα pq.2)).mp (hurwitzLeftIdeal_mem_of_mem φα 𝔟 hq)
          obtain ⟨k2, hk2⟩ := (hg₂_gen (φβ pq.1)).mp (hurwitzLeftIdeal_mem_of_mem φβ 𝔞 hp)
          refine ⟨k1 * k2 + h_tail, ?_⟩
          simp only [List.map_cons, List.sum_cons, map_add, hh_tail]
          rw [mul_comm pq.1 pq.2, map_mul, hk1, mul_assoc, hg₁_all pq.1, hk2]
          noncomm_ring
      obtain ⟨h1, hh1⟩ := hterm
      refine ⟨hd.1 * h1 + h2, ?_⟩
      simp only [List.map_cons, List.sum_cons, hh1, hh2, add_mul, mul_assoc]
  obtain ⟨u, hu⟩ := hsub g₁₂ ((hg₁₂_gen g₁₂).mpr ⟨1, (one_mul g₁₂).symm⟩)
  have hu_norm : u.norm = 1 := by
    have h1 := congrArg Hurwitz.norm hu
    rw [Hurwitz.norm_mul, Hurwitz.norm_mul, hg₁₂_norm, hg₁_norm, hg₂_norm, map_mul, Nat.cast_mul] at h1
    have hpos : (0 : ℤ) < (Ideal.absNorm 𝔞 : ℤ) * (Ideal.absNorm 𝔟 : ℤ) := by
      have ha0 : Ideal.absNorm 𝔞 ≠ 0 := fun h => Nat.not_odd_zero (h ▸ h𝔞)
      have hb0 : Ideal.absNorm 𝔟 ≠ 0 := fun h => Nat.not_odd_zero (h ▸ h𝔟)
      positivity
    nlinarith
  have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hu_norm]; rfl
  have hg₂₁_gen : ∀ z, z ∈ hurwitzLeftIdeal φα (𝔞 * 𝔟) ↔ ∃ h, z = h * (g₂ * g₁) := by
    intro z; rw [hg₁₂_gen]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h * u, by rw [hu, mul_assoc]⟩
    · rintro ⟨h, rfl⟩
      refine ⟨h * u.conj, ?_⟩
      calc h * (g₂ * g₁) = h * ((u.conj * u) * (g₂ * g₁)) := by rw [hu_inv, one_mul]
        _ = (h * u.conj) * g₁₂ := by rw [hu]; simp only [mul_assoc]
  have hg₂₁_norm : (g₂ * g₁).norm = (Ideal.absNorm (𝔞 * 𝔟) : ℤ) := by
    rw [Hurwitz.norm_mul, hg₂_norm, hg₁_norm, map_mul, Nat.cast_mul]
  have hg₂₁_hom : OrderKind.inHom k c a (g₂ * g₁) = true := OrderKind.inHom_mul k hg₂_hom hg₁_hom
  have hg₂₁_comm : (g₂ * g₁) * α = γ * (g₂ * g₁) := by
    rw [mul_assoc, hg₁_comm, ← mul_assoc, hg₂_comm, mul_assoc]
  have h𝔞𝔟_odd : Odd (Ideal.absNorm (𝔞 * 𝔟)) := by rw [map_mul]; exact h𝔞.mul h𝔟
  change idealActPt hm (𝔞 * 𝔟) h𝔞𝔟_odd ⟨a, ⟨α, hα⟩⟩ =
    idealAct hm 𝔞 h𝔞 (idealActPt hm 𝔟 h𝔟 ⟨a, ⟨α, hα⟩⟩)
  rw [idealActPt_eq_of_gen hm h𝔟 ⟨a, ⟨α, hα⟩⟩ hβ hg₁_gen hg₁_norm hg₁_hom hg₁_comm]
  change idealActPt hm (𝔞 * 𝔟) h𝔞𝔟_odd ⟨a, ⟨α, hα⟩⟩ = idealActPt hm 𝔞 h𝔞 ⟨b, ⟨β, hβ⟩⟩
  rw [idealActPt_eq_of_gen hm h𝔞 ⟨b, ⟨β, hβ⟩⟩ hγ hg₂_gen hg₂_norm hg₂_hom hg₂_comm,
    idealActPt_eq_of_gen hm h𝔞𝔟_odd ⟨a, ⟨α, hα⟩⟩ hγ hg₂₁_gen hg₂₁_norm hg₂₁_hom hg₂₁_comm]

private lemma idealAct_congr {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {𝔞 𝔟 : Ideal (QuadRing n)} (heq : 𝔞 = 𝔟)
    (h𝔞 : Odd (Ideal.absNorm 𝔞)) (h𝔟 : Odd (Ideal.absNorm 𝔟)) (x : EmbOrb k n) :
    idealAct hm 𝔞 h𝔞 x = idealAct hm 𝔟 h𝔟 x := by
  subst heq; rfl

lemma idealAct_principal {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {γ : QuadRing n} (hodd : Odd (Ideal.absNorm (Ideal.span ({γ} : Set (QuadRing n)))))
    (x : EmbOrb k n) :
    idealAct hm (Ideal.span ({γ} : Set (QuadRing n))) hodd x = x := by
  refine Quotient.inductionOn x fun ⟨a, ⟨α, hα⟩⟩ => ?_
  let φα := embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
  have hg_gen : ∀ z, z ∈ hurwitzLeftIdeal φα (Ideal.span ({γ} : Set (QuadRing n))) ↔
      ∃ h, z = h * φα γ := by
    intro z
    constructor
    · rintro ⟨l, hl, rfl⟩
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons hd tl ih =>
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hl hd (List.mem_cons_self ..))
        obtain ⟨h2, hh2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        refine ⟨hd.1 * φα w + h2, ?_⟩
        simp only [List.map_cons, List.sum_cons, hh2, hw, mul_comm γ w, map_mul, add_mul, mul_assoc]
    · rintro ⟨h, rfl⟩
      exact hurwitzLeftIdeal_left_mul φα _ h (hurwitzLeftIdeal_mem_of_mem φα _ (Ideal.subset_span rfl))
  have hg_norm : (φα γ).norm = (Ideal.absNorm (Ideal.span ({γ} : Set (QuadRing n))) : ℤ) := by
    rw [embedQuad_norm, absNorm_span_singleton_quadRing,
      Int.natAbs_of_nonneg (quadRing_norm_nonneg γ)]
  have hg_hom : OrderKind.inHom k a a (φα γ) = true := embedQuad_inHom hm hα γ
  have hg_comm : φα γ * α = α * φα γ := by
    have h1 := embedQuad_omega (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
    rw [← h1, ← map_mul, ← map_mul, mul_comm]
  exact idealActPt_eq_of_gen hm hodd ⟨a, ⟨α, hα⟩⟩ hα hg_gen hg_norm hg_hom hg_comm

/-- The `ClassGroup (QuadRing n)` action on oriented embeddings modulo `O_a^×`. -/
noncomputable def classAct {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    (C : ClassGroup (QuadRing n)) (x : EmbOrb k n) : EmbOrb k n :=
  let h := exists_coprime_rep C (M := 2) (by norm_num)
  idealAct hm (h.choose : Ideal (QuadRing n)) (Nat.coprime_two_right.mp h.choose_spec.2) x

lemma classAct_eq_idealAct {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {𝔞 : (Ideal (QuadRing n))⁰} (hodd : Odd (Ideal.absNorm (𝔞 : Ideal (QuadRing n))))
    (x : EmbOrb k n) :
    classAct hm (ClassGroup.mk0 𝔞) x = idealAct hm (𝔞 : Ideal (QuadRing n)) hodd x := by
  dsimp only [classAct]
  set h := exists_coprime_rep (ClassGroup.mk0 𝔞) (M := 2) (by norm_num)
  set 𝔟 : (Ideal (QuadRing n))⁰ := h.choose
  have h𝔟_eq : ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔞 := h.choose_spec.1
  have h𝔟_odd : Odd (Ideal.absNorm (𝔟 : Ideal (QuadRing n))) :=
    Nat.coprime_two_right.mp h.choose_spec.2
  obtain ⟨𝔠, h𝔠_eq, h𝔠_cop⟩ := exists_coprime_rep (ClassGroup.mk0 𝔞)⁻¹ (M := 2) (by norm_num)
  have h𝔠_odd : Odd (Ideal.absNorm (𝔠 : Ideal (QuadRing n))) := Nat.coprime_two_right.mp h𝔠_cop
  have hprinc_a : ((𝔞 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (mul_mem 𝔞.2 𝔠.2)]
    have hsub : (⟨(𝔞 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)), mul_mem 𝔞.2 𝔠.2⟩ :
        (Ideal (QuadRing n))⁰) = 𝔞 * 𝔠 := rfl
    rw [hsub, map_mul, h𝔠_eq, mul_inv_cancel]
  have hprinc_b : ((𝔟 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (mul_mem 𝔟.2 𝔠.2)]
    have hsub : (⟨(𝔟 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)), mul_mem 𝔟.2 𝔠.2⟩ :
        (Ideal (QuadRing n))⁰) = 𝔟 * 𝔠 := rfl
    rw [hsub, map_mul, h𝔟_eq, h𝔠_eq, mul_inv_cancel]
  obtain ⟨γa, hγa⟩ := hprinc_a
  obtain ⟨γb, hγb⟩ := hprinc_b
  have hγa' : (𝔞 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)) = Ideal.span {γa} := hγa
  have hγb' : (𝔟 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)) = Ideal.span {γb} := hγb
  have hact_ac : ∀ y, idealAct hm ((𝔞 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)))
      (by rw [map_mul]; exact hodd.mul h𝔠_odd) y = y := fun y => by
    have hodd' : Odd (Ideal.absNorm (Ideal.span ({γa} : Set (QuadRing n)))) := by
      rw [← hγa', map_mul]; exact hodd.mul h𝔠_odd
    exact (idealAct_congr hm hγa' _ hodd' y).trans (idealAct_principal hm hodd' y)
  have hact_bc : ∀ y, idealAct hm ((𝔟 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)))
      (by rw [map_mul]; exact h𝔟_odd.mul h𝔠_odd) y = y := fun y => by
    have hodd' : Odd (Ideal.absNorm (Ideal.span ({γb} : Set (QuadRing n)))) := by
      rw [← hγb', map_mul]; exact h𝔟_odd.mul h𝔠_odd
    exact (idealAct_congr hm hγb' _ hodd' y).trans (idealAct_principal hm hodd' y)
  calc idealAct hm (𝔟 : Ideal (QuadRing n)) h𝔟_odd x
      = idealAct hm (𝔟 : Ideal (QuadRing n)) h𝔟_odd
          (idealAct hm ((𝔞 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)))
            (by rw [map_mul]; exact hodd.mul h𝔠_odd) x) := by
        rw [hact_ac]
    _ = idealAct hm (𝔟 : Ideal (QuadRing n)) h𝔟_odd
          (idealAct hm (𝔠 : Ideal (QuadRing n)) h𝔠_odd
            (idealAct hm (𝔞 : Ideal (QuadRing n)) hodd x)) := by
        congr 1
        exact (idealAct_congr hm (mul_comm _ _) _ (by rw [map_mul]; exact h𝔠_odd.mul hodd) x).trans
          (idealAct_mul hm h𝔠_odd hodd x)
    _ = idealAct hm ((𝔟 : Ideal (QuadRing n)) * (𝔠 : Ideal (QuadRing n)))
          (by rw [map_mul]; exact h𝔟_odd.mul h𝔠_odd)
          (idealAct hm (𝔞 : Ideal (QuadRing n)) hodd x) :=
        (idealAct_mul hm h𝔟_odd h𝔠_odd _).symm
    _ = idealAct hm (𝔞 : Ideal (QuadRing n)) hodd x := hact_bc _

lemma classAct_one {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    (x : EmbOrb k n) : classAct hm 1 x = x := by
  have h1 : ClassGroup.mk0 (1 : (Ideal (QuadRing n))⁰) = 1 := map_one _
  have hodd1 : Odd (Ideal.absNorm ((1 : (Ideal (QuadRing n))⁰) : Ideal (QuadRing n))) := by
    rw [OneMemClass.coe_one, Ideal.one_eq_top, Ideal.absNorm_top]; exact odd_one
  rw [← h1, classAct_eq_idealAct hm hodd1]
  have htop : ((1 : (Ideal (QuadRing n))⁰) : Ideal (QuadRing n)) =
      Ideal.span ({(1 : QuadRing n)} : Set (QuadRing n)) := by
    rw [OneMemClass.coe_one, Ideal.one_eq_top]; simp
  have hodd_sp : Odd (Ideal.absNorm (Ideal.span ({(1 : QuadRing n)} : Set (QuadRing n)))) := by
    rwa [← htop]
  exact (idealAct_congr hm htop hodd1 hodd_sp x).trans (idealAct_principal hm hodd_sp x)

lemma classAct_mul {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    (C₁ C₂ : ClassGroup (QuadRing n)) (x : EmbOrb k n) :
    classAct hm (C₁ * C₂) x = classAct hm C₁ (classAct hm C₂ x) := by
  obtain ⟨𝔞, rfl, h𝔞_cop⟩ := exists_coprime_rep C₁ (M := 2) (by norm_num)
  obtain ⟨𝔟, rfl, h𝔟_cop⟩ := exists_coprime_rep C₂ (M := 2) (by norm_num)
  have h𝔞_odd : Odd (Ideal.absNorm (𝔞 : Ideal (QuadRing n))) := Nat.coprime_two_right.mp h𝔞_cop
  have h𝔟_odd : Odd (Ideal.absNorm (𝔟 : Ideal (QuadRing n))) := Nat.coprime_two_right.mp h𝔟_cop
  have hmul_odd : Odd (Ideal.absNorm ((𝔞 * 𝔟 : (Ideal (QuadRing n))⁰) : Ideal (QuadRing n))) := by
    rw [Submonoid.coe_mul, map_mul]; exact h𝔞_odd.mul h𝔟_odd
  rw [← map_mul, classAct_eq_idealAct hm hmul_odd,
    classAct_eq_idealAct hm h𝔟_odd, classAct_eq_idealAct hm h𝔞_odd]
  exact idealAct_mul hm h𝔞_odd h𝔟_odd x

/-- Freeness of the `ClassGroup (QuadRing n)` action on `EmbOrb k n`. -/
theorem classAct_free {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {C : ClassGroup (QuadRing n)} {x : EmbOrb k n} (hfix : classAct hm C x = x) :
    C = 1 := by
  obtain ⟨𝔞, rfl, h𝔞_cop⟩ := exists_coprime_rep C (M := 2) (by norm_num)
  have h𝔞_odd : Odd (Ideal.absNorm (𝔞 : Ideal (QuadRing n))) := Nat.coprime_two_right.mp h𝔞_cop
  revert hfix
  refine Quotient.inductionOn x fun ⟨a, ⟨α, hα⟩⟩ hfix => ?_
  rw [classAct_eq_idealAct hm h𝔞_odd] at hfix
  obtain ⟨b, g, β, hg_gen, hg_norm, hg_hom, hg_comm, hβ⟩ :=
    exists_aligned_ideal_gen hm hα h𝔞_odd
  change idealActPt hm (𝔞 : Ideal (QuadRing n)) h𝔞_odd ⟨a, ⟨α, hα⟩⟩ = _ at hfix
  rw [idealActPt_eq_of_gen hm h𝔞_odd ⟨a, ⟨α, hα⟩⟩ hβ hg_gen hg_norm hg_hom hg_comm] at hfix
  rcases Quotient.exact hfix with ⟨rfl, u, hu_norm, _, hu_comm⟩
  let g' := u * g
  have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hu_norm]; rfl
  have hg'_comm : g' * α = α * g' := by
    calc (u * g) * α = u * (g * α) := mul_assoc _ _ _
      _ = u * (β * g) := by rw [hg_comm]
      _ = (u * β) * g := (mul_assoc _ _ _).symm
      _ = (α * u) * g := by rw [hu_comm]
      _ = α * (u * g) := mul_assoc _ _ _
  obtain ⟨γ, hγ⟩ := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα g').mp hg'_comm
  let φα := embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
  have hγ_norm : γ.norm = (Ideal.absNorm (𝔞 : Ideal (QuadRing n)) : ℤ) := by
    rw [← embedQuad_norm (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2 γ,
      hγ, show g'.norm = u.norm * g.norm from Hurwitz.norm_mul u g, hu_norm, one_mul, hg_norm]
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0, QuadraticAlgebra.norm_zero] at hγ_norm
    exact Nat.not_odd_zero (by have : Ideal.absNorm (𝔞 : Ideal (QuadRing n)) = 0 := by omega
                               rwa [this] at h𝔞_odd)
  have hle : (𝔞 : Ideal (QuadRing n)) ≤ Ideal.span ({γ} : Set (QuadRing n)) := by
    intro y hy
    obtain ⟨h, hh⟩ := (hg_gen (φα y)).mp (hurwitzLeftIdeal_mem_of_mem φα _ hy)
    have hmul : φα y = (h * u.conj) * φα γ := by
      rw [hγ]; change φα y = h * u.conj * (u * g)
      calc φα y = h * g := hh
        _ = h * ((u.conj * u) * g) := by rw [hu_inv, one_mul]
        _ = h * u.conj * (u * g) := by simp only [mul_assoc]
    have hcomm_hu : (h * u.conj) * α = α * (h * u.conj) := by
      have h1 : ((h * u.conj) * α - α * (h * u.conj)) * φα γ = 0 := by
        have hφα_comm : ∀ z : QuadRing n, φα z * α = α * φα z := fun z => by
          have := embedQuad_omega (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
          rw [← this, ← map_mul, ← map_mul, mul_comm]
        calc ((h * u.conj) * α - α * (h * u.conj)) * φα γ
            = (h * u.conj) * (α * φα γ) - α * ((h * u.conj) * φα γ) := by noncomm_ring
          _ = (h * u.conj) * (φα γ * α) - α * φα y := by rw [hφα_comm γ, ← hmul]
          _ = ((h * u.conj) * φα γ) * α - α * φα y := by simp only [mul_assoc]
          _ = φα y * α - α * φα y := by rw [← hmul]
          _ = 0 := by rw [hφα_comm y, sub_self]
      have hφα_ne : φα γ ≠ 0 := fun h0 => hγ_ne (embedQuad_injective _ _ (h0.trans (map_zero _).symm))
      exact sub_eq_zero.mp ((Hurwitz.mul_eq_zero_iff _ _).mp h1 |>.resolve_right hφα_ne)
    obtain ⟨q, hq⟩ := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα (h * u.conj)).mp hcomm_hu
    rw [← hq, ← map_mul] at hmul
    have hyq : y = q * γ := embedQuad_injective _ _ hmul
    exact Ideal.mem_span_singleton.mpr ⟨q, by rw [hyq, mul_comm]⟩
  have hsp_ne : Ideal.span ({γ} : Set (QuadRing n)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hγ_ne
  have hnorm_eq : Ideal.absNorm (𝔞 : Ideal (QuadRing n)) =
      Ideal.absNorm (Ideal.span ({γ} : Set (QuadRing n))) := by
    rw [absNorm_span_singleton_quadRing, hγ_norm, Int.natAbs_natCast]
  have heq : (𝔞 : Ideal (QuadRing n)) = Ideal.span ({γ} : Set (QuadRing n)) :=
    eq_of_le_of_absNorm_eq hle hsp_ne hnorm_eq
  exact (ClassGroup.mk0_eq_one_iff 𝔞.2).mpr ⟨⟨γ, heq⟩⟩

private theorem exists_class_of_action {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n) (p : EmbPt k n) (y : EmbOrb k n) (𝔞 : Ideal (QuadRing n))
    (ho : Odd (Ideal.absNorm 𝔞)) (h : idealActPt hm 𝔞 ho p = y) :
    ∃ C : ClassGroup (QuadRing n), classAct hm C (Quotient.mk (embSetoid k n) p) = y := by
  have hne : 𝔞 ≠ ⊥ := fun h0 => Nat.not_odd_zero (by rw [h0, Ideal.absNorm_bot] at ho; exact ho)
  let A : (Ideal (QuadRing n))⁰ := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero hne⟩
  have hmk : idealAct hm 𝔞 ho (Quotient.mk (embSetoid k n) p) = idealActPt hm 𝔞 ho p := rfl
  exact ⟨ClassGroup.mk0 A, (classAct_eq_idealAct hm (𝔞 := A) ho _).trans (hmk.trans h)⟩

/-- Transitivity of the `ClassGroup (QuadRing n)` action on `EmbOrb k n`. -/
theorem classAct_transitive {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    (x y : EmbOrb k n) : ∃ C : ClassGroup (QuadRing n), classAct hm C x = y := by
  refine Quotient.inductionOn₂ x y fun ⟨a, ⟨α, hα⟩⟩ ⟨b, ⟨β, hβ⟩⟩ => ?_
  obtain ⟨g₁, hcomm, hhom, hodd, hprim⟩ := exists_primitive_odd_intertwiner hm hα hβ
  obtain ⟨𝔞, h𝔞_norm, h𝔞_gen⟩ :=
    exists_odd_ideal_of_primitive_intertwiner hm hα hβ hcomm hodd hprim
  have h𝔞_odd : Odd (Ideal.absNorm 𝔞) := by
    rw [h𝔞_norm, Nat.odd_iff]
    have := Hurwitz.normNat_cast g₁; omega
  refine exists_class_of_action hm ⟨a, ⟨α, hα⟩⟩ _ 𝔞 h𝔞_odd ?_
  have hnorm_eq : g₁.norm = (Ideal.absNorm 𝔞 : ℤ) := by
    rw [h𝔞_norm, Hurwitz.normNat_cast]
  exact idealActPt_eq_of_gen hm h𝔞_odd ⟨a, ⟨α, hα⟩⟩ hβ h𝔞_gen hnorm_eq hhom hcomm

/-- `ClassGroup (QuadRing n)` acts simply transitively on `EmbOrb k n`. -/
theorem classAct_bijective {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    (x₀ : EmbOrb k n) : Function.Bijective (fun C : ClassGroup (QuadRing n) => classAct hm C x₀) := by
  constructor
  · intro C₁ C₂ h
    dsimp only at h
    have h1 : classAct hm (C₂⁻¹ * C₁) x₀ = x₀ := by
      rw [classAct_mul, h, ← classAct_mul, inv_mul_cancel, classAct_one]
    have h2 := classAct_free hm h1
    exact (inv_mul_eq_one.mp h2).symm
  · intro y; exact classAct_transitive hm x₀ y

/-- The finite unit group `O_a^× = { u ∈ ℋ | u.norm = 1 ∧ inHom k a a u = true }`. -/
def OUnitsFinset (k : OrderKind) (a : Fin (OrderKind.classNum k)) : Finset Hurwitz :=
  Hurwitz.unitsFinset.filter (fun u => OrderKind.inHom k a a u = true)

lemma card_OUnitsFinset (k : OrderKind) (a : Fin (OrderKind.classNum k)) :
    (OUnitsFinset k a).card = OrderKind.unitCount k a := by
  change OrderKind.H1 k a a = OrderKind.unitCount k a
  rw [OrderKind.H1_eq_diag]; simp

lemma mem_OUnitsFinset_iff (k : OrderKind) (a : Fin (OrderKind.classNum k)) (u : Hurwitz) :
    u ∈ OUnitsFinset k a ↔ u.norm = 1 ∧ OrderKind.inHom k a a u = true := by
  simp only [OUnitsFinset, Finset.mem_filter, Hurwitz.mem_unitsFinset_iff]

lemma embSet_conj_OUnit {k : OrderKind} {n : ℕ} {a : Fin (OrderKind.classNum k)}
    {u α : Hurwitz} (hu : u ∈ OUnitsFinset k a) (hα : α ∈ embSet k n a) :
    u * α * u.conj ∈ embSet k n a := by
  obtain ⟨hun, huh⟩ := (mem_OUnitsFinset_iff k a u).mp hu
  have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hun]; rfl
  exact embSet_conj_of_inHom (by rw [hun]; norm_num) huh
    (by simp only [mul_assoc, hu_inv, mul_one]) hα

/-- Canonical aligned point `(a_C, α_C)` obtained by acting on a fixed basepoint `(a₀, α₀)`. -/
noncomputable def alignedPointOfClass {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    (a₀ : Fin (OrderKind.classNum k)) (α₀ : Hurwitz) (hα₀ : α₀ ∈ embSet k n a₀)
    (C : ClassGroup (QuadRing n)) : EmbPt k n :=
  Quotient.out (classAct hm C (Quotient.mk (embSetoid k n) ⟨a₀, ⟨α₀, hα₀⟩⟩))

lemma alignedPointOfClass_mk {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    (a₀ : Fin (OrderKind.classNum k)) (α₀ : Hurwitz) (hα₀ : α₀ ∈ embSet k n a₀)
    (C : ClassGroup (QuadRing n)) :
    Quotient.mk (embSetoid k n) (alignedPointOfClass hm a₀ α₀ hα₀ C) =
      classAct hm C (Quotient.mk (embSetoid k n) ⟨a₀, ⟨α₀, hα₀⟩⟩) :=
  Quotient.out_eq _

/-- Any `O_a^×`-conjugation invariant function evaluates identically on any two aligned
representatives of the same ideal class `C`. -/
lemma eval_O_invariant_eq_of_orb_eq {k : OrderKind} {n : ℕ} {R : Type*}
    {F : Fin (OrderKind.classNum k) → Hurwitz → R}
    (hinv : ∀ a u α, u ∈ OUnitsFinset k a → α ∈ embSet k n a → F a (u * α * u.conj) = F a α)
    {p q : EmbPt k n} (heq : Quotient.mk (embSetoid k n) p = Quotient.mk (embSetoid k n) q) :
    F p.1 p.2.1 = F q.1 q.2.1 := by
  rcases p with ⟨a, ⟨α, hα⟩⟩
  rcases q with ⟨b, ⟨β, hβ⟩⟩
  rcases Quotient.exact heq with ⟨rfl, u, hun, huh, huc⟩
  have hu_inv : u * u.conj = 1 := by rw [Hurwitz.mul_conj, hun]; rfl
  have hβ_eq : β = u * α * u.conj := by
    calc β = (β * u) * u.conj := by rw [mul_assoc, hu_inv, mul_one]
      _ = u * α * u.conj := by rw [← huc]
  change F a α = F a β
  rw [hβ_eq, hinv a u α ((mem_OUnitsFinset_iff k a u).mpr ⟨hun, huh⟩) hα]

/-- Exact stabilizer count: for every `α ∈ embSet k n a`,
`#{ u ∈ O_a^× | u * α * u.conj = α } = quadUnitsCard n`. -/
lemma card_OUnits_stabilizer {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a : Fin (OrderKind.classNum k)} {α : Hurwitz} (hα : α ∈ embSet k n a) :
    ((OUnitsFinset k a).filter (fun u => u * α * u.conj = α)).card = quadUnitsCard n := by
  rw [← card_units_quadRing (n := n)]
  let φα := embedQuad n α (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2
  refine (Finset.card_bij (fun (u : (QuadRing n)ˣ) _ => φα (u : QuadRing n)) ?_ ?_ ?_).symm
  · intro u _
    rw [Finset.mem_filter, mem_OUnitsFinset_iff]
    have hu_norm : ((u : QuadRing n)).norm = 1 := by
      have h1 : (u : QuadRing n) * ((u⁻¹ : (QuadRing n)ˣ) : QuadRing n) = 1 := Units.mul_inv u
      have h2 := congrArg QuadraticAlgebra.norm h1
      rw [map_mul, map_one] at h2
      exact Int.eq_one_of_mul_eq_one_right (quadRing_norm_nonneg (u : QuadRing n)) h2
    have hφ_norm : (φα (u : QuadRing n)).norm = 1 := by rw [embedQuad_norm, hu_norm]
    have hφ_inv : (φα (u : QuadRing n)) * (φα (u : QuadRing n)).conj = 1 := by
      rw [Hurwitz.mul_conj, hφ_norm]; rfl
    have hcomm : φα (u : QuadRing n) * α = α * φα (u : QuadRing n) :=
      (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα _).mpr ⟨(u : QuadRing n), rfl⟩
    refine ⟨⟨hφ_norm, embedQuad_inHom hm hα _⟩, ?_⟩
    rw [hcomm, mul_assoc, hφ_inv, mul_one]
  · intro u₁ _ u₂ _ heq
    exact Units.ext (embedQuad_injective _ _ heq)
  · intro u hu
    rw [Finset.mem_filter, mem_OUnitsFinset_iff] at hu
    rcases hu with ⟨⟨hun, _⟩, hstab⟩
    have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hun]; rfl
    have hcomm : u * α = α * u := by
      calc u * α = (u * α) * (u.conj * u) := by rw [hu_inv, mul_one]
        _ = (u * α * u.conj) * u := by simp only [mul_assoc]
        _ = α * u := by rw [hstab]
    obtain ⟨x, hx⟩ := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα u).mp hcomm
    have hx_norm : x.norm = 1 := by
      rw [← embedQuad_norm (embSet_trace_norm hm hα).1 (embSet_trace_norm hm hα).2 x, hx, hun]
    have hx_star : x * star x = 1 := by
      ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
          QuadraticAlgebra.re_one]; linarith [quadRing_norm_eq x]
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
          QuadraticAlgebra.im_one]; ring
    let xu : (QuadRing n)ˣ := ⟨x, star x, hx_star, by rw [mul_comm]; exact hx_star⟩
    exact ⟨xu, Finset.mem_univ _, hx⟩

/-- Fundamental weighted orbit-sum formula: averaging any `O_a^×`-invariant function over all
oriented embeddings `(a, α)` with weight `1 / w_a` equals `1 / w_K` times the sum over
`ClassGroup (QuadRing n)`. -/
theorem sum_embSet_weighted_eq_sum_classGroup {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    (a₀ : Fin (OrderKind.classNum k)) (α₀ : Hurwitz) (hα₀ : α₀ ∈ embSet k n a₀)
    (F : Fin (OrderKind.classNum k) → Hurwitz → ℚ)
    (hinv : ∀ a u α, u ∈ OUnitsFinset k a → α ∈ embSet k n a → F a (u * α * u.conj) = F a α) :
    ∑ a : Fin (OrderKind.classNum k),
      (1 / (OrderKind.unitCount k a : ℚ)) * ∑ α ∈ (embSet_finite k n a).toFinset, F a α =
    (1 / (quadUnitsCard n : ℚ)) *
      ∑ C : ClassGroup (QuadRing n),
        F (alignedPointOfClass hm a₀ α₀ hα₀ C).1
          (alignedPointOfClass hm a₀ α₀ hα₀ C).2.1 := by
  classical
  let pt := alignedPointOfClass hm a₀ α₀ hα₀
  have hbij := classAct_bijective hm (Quotient.mk (embSetoid k n) ⟨a₀, ⟨α₀, hα₀⟩⟩)
  have hper_a : ∀ a : Fin (OrderKind.classNum k),
      (quadUnitsCard n : ℚ) * ∑ α ∈ (embSet_finite k n a).toFinset, F a α =
      (OrderKind.unitCount k a : ℚ) *
        ∑ C ∈ Finset.univ.filter (fun C : ClassGroup (QuadRing n) => (pt C).1 = a),
          F (pt C).1 (pt C).2.1 := by
    intro a
    let Ca : Finset (ClassGroup (QuadRing n)) := Finset.univ.filter (fun C => (pt C).1 = a)
    let Φ : ClassGroup (QuadRing n) × Hurwitz → Hurwitz := fun p => p.2 * (pt p.1).2.1 * p.2.conj
    have hmaps : ∀ p ∈ Ca ×ˢ OUnitsFinset k a, Φ p ∈ (embSet_finite k n a).toFinset := by
      rintro ⟨C, u⟩ hp
      simp only [Finset.mem_product, Ca, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Set.Finite.mem_toFinset]
      have hmem : (pt C).2.1 ∈ embSet k n a := hp.1 ▸ (pt C).2.2
      exact embSet_conj_OUnit hp.2 hmem
    have hfib_sum : ∑ p ∈ Ca ×ˢ OUnitsFinset k a, F a (Φ p) =
        ∑ α ∈ (embSet_finite k n a).toFinset,
          ∑ p ∈ (Ca ×ˢ OUnitsFinset k a).filter (fun p => Φ p = α), F a (Φ p) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun p => F a (Φ p))).symm
    have hlhs : ∑ p ∈ Ca ×ˢ OUnitsFinset k a, F a (Φ p) =
        (OrderKind.unitCount k a : ℚ) * ∑ C ∈ Ca, F (pt C).1 (pt C).2.1 := by
      rw [Finset.sum_product]
      have hterm : ∀ C ∈ Ca, ∑ u ∈ OUnitsFinset k a, F a (Φ (C, u)) =
          (OrderKind.unitCount k a : ℚ) * F (pt C).1 (pt C).2.1 := by
        intro C hC
        have hCa : (pt C).1 = a := (Finset.mem_filter.mp hC).2
        have hmem : (pt C).2.1 ∈ embSet k n a := hCa ▸ (pt C).2.2
        have hconst : ∀ u ∈ OUnitsFinset k a, F a (Φ (C, u)) = F (pt C).1 (pt C).2.1 := by
          intro u hu
          change F a (u * (pt C).2.1 * u.conj) = F (pt C).1 (pt C).2.1
          rw [hinv a u _ hu hmem]
          exact congrArg (fun b => F b (pt C).2.1) hCa.symm
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_OUnitsFinset, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hfib_card : ∀ α ∈ (embSet_finite k n a).toFinset,
        ((Ca ×ˢ OUnitsFinset k a).filter (fun p => Φ p = α)).card = quadUnitsCard n := by
      intro α hαf
      have hα : α ∈ embSet k n a := (Set.Finite.mem_toFinset _).mp hαf
      obtain ⟨C₀, hC₀⟩ := hbij.2 (Quotient.mk (embSetoid k n) ⟨a, ⟨α, hα⟩⟩)
      have hC₀_orb : Quotient.mk (embSetoid k n) (pt C₀) =
          Quotient.mk (embSetoid k n) ⟨a, ⟨α, hα⟩⟩ :=
        (alignedPointOfClass_mk hm a₀ α₀ hα₀ C₀).trans hC₀
      rcases Quotient.exact hC₀_orb with ⟨hpt_a, u₀, hu₀n, hu₀h, hu₀c⟩
      change (pt C₀).1 = a at hpt_a
      change u₀ * (pt C₀).2.1 = α * u₀ at hu₀c
      have hu₀_inv : u₀ * u₀.conj = 1 := by rw [Hurwitz.mul_conj, hu₀n]; rfl
      have hu₀_inv' : u₀.conj * u₀ = 1 := by rw [Hurwitz.conj_mul_self, hu₀n]; rfl
      have hα_eq : u₀ * (pt C₀).2.1 * u₀.conj = α := by
        calc u₀ * (pt C₀).2.1 * u₀.conj = (α * u₀) * u₀.conj := by rw [hu₀c]
          _ = α := by rw [mul_assoc, hu₀_inv, mul_one]
      rw [← card_OUnits_stabilizer hm hα]
      refine Finset.card_bij (fun p _ => p.2 * u₀.conj) ?_ ?_ ?_
      · rintro ⟨C, u⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Ca, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨hCa, hu⟩, hΦ⟩
        dsimp only [Φ] at hΦ
        have hC_orb : Quotient.mk (embSetoid k n) (pt C) =
            Quotient.mk (embSetoid k n) ⟨a, ⟨α, hα⟩⟩ := by
          obtain ⟨hun, huh⟩ := (mem_OUnitsFinset_iff k a u).mp hu
          have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hun]; rfl
          refine Quotient.sound ⟨hCa, u, hun, hCa.symm ▸ huh, ?_⟩
          calc u * (pt C).2.1 = (u * (pt C).2.1) * (u.conj * u) := by rw [hu_inv, mul_one]
            _ = (u * (pt C).2.1 * u.conj) * u := by simp only [mul_assoc]
            _ = α * u := by rw [hΦ]
        have hCC₀ : C = C₀ := hbij.1 ((alignedPointOfClass_mk hm a₀ α₀ hα₀ C).symm.trans
          (hC_orb.trans hC₀.symm))
        subst hCC₀
        obtain ⟨hun, huh⟩ := (mem_OUnitsFinset_iff k a u).mp hu
        refine ⟨(mem_OUnitsFinset_iff k a _).mpr ⟨by rw [Hurwitz.norm_mul, Hurwitz.norm_conj, hun, hu₀n, mul_one],
          OrderKind.inHom_mul k huh (hpt_a ▸ OrderKind.inHom_conj_of_odd_norm k (by rw [hu₀n]; norm_num) hu₀h)⟩, ?_⟩
        calc (u * u₀.conj) * α * (u * u₀.conj).conj
            = u * u₀.conj * (u₀ * (pt C).2.1 * u₀.conj) * (u₀ * u.conj) := by
              rw [← hα_eq, Hurwitz.conj_mul, Hurwitz.conj_conj]
          _ = u * (u₀.conj * u₀) * (pt C).2.1 * (u₀.conj * u₀) * u.conj := by simp only [mul_assoc]
          _ = u * (pt C).2.1 * u.conj := by rw [hu₀_inv', mul_one, mul_one]
          _ = α := hΦ
      · rintro ⟨C₁, u₁⟩ hp₁ ⟨C₂, u₂⟩ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Ca, Finset.mem_univ, true_and] at hp₁ hp₂
        have hCeq : ∀ C u, (pt C).1 = a → u ∈ OUnitsFinset k a → Φ (C, u) = α → C = C₀ := by
          intro C u hCa hu hΦ
          dsimp only [Φ] at hΦ
          obtain ⟨hun, huh⟩ := (mem_OUnitsFinset_iff k a u).mp hu
          have hu_inv : u.conj * u = 1 := by rw [Hurwitz.conj_mul_self, hun]; rfl
          have hC_orb : Quotient.mk (embSetoid k n) (pt C) =
              Quotient.mk (embSetoid k n) ⟨a, ⟨α, hα⟩⟩ :=
            Quotient.sound ⟨hCa, u, hun, hCa.symm ▸ huh, by
              calc u * (pt C).2.1 = (u * (pt C).2.1) * (u.conj * u) := by rw [hu_inv, mul_one]
                _ = (u * (pt C).2.1 * u.conj) * u := by simp only [mul_assoc]
                _ = α * u := by rw [hΦ]⟩
          exact hbij.1 ((alignedPointOfClass_mk hm a₀ α₀ hα₀ C).symm.trans (hC_orb.trans hC₀.symm))
        have h1 := hCeq C₁ u₁ hp₁.1.1 hp₁.1.2 hp₁.2
        have h2 := hCeq C₂ u₂ hp₂.1.1 hp₂.1.2 hp₂.2
        have hu12 : u₁ = u₂ := by
          calc u₁ = (u₁ * u₀.conj) * u₀ := by rw [mul_assoc, hu₀_inv', mul_one]
            _ = (u₂ * u₀.conj) * u₀ := by rw [heq]
            _ = u₂ := by rw [mul_assoc, hu₀_inv', mul_one]
        exact Prod.ext (h1.trans h2.symm) hu12
      · intro v hv
        rw [Finset.mem_filter] at hv
        rcases hv with ⟨hv_mem, hv_stab⟩
        obtain ⟨hvn, hvh⟩ := (mem_OUnitsFinset_iff k a v).mp hv_mem
        refine ⟨(C₀, v * u₀), ?_, by rw [mul_assoc, hu₀_inv, mul_one]⟩
        simp only [Finset.mem_filter, Finset.mem_product, Ca, Finset.mem_univ, true_and]
        refine ⟨⟨hpt_a, (mem_OUnitsFinset_iff k a _).mpr
            ⟨by rw [Hurwitz.norm_mul, hvn, hu₀n, mul_one], OrderKind.inHom_mul k hvh (hpt_a ▸ hu₀h)⟩⟩, ?_⟩
        dsimp only [Φ]
        calc (v * u₀) * (pt C₀).2.1 * (v * u₀).conj
            = v * (u₀ * (pt C₀).2.1 * u₀.conj) * v.conj := by rw [Hurwitz.conj_mul]; simp only [mul_assoc]
          _ = v * α * v.conj := by rw [hα_eq]
          _ = α := hv_stab
    have hrhs : ∑ α ∈ (embSet_finite k n a).toFinset,
        ∑ p ∈ (Ca ×ˢ OUnitsFinset k a).filter (fun p => Φ p = α), F a (Φ p) =
        (quadUnitsCard n : ℚ) * ∑ α ∈ (embSet_finite k n a).toFinset, F a α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hαf => ?_
      have hc : ∀ p ∈ (Ca ×ˢ OUnitsFinset k a).filter (fun p => Φ p = α), F a (Φ p) = F a α :=
        fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hfib_card α hαf, nsmul_eq_mul]
    rw [← hrhs, ← hfib_sum, hlhs]
  have hw_pos : (quadUnitsCard n : ℚ) ≠ 0 := by
    unfold quadUnitsCard; split_ifs <;> norm_num
  have hsum_a : ∑ a : Fin (OrderKind.classNum k),
      (1 / (OrderKind.unitCount k a : ℚ)) * ∑ α ∈ (embSet_finite k n a).toFinset, F a α =
      (1 / (quadUnitsCard n : ℚ)) *
        ∑ a : Fin (OrderKind.classNum k),
          ∑ C ∈ Finset.univ.filter (fun C : ClassGroup (QuadRing n) => (pt C).1 = a),
            F (pt C).1 (pt C).2.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hwa_pos : (OrderKind.unitCount k a : ℚ) ≠ 0 := by
      have := OrderKind.unitCount_pos k a; positivity
    have h := hper_a a
    field_simp [hw_pos, hwa_pos]
    linarith
  rw [hsum_a]
  congr 1
  exact Finset.sum_fiberwise (Finset.univ : Finset (ClassGroup (QuadRing n)))
    (fun C => (pt C).1) (fun C => F (pt C).1 (pt C).2.1)

/-- Corollary: `∑_a embVec k n a = h(-D) / w(-D)`. -/
theorem sum_embVec_eq_classNumber_div_units {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n) :
    ∑ a : Fin (OrderKind.classNum k), embVec k n a =
      (Nat.card (ClassGroup (QuadRing n)) : ℚ) / (quadUnitsCard n : ℚ) := by
  classical
  obtain ⟨a₀, α₀, hα₀⟩ := embSet_exists_basepoint hm
  have h := sum_embSet_weighted_eq_sum_classGroup hm a₀ α₀ hα₀ (fun _ _ => (1 : ℚ))
    (fun _ _ _ _ _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hlhs : ∑ a : Fin (OrderKind.classNum k), embVec k n a =
      ∑ a : Fin (OrderKind.classNum k),
        (1 / (OrderKind.unitCount k a : ℚ)) * ((embSet_finite k n a).toFinset.card : ℚ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [embVec, Set.ncard_eq_toFinset_card _ (embSet_finite k n a)]
    ring
  rw [hlhs, h, Finset.card_univ, Nat.card_eq_fintype_card]
  ring

/-- Double weighted orbit-sum formula for pairs of oriented embeddings `(a, α), (b, β)`. -/
theorem sum_embSet_pair_weighted_eq_sum_classGroup {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    (a₀ : Fin (OrderKind.classNum k)) (α₀ : Hurwitz) (hα₀ : α₀ ∈ embSet k n a₀)
    (F : Fin (OrderKind.classNum k) → Hurwitz → Fin (OrderKind.classNum k) → Hurwitz → ℚ)
    (hinvL : ∀ a u α b β, u ∈ OUnitsFinset k a → α ∈ embSet k n a → β ∈ embSet k n b →
      F a (u * α * u.conj) b β = F a α b β)
    (hinvR : ∀ a α b u β, u ∈ OUnitsFinset k b → α ∈ embSet k n a → β ∈ embSet k n b →
      F a α b (u * β * u.conj) = F a α b β) :
    ∑ a : Fin (OrderKind.classNum k), ∑ b : Fin (OrderKind.classNum k),
      (1 / ((OrderKind.unitCount k a : ℚ) * (OrderKind.unitCount k b : ℚ))) *
        ∑ α ∈ (embSet_finite k n a).toFinset, ∑ β ∈ (embSet_finite k n b).toFinset, F a α b β =
    (1 / ((quadUnitsCard n : ℚ) ^ 2)) *
      ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
        F (alignedPointOfClass hm a₀ α₀ hα₀ A).1 (alignedPointOfClass hm a₀ α₀ hα₀ A).2.1
          (alignedPointOfClass hm a₀ α₀ hα₀ B).1 (alignedPointOfClass hm a₀ α₀ hα₀ B).2.1 := by
  classical
  let pt := alignedPointOfClass hm a₀ α₀ hα₀
  let G : Fin (OrderKind.classNum k) → Hurwitz → ℚ := fun a α =>
    ∑ b : Fin (OrderKind.classNum k),
      (1 / (OrderKind.unitCount k b : ℚ)) * ∑ β ∈ (embSet_finite k n b).toFinset, F a α b β
  have hG_inv : ∀ a u α, u ∈ OUnitsFinset k a → α ∈ embSet k n a → G a (u * α * u.conj) = G a α := by
    intro a u α hu hα
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun β hβ => ?_
    exact hinvL a u α b β hu hα ((Set.Finite.mem_toFinset _).mp hβ)
  have h1 := sum_embSet_weighted_eq_sum_classGroup hm a₀ α₀ hα₀ G hG_inv
  have hlhs : ∑ a : Fin (OrderKind.classNum k), ∑ b : Fin (OrderKind.classNum k),
      (1 / ((OrderKind.unitCount k a : ℚ) * (OrderKind.unitCount k b : ℚ))) *
        ∑ α ∈ (embSet_finite k n a).toFinset, ∑ β ∈ (embSet_finite k n b).toFinset, F a α b β =
      ∑ a : Fin (OrderKind.classNum k),
        (1 / (OrderKind.unitCount k a : ℚ)) * ∑ α ∈ (embSet_finite k n a).toFinset, G a α := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [G, Finset.sum_comm (s := (embSet_finite k n a).toFinset), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hlhs, h1]
  have hrhs : ∀ A : ClassGroup (QuadRing n), G (pt A).1 (pt A).2.1 =
      (1 / (quadUnitsCard n : ℚ)) *
        ∑ B : ClassGroup (QuadRing n), F (pt A).1 (pt A).2.1 (pt B).1 (pt B).2.1 := fun A =>
    sum_embSet_weighted_eq_sum_classGroup hm a₀ α₀ hα₀
      (fun b β => F (pt A).1 (pt A).2.1 b β)
      (fun b u β hu hβ => hinvR (pt A).1 (pt A).2.1 b u β hu (pt A).2.2 hβ)
  dsimp only [pt] at hrhs
  simp_rw [hrhs]
  rw [← Finset.mul_sum, ← mul_assoc]
  ring

end ClassGroupTorsor

end Conjectures.MathEncyclopedia.TunnellConverseOdd
