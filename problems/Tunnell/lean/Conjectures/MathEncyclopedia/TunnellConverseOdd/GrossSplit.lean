import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossTorsor
import Mathlib.Tactic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open scoped nonZeroDivisors

/-!
# Orthogonal Lattice Splitting, Gram-Determinant Squeeze, and Genus Character at Basepoint

For any oriented embedding basepoint `(a₀, α₀)` with `α₀ ∈ embSet k n a₀`:
1. Defines `kScale k`, `cOrd k`, and `grossSgn k e`.
2. Constructs the basepoint order `O₀ = baseOrder k a₀` of index 16 in `Hurwitz`, and its
   orthogonal sublattices `K₀sub` and `J₀ = baseJSub k a₀ α₀`.
3. Proves `kScale k ∣ w.norm` for all `w ∈ J₀` via odd-norm local lifting.
4. Constructs the integral splitting `d_odd * u = φα₀ (splitPos u) + splitNeg u` with
   `splitPos u ∈ ramOddIdeal` and `splitNeg u ∈ J₀`.
5. Proves via `AddSubgroup.index_eq_natAbs_det` and the Gram-determinant squeeze that
   `[O₀ : K₀sub ⊔ J₀] = d_odd`, `Ideal.absNorm (jIdeal w₀) = kScale k * w₀.norm.natAbs`,
   and `splitPos` maps `O₀` surjectively onto `ramOddIdeal / (d_odd)`.
6. Evaluates `genusChar n e he (jClass hm hα₀) = grossSgn k e` via cyclic Lagrange identities.
-/

section ConstantsAndSigns

/-- Scale factor `kScale k` dividing `w.norm` on the orthogonal complement `J₀`. -/
def kScale : OrderKind → ℕ
  | .Rw => 32
  | .Ri => 8
  | .Rs2 => 4
  | .Rs10 => 4

/-- Order multiplicity `cOrd k`: `2` for `Rw`, `1` for `Ri, Rs2, Rs10`. -/
def cOrd : OrderKind → ℕ
  | .Rw => 2
  | .Ri => 1
  | .Rs2 => 1
  | .Rs10 => 1

/-- Explicit Gross genus sign `χ_e(C₀)` for odd `e ∣ oddPart n`. -/
def grossSgn (k : OrderKind) (e : ℕ) : ℤ :=
  (if e % 4 = 1 then (1 : ℤ) else -1) * kron (signedOdd e) (kScale k)

lemma kScale_pos (k : OrderKind) : 0 < kScale k := by cases k <;> decide

lemma cOrd_eq_ite {k : OrderKind} {n : ℕ} (hm : OrderMatches k n) :
    cOrd k = if n % 8 = 3 then 2 else 1 := by
  cases k <;> simp only [OrderMatches] at hm <;> simp only [cOrd] <;> split_ifs <;> omega

lemma kScale_mul_quadDisc {k : OrderKind} {n : ℕ} (hm : OrderMatches k n) :
    kScale k * quadDisc n = 32 * oddPart n := by
  cases k <;> simp only [OrderMatches] at hm <;> simp only [kScale, quadDisc, oddPart] <;>
    split_ifs <;> omega

lemma twoTorsion_card_mul_cOrd_order {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n) :
    cOrd k * Nat.card (classGroupTwoTorsion n) = 2 ^ (oddPart n).primeFactors.card := by
  rw [cOrd_eq_ite hm]
  exact twoTorsion_card_mul_cOrd (n := n)

lemma grossSgn_one (k : OrderKind) : grossSgn k 1 = 1 := by
  have hk1 : kron 1 (kScale k) = 1 := kron_one_left (kScale_pos k).ne'
  simp only [grossSgn, signedOdd]
  norm_num [hk1]

lemma kron_signedOdd_kScale_eq (k : OrderKind) {e : ℕ} (he : Odd e) :
    kron (signedOdd e) (kScale k) =
      match k with
      | .Rw => if e % 8 = 1 ∨ e % 8 = 7 then 1 else -1
      | .Ri => if e % 8 = 1 ∨ e % 8 = 7 then 1 else -1
      | .Rs2 => 1
      | .Rs10 => 1 := by
  have he_mod : e % 8 = 1 ∨ e % 8 = 3 ∨ e % 8 = 5 ∨ e % 8 = 7 := by
    rcases he with ⟨t, rfl⟩; omega
  have h2 : kron (signedOdd e) 2 = if e % 8 = 1 ∨ e % 8 = 7 then 1 else -1 := by
    rw [kron_two]; unfold kronTwo
    rcases he_mod with h | h | h | h
    · have hs : signedOdd e = (e : ℤ) := by unfold signedOdd; split_ifs <;> omega
      rw [hs]
      have h8' : (e : ℤ) % 8 = 1 := by omega
      simp [h, h8', show (e : ℤ) % 2 ≠ 0 by omega]
    · have hs : signedOdd e = -(e : ℤ) := by unfold signedOdd; split_ifs <;> omega
      rw [hs]
      have h8' : (-(e : ℤ)) % 8 = 5 := by omega
      have h2' : (e : ℤ) % 2 = 1 := by omega
      simp [h, h8', h2']
    · have hs : signedOdd e = (e : ℤ) := by unfold signedOdd; split_ifs <;> omega
      rw [hs]
      have h8' : (e : ℤ) % 8 = 5 := by omega
      simp [h, h8', show (e : ℤ) % 2 ≠ 0 by omega]
    · have hs : signedOdd e = -(e : ℤ) := by unfold signedOdd; split_ifs <;> omega
      rw [hs]
      have h8' : (-(e : ℤ)) % 8 = 1 := by omega
      have h2' : (e : ℤ) % 2 = 1 := by omega
      simp [h, h8', h2']
  cases k
  · rw [show kScale .Rw = 2 ^ 5 by decide, kron_pow _ (by norm_num), h2]
    split_ifs <;> norm_num
  · rw [show kScale .Ri = 2 ^ 3 by decide, kron_pow _ (by norm_num), h2]
    split_ifs <;> norm_num
  · rw [show kScale .Rs2 = 2 ^ 2 by decide, kron_pow _ (by norm_num), h2]
    split_ifs <;> norm_num
  · rw [show kScale .Rs10 = 2 ^ 2 by decide, kron_pow _ (by norm_num), h2]
    split_ifs <;> norm_num

lemma grossSgn_eq_explicit (k : OrderKind) {e : ℕ} (he : Odd e) :
    grossSgn k e =
      match k with
      | .Rw => if e % 8 = 1 ∨ e % 8 = 3 then 1 else -1
      | .Ri => if e % 8 = 1 ∨ e % 8 = 3 then 1 else -1
      | .Rs2 => if e % 4 = 1 then 1 else -1
      | .Rs10 => if e % 4 = 1 then 1 else -1 := by
  rw [grossSgn, kron_signedOdd_kScale_eq k he]
  have he_mod : e % 8 = 1 ∨ e % 8 = 3 ∨ e % 8 = 5 ∨ e % 8 = 7 := by
    rcases he with ⟨t, rfl⟩; omega
  cases k <;> rcases he_mod with h | h | h | h <;>
    simp only [h, show e % 4 = (e % 8) % 4 by omega] <;> norm_num

lemma grossSgn_mul (k : OrderKind) {e₁ e₂ : ℕ} (h1 : Odd e₁) (h2 : Odd e₂) :
    grossSgn k (e₁ * e₂) = grossSgn k e₁ * grossSgn k e₂ := by
  rw [grossSgn_eq_explicit k (h1.mul h2), grossSgn_eq_explicit k h1, grossSgn_eq_explicit k h2]
  have hm8 : (if (e₁ * e₂) % 8 = 1 ∨ (e₁ * e₂) % 8 = 3 then (1 : ℤ) else -1) =
      (if e₁ % 8 = 1 ∨ e₁ % 8 = 3 then 1 else -1) *
      (if e₂ % 8 = 1 ∨ e₂ % 8 = 3 then 1 else -1) := by
    have h1m : e₁ % 8 = 1 ∨ e₁ % 8 = 3 ∨ e₁ % 8 = 5 ∨ e₁ % 8 = 7 := by rcases h1 with ⟨t, rfl⟩; omega
    have h2m : e₂ % 8 = 1 ∨ e₂ % 8 = 3 ∨ e₂ % 8 = 5 ∨ e₂ % 8 = 7 := by rcases h2 with ⟨t, rfl⟩; omega
    have hmul : (e₁ * e₂) % 8 = (e₁ % 8 * (e₂ % 8)) % 8 := Nat.mul_mod e₁ e₂ 8
    rcases h1m with a | a | a | a <;> rcases h2m with b | b | b | b <;>
      rw [hmul, a, b] <;> norm_num
  have hm4 : (if (e₁ * e₂) % 4 = 1 then (1 : ℤ) else -1) =
      (if e₁ % 4 = 1 then 1 else -1) * (if e₂ % 4 = 1 then 1 else -1) := by
    have h1m : e₁ % 4 = 1 ∨ e₁ % 4 = 3 := by rcases h1 with ⟨t, rfl⟩; omega
    have h2m : e₂ % 4 = 1 ∨ e₂ % 4 = 3 := by rcases h2 with ⟨t, rfl⟩; omega
    have hmul : (e₁ * e₂) % 4 = (e₁ % 4 * (e₂ % 4)) % 4 := Nat.mul_mod e₁ e₂ 4
    rcases h1m with a | a <;> rcases h2m with b | b <;>
      rw [hmul, a, b] <;> norm_num
  cases k
  · exact hm8
  · exact hm8
  · exact hm4
  · exact hm4

lemma grossSgn_prime (k : OrderKind) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    grossSgn k p = jacobiSym (-(kScale k : ℤ)) p := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  rw [grossSgn_eq_explicit k hp_odd]
  have hneg : jacobiSym (-(kScale k : ℤ)) p = jacobiSym (-1) p * jacobiSym (kScale k : ℤ) p := by
    rw [show (-(kScale k : ℤ)) = (-1) * (kScale k : ℤ) by ring, jacobiSym.mul_left]
  rw [hneg, jacobiSym.at_neg_one hp_odd]
  have hχ4 : ZMod.χ₄ p = if p % 4 = 1 then (1 : ℤ) else -1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨t, rfl⟩; omega
    rcases this with h | h
    · rw [← ZMod.natCast_mod, h]; decide
    · rw [← ZMod.natCast_mod, h]; decide
  have hχ8 : ZMod.χ₈ p = if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℤ) else -1 := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by rcases hp_odd with ⟨t, rfl⟩; omega
    rcases this with h | h | h | h <;> rw [← ZMod.natCast_mod, h] <;> decide
  have hj2 : jacobiSym 2 p = ZMod.χ₈ p := jacobiSym.at_two hp_odd
  have hp_mod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by rcases hp_odd with ⟨t, rfl⟩; omega
  cases k
  · have h32 : ((kScale .Rw : ℕ) : ℤ) = 2 ^ 5 := by decide
    rw [h32, jacobiSym.pow_left, hj2, hχ4, hχ8]
    rcases hp_mod with h | h | h | h <;> simp only [h, show p % 4 = (p % 8) % 4 by omega] <;> norm_num
  · have h8 : ((kScale .Ri : ℕ) : ℤ) = 2 ^ 3 := by decide
    rw [h8, jacobiSym.pow_left, hj2, hχ4, hχ8]
    rcases hp_mod with h | h | h | h <;> simp only [h, show p % 4 = (p % 8) % 4 by omega] <;> norm_num
  · have h4 : ((kScale .Rs2 : ℕ) : ℤ) = 2 ^ 2 := by decide
    rw [h4, jacobiSym.pow_left, hj2, hχ4, hχ8]
    rcases hp_mod with h | h | h | h <;> simp only [h, show p % 4 = (p % 8) % 4 by omega] <;> norm_num
  · have h4 : ((kScale .Rs10 : ℕ) : ℤ) = 2 ^ 2 := by decide
    rw [h4, jacobiSym.pow_left, hj2, hχ4, hχ8]
    rcases hp_mod with h | h | h | h <;> simp only [h, show p % 4 = (p % 8) % 4 by omega] <;> norm_num

end ConstantsAndSigns

section BasepointOrder

/-- The basepoint order `O_{a₀} = { z ∈ Hurwitz | inHom k a₀ a₀ z = true }`. -/
def baseOrder (k : OrderKind) (a₀ : Fin (OrderKind.classNum k)) : AddSubgroup Hurwitz :=
  { add_mem' := fun hx hy => OrderKind.inHom_add k hx hy
    carrier := { z : Hurwitz | OrderKind.inHom k a₀ a₀ z = true }
    zero_mem' := by
      change OrderKind.inHom k a₀ a₀ 0 = true
      rw [OrderKind.inHom, map_zero, mul_zero, zero_mul]
      cases k <;> decide
    neg_mem' := fun hx => OrderKind.inHom_neg k hx }

lemma mem_baseOrder_iff {k : OrderKind} {a₀ : Fin (OrderKind.classNum k)} {z : Hurwitz} :
    z ∈ baseOrder k a₀ ↔ OrderKind.inHom k a₀ a₀ z = true := Iff.rfl

lemma baseOrder_one_mem (k : OrderKind) (a₀ : Fin (OrderKind.classNum k)) :
    (1 : Hurwitz) ∈ baseOrder k a₀ := OrderKind.inHom_one k a₀

lemma baseOrder_mul_mem {k : OrderKind} {a₀ : Fin (OrderKind.classNum k)} {x y : Hurwitz}
    (hx : x ∈ baseOrder k a₀) (hy : y ∈ baseOrder k a₀) : x * y ∈ baseOrder k a₀ :=
  OrderKind.inHom_mul k hx hy

lemma baseOrder_four_mul_mem (k : OrderKind) (a₀ : Fin (OrderKind.classNum k)) (x : Hurwitz) :
    (4 : Hurwitz) * x ∈ baseOrder k a₀ := by
  change OrderKind.inHom k a₀ a₀ ((4 : Hurwitz) * x) = true
  rw [OrderKind.inHom, map_mul, show (4 : Hurwitz) = ((4 : ℕ) : Hurwitz) from rfl,
    Hurwitz.ofHurwitz_natCast 4 4, show ((4 : ℕ) : ZMod 4) = 0 by decide]
  change OrderKind.inR4 k (OrderKind.rep4 k a₀ * (0 * HurwitzMod.ofHurwitz 4 x) *
    HurwitzMod.invMod4 (OrderKind.rep4 k a₀)) = true
  rw [zero_mul, mul_zero, zero_mul]
  cases k <;> decide

private def inR4Subgroup (k : OrderKind) : AddSubgroup (HurwitzMod 4) :=
  { add_mem' := fun hx hy => OrderKind.inR4_add k hx hy
    carrier := { x : HurwitzMod 4 | OrderKind.inR4 k x = true }
    zero_mem' := by cases k <;> decide
    neg_mem' := fun hx => by
      change OrderKind.inR4 k (-_) = true
      have h := OrderKind.inR4_smulZ k (-1 : ZMod 4) hx
      have hneg : ∀ y : HurwitzMod 4, HurwitzMod.smulZ (-1 : ZMod 4) y = -y := fun y => by
        apply HurwitzMod.ext <;> simp [HurwitzMod.smulZ]
      rwa [hneg] at h }

private lemma card_inR4Subgroup (k : OrderKind) : Nat.card (inR4Subgroup k) = 16 := by
  have heq : inR4Subgroup k ≃ (ZMod 4 × ZMod 4) := by
    cases k
    · exact ⟨fun x => (x.1.c0, x.1.c3),
        fun p => ⟨⟨p.1, 0, 0, p.2⟩, by simp [inR4Subgroup, OrderKind.inR4]⟩,
        fun ⟨⟨c0, c1, c2, c3⟩, hx⟩ => by
          change OrderKind.inR4 .Rw ⟨c0, c1, c2, c3⟩ = true at hx
          simp only [OrderKind.inR4, decide_eq_true_eq] at hx
          apply Subtype.ext; apply HurwitzMod.ext <;> simp [hx.1, hx.2],
        fun ⟨_, _⟩ => rfl⟩
    · exact ⟨fun x => (x.1.c0, x.1.c1),
        fun p => ⟨⟨p.1, p.2, 0, 0⟩, by simp [inR4Subgroup, OrderKind.inR4]⟩,
        fun ⟨⟨c0, c1, c2, c3⟩, hx⟩ => by
          change OrderKind.inR4 .Ri ⟨c0, c1, c2, c3⟩ = true at hx
          simp only [OrderKind.inR4, decide_eq_true_eq] at hx
          apply Subtype.ext; apply HurwitzMod.ext <;> simp [hx.1, hx.2],
        fun ⟨_, _⟩ => rfl⟩
    · exact ⟨fun x => (x.1.c0, x.1.c1),
        fun p => ⟨⟨p.1, p.2, p.2, 0⟩, by simp [inR4Subgroup, OrderKind.inR4]⟩,
        fun ⟨⟨c0, c1, c2, c3⟩, hx⟩ => by
          change OrderKind.inR4 .Rs2 ⟨c0, c1, c2, c3⟩ = true at hx
          simp only [OrderKind.inR4, decide_eq_true_eq] at hx
          apply Subtype.ext; apply HurwitzMod.ext <;> simp [hx.1, hx.2],
        fun ⟨_, _⟩ => rfl⟩
    · exact ⟨fun x => (x.1.c0, x.1.c1),
        fun p => ⟨⟨p.1, p.2, -p.2, 0⟩, by simp [inR4Subgroup, OrderKind.inR4]⟩,
        fun ⟨⟨c0, c1, c2, c3⟩, hx⟩ => by
          change OrderKind.inR4 .Rs10 ⟨c0, c1, c2, c3⟩ = true at hx
          simp only [OrderKind.inR4, decide_eq_true_eq] at hx
          have h2 : c2 = -c1 := eq_neg_of_add_eq_zero_right hx.1
          apply Subtype.ext; apply HurwitzMod.ext <;> simp [h2, hx.2],
        fun ⟨_, _⟩ => rfl⟩
  rw [Nat.card_congr heq]
  simp

private lemma card_hurwitzMod4 : Nat.card (HurwitzMod 4) = 256 := by
  have e : HurwitzMod 4 ≃ (ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) :=
    ⟨fun x => (x.c0, x.c1, x.c2, x.c3), fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩,
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  rw [Nat.card_congr e]
  simp

/-- Every basepoint order `O_{a₀}` has index 16 in `Hurwitz`. -/
lemma baseOrder_index (k : OrderKind) (a₀ : Fin (OrderKind.classNum k)) :
    (baseOrder k a₀).index = 16 := by
  let conjHom : HurwitzMod 4 →+ HurwitzMod 4 :=
    { toFun := fun x => OrderKind.rep4 k a₀ * x * HurwitzMod.invMod4 (OrderKind.rep4 k a₀)
      map_zero' := by simp
      map_add' := fun x y => by rw [mul_add, add_mul] }
  let φ : Hurwitz →+ HurwitzMod 4 := conjHom.comp (HurwitzMod.ofHurwitz 4).toAddMonoidHom
  have hφ_surj : Function.Surjective φ := by
    intro y
    let x4 : HurwitzMod 4 := HurwitzMod.invMod4 (OrderKind.rep4 k a₀) * y * OrderKind.rep4 k a₀
    refine ⟨⟨(x4.c0.val : ℤ), (x4.c1.val : ℤ), (x4.c2.val : ℤ), (x4.c3.val : ℤ)⟩, ?_⟩
    have hx : HurwitzMod.ofHurwitz 4 ⟨(x4.c0.val : ℤ), (x4.c1.val : ℤ), (x4.c2.val : ℤ), (x4.c3.val : ℤ)⟩ = x4 := by
      apply HurwitzMod.ext <;> simp [HurwitzMod.ofHurwitz]
    change OrderKind.rep4 k a₀ * HurwitzMod.ofHurwitz 4 _ * HurwitzMod.invMod4 (OrderKind.rep4 k a₀) = y
    rw [hx]
    dsimp only [x4]
    have hodd := OrderKind.rep4_isOddNorm k a₀
    calc OrderKind.rep4 k a₀ * (HurwitzMod.invMod4 (OrderKind.rep4 k a₀) * y * OrderKind.rep4 k a₀) *
          HurwitzMod.invMod4 (OrderKind.rep4 k a₀)
        = (OrderKind.rep4 k a₀ * HurwitzMod.invMod4 (OrderKind.rep4 k a₀)) * y *
          (OrderKind.rep4 k a₀ * HurwitzMod.invMod4 (OrderKind.rep4 k a₀)) := by simp only [mul_assoc]
      _ = y := by rw [HurwitzMod.mul_invMod4 hodd, one_mul, mul_one]
  have hcomap : baseOrder k a₀ = (inR4Subgroup k).comap φ := by
    ext z; rfl
  rw [hcomap, AddSubgroup.index_comap_of_surjective (inR4Subgroup k) hφ_surj]
  have hlag := AddSubgroup.card_mul_index (inR4Subgroup k)
  rw [card_inR4Subgroup, card_hurwitzMod4] at hlag
  omega

/-- The quadratic subring `K₀sub = φα₀(QuadRing n)` inside `Hurwitz`. -/
def baseKSub {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀) :
    AddSubgroup Hurwitz :=
  (embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2).range.toAddSubgroup

lemma baseKSub_le_baseOrder {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀) :
    baseKSub hm hα₀ ≤ baseOrder k a₀ := by
  rintro z ⟨x, rfl⟩
  exact embedQuad_inHom hm hα₀ x

/-- The orthogonal complement lattice `J₀ = { w ∈ O_{a₀} | w * α₀ = α₀.conj * w }`. -/
def baseJSub (k : OrderKind) (a₀ : Fin (OrderKind.classNum k)) (α₀ : Hurwitz) :
    AddSubgroup Hurwitz :=
  { add_mem' := fun hx hy => ⟨(baseOrder k a₀).add_mem hx.1 hy.1, by
      rw [add_mul, mul_add, hx.2, hy.2]⟩
    carrier := { w : Hurwitz | w ∈ baseOrder k a₀ ∧ w * α₀ = α₀.conj * w }
    zero_mem' := ⟨(baseOrder k a₀).zero_mem, by simp⟩
    neg_mem' := fun hx => ⟨(baseOrder k a₀).neg_mem hx.1, by
      rw [neg_mul, mul_neg, hx.2]⟩ }

lemma baseJSub_le_baseOrder (k : OrderKind) (a₀ : Fin (OrderKind.classNum k)) (α₀ : Hurwitz) :
    baseJSub k a₀ α₀ ≤ baseOrder k a₀ := fun _ hw => hw.1

lemma pure_imag_of_anticomm {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w : Hurwitz} (hw : w * α₀ = α₀.conj * w) :
    w.trace = 0 := by
  have hn_pos : 0 < n := by cases k <;> simp only [OrderMatches] at hm <;> omega
  -- Pure algebra via toQuat:
  have hθ_ne : (2 * α₀.c1 + α₀.c3) ^ 2 + (2 * α₀.c2 + α₀.c3) ^ 2 + α₀.c3 ^ 2 ≠ 0 := by
    have h4 := Hurwitz.four_mul_norm α₀
    cases k
    · have htr : 2 * α₀.c0 + α₀.c3 = 1 := hα₀.1
      have h4n : 4 * α₀.norm = (n : ℤ) + 1 := hα₀.2.1
      rw [htr] at h4; omega
    · have htr : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
      have hnm : α₀.norm = (n : ℤ) := hα₀.2.1
      rw [htr] at h4; omega
    · have htr : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
      have hnm : α₀.norm = (n : ℤ) := hα₀.2.1
      rw [htr] at h4; omega
    · have htr : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
      have hnm : α₀.norm = (n : ℤ) := hα₀.2.1
      rw [htr] at h4; omega
  have hq := congrArg Hurwitz.toQuat hw
  rw [Hurwitz.toQuat_mul, Hurwitz.toQuat_mul, Hurwitz.toQuat_conj] at hq
  have h1 := congrArg QuaternionAlgebra.imI hq
  have h2 := congrArg QuaternionAlgebra.imJ hq
  have h3 := congrArg QuaternionAlgebra.imK hq
  simp only [Hurwitz.toQuat, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] at h1 h2 h3
  have e1 : ((2 * w.c0 + w.c3 : ℤ) : ℚ) * ((2 * α₀.c1 + α₀.c3 : ℤ) : ℚ) = 0 := by
    push_cast; linarith
  have e2 : ((2 * w.c0 + w.c3 : ℤ) : ℚ) * ((2 * α₀.c2 + α₀.c3 : ℤ) : ℚ) = 0 := by
    push_cast; linarith
  have e3 : ((2 * w.c0 + w.c3 : ℤ) : ℚ) * ((α₀.c3 : ℤ) : ℚ) = 0 := by
    push_cast; linarith
  have e1' : (2 * w.c0 + w.c3) * (2 * α₀.c1 + α₀.c3) = 0 := by exact_mod_cast e1
  have e2' : (2 * w.c0 + w.c3) * (2 * α₀.c2 + α₀.c3) = 0 := by exact_mod_cast e2
  have e3' : (2 * w.c0 + w.c3) * α₀.c3 = 0 := by exact_mod_cast e3
  by_contra htr0
  change 2 * w.c0 + w.c3 ≠ 0 at htr0
  have c1 : 2 * α₀.c1 + α₀.c3 = 0 := (mul_eq_zero.mp e1').resolve_left htr0
  have c2 : 2 * α₀.c2 + α₀.c3 = 0 := (mul_eq_zero.mp e2').resolve_left htr0
  have c3 : α₀.c3 = 0 := (mul_eq_zero.mp e3').resolve_left htr0
  rw [c1, c2, c3] at hθ_ne; norm_num at hθ_ne

lemma baseJSub_trace_zero {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w : Hurwitz} (hw : w ∈ baseJSub k a₀ α₀) : w.trace = 0 :=
  pure_imag_of_anticomm hm hα₀ hw.2

lemma baseJSub_conj {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w : Hurwitz} (hw : w ∈ baseJSub k a₀ α₀) : w.conj = -w := by
  have htr : 2 * w.c0 + w.c3 = 0 := baseJSub_trace_zero hm hα₀ hw
  apply Hurwitz.ext
  · simp [Hurwitz.conj]; omega
  · simp [Hurwitz.conj]
  · simp [Hurwitz.conj]
  · simp [Hurwitz.conj]

lemma baseJSub_left_mul_quad {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (x : QuadRing n) {w : Hurwitz} (hw : w ∈ baseJSub k a₀ α₀) :
    embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x * w ∈
      baseJSub k a₀ α₀ := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have hφ_conj : φα x * α₀.conj = α₀.conj * φα x := by
    have h1 := embedQuad_omega (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
    have h2 : φα (star QuadraticAlgebra.omega) = α₀.conj := by
      rw [embedQuad_star, h1]
    rw [← h2, ← map_mul, ← map_mul, mul_comm]
  refine ⟨baseOrder_mul_mem (embedQuad_inHom hm hα₀ x) hw.1, ?_⟩
  calc (φα x * w) * α₀ = φα x * (w * α₀) := mul_assoc _ _ _
    _ = φα x * (α₀.conj * w) := by rw [hw.2]
    _ = (φα x * α₀.conj) * w := (mul_assoc _ _ _).symm
    _ = (α₀.conj * φα x) * w := by rw [hφ_conj]
    _ = α₀.conj * (φα x * w) := mul_assoc _ _ _

lemma baseJSub_right_mul_quad {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (x : QuadRing n) {w : Hurwitz} (hw : w ∈ baseJSub k a₀ α₀) :
    w * embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x =
      embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 (star x) * w := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have h1 : φα x = (x.re : Hurwitz) + (x.im : Hurwitz) * α₀ := rfl
  have h2 : φα (star x) = ((x.re : Hurwitz) + (x.im : Hurwitz) * α₀).conj := by
    rw [embedQuad_star, h1]
  rw [h1, h2, Hurwitz.conj_add, Hurwitz.conj_mul]
  have hre : (x.re : Hurwitz).conj = (x.re : Hurwitz) := by
    rw [Hurwitz.intCast_eq]; apply Hurwitz.ext <;> simp [Hurwitz.conj]
  have him : (x.im : Hurwitz).conj = (x.im : Hurwitz) := by
    rw [Hurwitz.intCast_eq]; apply Hurwitz.ext <;> simp [Hurwitz.conj]
  rw [hre, him, mul_add, add_mul, ← Hurwitz.intCast_mul_comm x.re w,
    ← mul_assoc, ← Hurwitz.intCast_mul_comm x.im w, mul_assoc, hw.2,
    ← mul_assoc (x.im : Hurwitz), Hurwitz.intCast_mul_comm x.im α₀.conj]

lemma baseJSub_exists_nonzero {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀) :
    ∃ w₀ ∈ baseJSub k a₀ α₀, w₀ ≠ 0 := by
  let θ₀ : Hurwitz := if k = .Rw then 2 * α₀ - 1 else α₀
  have hθ_sq : θ₀ * θ₀ = -(n : Hurwitz) := by
    cases k
    · dsimp only [θ₀]; simp only [↓reduceIte]
      have hc := Hurwitz.charpoly α₀
      rw [sq, hα₀.1, Int.cast_one, one_mul] at hc
      have h4nm : (4 : Hurwitz) * (α₀.norm : Hurwitz) = (n : Hurwitz) + 1 := by
        rw [show (4 : Hurwitz) = ((4 : ℤ) : Hurwitz) from rfl, ← Int.cast_mul, hα₀.2.1,
          Int.cast_add, Int.cast_natCast, Int.cast_one]
      calc (2 * α₀ - 1) * (2 * α₀ - 1)
          = (4 : Hurwitz) * (α₀ * α₀ - α₀ + (α₀.norm : Hurwitz)) -
              (4 : Hurwitz) * (α₀.norm : Hurwitz) + 1 := by noncomm_ring
        _ = -(n : Hurwitz) := by rw [hc, mul_zero, zero_sub, h4nm]; abel
    · dsimp only [θ₀]; simp only [reduceCtorEq, ↓reduceIte]
      have hc := Hurwitz.charpoly α₀
      rw [sq, hα₀.1, Int.cast_zero, zero_mul, sub_zero, hα₀.2.1, Int.cast_natCast] at hc
      calc α₀ * α₀ = (α₀ * α₀ + (n : Hurwitz)) - (n : Hurwitz) := by abel
        _ = -(n : Hurwitz) := by rw [hc, zero_sub]
    · dsimp only [θ₀]; simp only [reduceCtorEq, ↓reduceIte]
      have hc := Hurwitz.charpoly α₀
      rw [sq, hα₀.1, Int.cast_zero, zero_mul, sub_zero, hα₀.2.1, Int.cast_natCast] at hc
      calc α₀ * α₀ = (α₀ * α₀ + (n : Hurwitz)) - (n : Hurwitz) := by abel
        _ = -(n : Hurwitz) := by rw [hc, zero_sub]
    · dsimp only [θ₀]; simp only [reduceCtorEq, ↓reduceIte]
      have hc := Hurwitz.charpoly α₀
      rw [sq, hα₀.1, Int.cast_zero, zero_mul, sub_zero, hα₀.2.1, Int.cast_natCast] at hc
      calc α₀ * α₀ = (α₀ * α₀ + (n : Hurwitz)) - (n : Hurwitz) := by abel
        _ = -(n : Hurwitz) := by rw [hc, zero_sub]
  have hα_conj : ∀ w : Hurwitz, w * θ₀ = -θ₀ * w → w * α₀ = α₀.conj * w := by
    intro w hwt
    cases k
    · dsimp only [θ₀] at hwt; simp only [↓reduceIte] at hwt
      have hαc : α₀.conj = 1 - α₀ := by
        have h := Hurwitz.add_conj α₀
        rw [hα₀.1, Int.cast_one] at h
        calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
          _ = 1 - α₀ := by rw [h]
      rw [hαc]
      have h2 : ((2 : ℤ) : Hurwitz) * (w * α₀) = ((2 : ℤ) : Hurwitz) * ((1 - α₀) * w) := by
        have h2w : (2 : Hurwitz) * w = w * (2 : Hurwitz) := by
          simpa using Hurwitz.natCast_mul_comm 2 w
        calc ((2 : ℤ) : Hurwitz) * (w * α₀) = w * (2 * α₀ - 1) + w := by
              rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl, ← mul_assoc, h2w]; noncomm_ring
          _ = -(2 * α₀ - 1) * w + w := by rw [hwt]
          _ = ((2 : ℤ) : Hurwitz) * ((1 - α₀) * w) := by
              rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl]; noncomm_ring
      exact Hurwitz.intCast_mul_cancel (c := 2) (by norm_num) h2
    · dsimp only [θ₀] at hwt; simp only [reduceCtorEq, ↓reduceIte] at hwt
      have hαc : α₀.conj = -α₀ := by
        have h := Hurwitz.add_conj α₀; rw [hα₀.1, Int.cast_zero] at h
        calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
          _ = -α₀ := by rw [h, zero_sub]
      rw [hαc]; exact hwt
    · dsimp only [θ₀] at hwt; simp only [reduceCtorEq, ↓reduceIte] at hwt
      have hαc : α₀.conj = -α₀ := by
        have h := Hurwitz.add_conj α₀; rw [hα₀.1, Int.cast_zero] at h
        calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
          _ = -α₀ := by rw [h, zero_sub]
      rw [hαc]; exact hwt
    · dsimp only [θ₀] at hwt; simp only [reduceCtorEq, ↓reduceIte] at hwt
      have hαc : α₀.conj = -α₀ := by
        have h := Hurwitz.add_conj α₀; rw [hα₀.1, Int.cast_zero] at h
        calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
          _ = -α₀ := by rw [h, zero_sub]
      rw [hαc]; exact hwt
  have hex : ∃ e : Hurwitz, e * θ₀ ≠ θ₀ * e := by
    by_contra hall
    push Not at hall
    have h1 := hall ⟨0, 1, 0, 0⟩
    have h2 := hall ⟨0, 0, 1, 0⟩
    have hq1 := congrArg Hurwitz.toQuat h1
    have hq2 := congrArg Hurwitz.toQuat h2
    rw [Hurwitz.toQuat_mul, Hurwitz.toQuat_mul] at hq1 hq2
    have e1 := congrArg QuaternionAlgebra.imJ hq1
    have e2 := congrArg QuaternionAlgebra.imK hq1
    have e3 := congrArg QuaternionAlgebra.imK hq2
    simp only [Hurwitz.toQuat, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at e1 e2 e3
    ring_nf at e1 e2 e3
    have hc3 : (θ₀.c3 : ℚ) = 0 := by linarith
    have hc2 : (θ₀.c2 : ℚ) = 0 := by linarith
    have hc1 : (θ₀.c1 : ℚ) = 0 := by linarith
    have hθ_q : Hurwitz.toQuat θ₀ = ⟨(θ₀.c0 : ℚ) + (θ₀.c3 : ℚ) / 2, 0, 0, 0⟩ := by
      ext <;> simp [Hurwitz.toQuat, hc1, hc2, hc3]
    have hsq_q := congrArg Hurwitz.toQuat hθ_sq
    rw [Hurwitz.toQuat_mul, hθ_q] at hsq_q
    have hre := congrArg QuaternionAlgebra.re hsq_q
    simp only [QuaternionAlgebra.re_mul] at hre
    have hneg : Hurwitz.toQuat (-(n : Hurwitz)) = ⟨-(n : ℚ), 0, 0, 0⟩ := by
      rw [show -(n : Hurwitz) = ((-((n : ℤ)) : ℤ) : Hurwitz) by rw [Int.cast_neg, Int.cast_natCast],
        Hurwitz.intCast_eq]
      ext
      · simp [Hurwitz.toQuat]; ring
      · simp [Hurwitz.toQuat]
      · simp [Hurwitz.toQuat]
      · simp [Hurwitz.toQuat]
    rw [hneg] at hre
    have hn_pos : (0 : ℚ) < (n : ℚ) := by
      have : 0 < n := by cases k <;> simp only [OrderMatches] at hm <;> omega
      exact_mod_cast this
    nlinarith
  obtain ⟨e, he⟩ := hex
  let x := (n : Hurwitz) * e + θ₀ * e * θ₀
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hmul : x * θ₀ = (n : Hurwitz) * (e * θ₀ - θ₀ * e) := by
      have h2 : θ₀ * e * (θ₀ * θ₀) = -((n : Hurwitz) * (θ₀ * e)) := by
        rw [hθ_sq, mul_neg, ← Hurwitz.natCast_mul_comm n (θ₀ * e)]
      calc x * θ₀ = (n : Hurwitz) * (e * θ₀) + θ₀ * e * (θ₀ * θ₀) := by dsimp only [x]; noncomm_ring
        _ = (n : Hurwitz) * (e * θ₀) - (n : Hurwitz) * (θ₀ * e) := by rw [h2]; abel
        _ = (n : Hurwitz) * (e * θ₀ - θ₀ * e) := (mul_sub _ _ _).symm
    rw [hx0, zero_mul] at hmul
    have hne0 : ((n : ℤ) : Hurwitz) * (e * θ₀ - θ₀ * e) = ((n : ℤ) : Hurwitz) * 0 := by
      rw [Int.cast_natCast, ← hmul, mul_zero]
    have hn_ne : (n : ℤ) ≠ 0 := by cases k <;> simp only [OrderMatches] at hm <;> omega
    exact he (sub_eq_zero.mp (Hurwitz.intCast_mul_cancel hn_ne hne0))
  have hx_anti : x * θ₀ = -θ₀ * x := by
    have h1 : θ₀ * e * (θ₀ * θ₀) = -((n : Hurwitz) * (θ₀ * e)) := by
      rw [hθ_sq, mul_neg, ← Hurwitz.natCast_mul_comm n (θ₀ * e)]
    have h2 : (θ₀ * θ₀) * (e * θ₀) = -((n : Hurwitz) * (e * θ₀)) := by
      rw [hθ_sq, neg_mul]
    have h3 : θ₀ * ((n : Hurwitz) * e) = (n : Hurwitz) * (θ₀ * e) := by
      rw [← mul_assoc, ← Hurwitz.natCast_mul_comm n θ₀, mul_assoc]
    calc x * θ₀ = (n : Hurwitz) * (e * θ₀) + θ₀ * e * (θ₀ * θ₀) := by dsimp only [x]; noncomm_ring
      _ = (n : Hurwitz) * (e * θ₀) - (n : Hurwitz) * (θ₀ * e) := by rw [h1]; abel
      _ = -((n : Hurwitz) * (θ₀ * e)) - (-((n : Hurwitz) * (e * θ₀))) := by abel
      _ = -(θ₀ * ((n : Hurwitz) * e)) - (θ₀ * θ₀) * (e * θ₀) := by rw [h3, h2]
      _ = -θ₀ * x := by dsimp only [x]; noncomm_ring
  refine ⟨(4 : Hurwitz) * x, ⟨baseOrder_four_mul_mem k a₀ x, hα_conj _ ?_⟩, ?_⟩
  · have h4θ : (4 : Hurwitz) * θ₀ = θ₀ * (4 : Hurwitz) := by
      simpa using Hurwitz.natCast_mul_comm 4 θ₀
    calc ((4 : Hurwitz) * x) * θ₀ = (4 : Hurwitz) * (x * θ₀) := mul_assoc _ _ _
      _ = (4 : Hurwitz) * (-θ₀ * x) := by rw [hx_anti]
      _ = -((4 : Hurwitz) * θ₀) * x := by noncomm_ring
      _ = -(θ₀ * (4 : Hurwitz)) * x := by rw [h4θ]
      _ = -θ₀ * ((4 : Hurwitz) * x) := by noncomm_ring
  · intro h0
    have : ((4 : ℤ) : Hurwitz) * x = ((4 : ℤ) : Hurwitz) * 0 := by rw [mul_zero]; exact h0
    exact hx_ne (Hurwitz.intCast_mul_cancel (c := 4) (by norm_num) this)

end BasepointOrder

section NormDivisibility

private lemma ofHurwitz_c0 (m : ℕ) (x : Hurwitz) : (HurwitzMod.ofHurwitz m x).c0 = (x.c0 : ZMod m) := rfl
private lemma ofHurwitz_c1 (m : ℕ) (x : Hurwitz) : (HurwitzMod.ofHurwitz m x).c1 = (x.c1 : ZMod m) := rfl
private lemma ofHurwitz_c2 (m : ℕ) (x : Hurwitz) : (HurwitzMod.ofHurwitz m x).c2 = (x.c2 : ZMod m) := rfl
private lemma ofHurwitz_c3 (m : ℕ) (x : Hurwitz) : (HurwitzMod.ofHurwitz m x).c3 = (x.c3 : ZMod m) := rfl

lemma anticomm_orth_int {w α : Hurwitz} (htr : w.trace = 0) (hanti : w * α = α.conj * w) :
    (2 * w.c1 + w.c3) * (2 * α.c1 + α.c3) +
    (2 * w.c2 + w.c3) * (2 * α.c2 + α.c3) + w.c3 * α.c3 = 0 := by
  have hq := congrArg Hurwitz.toQuat hanti
  rw [Hurwitz.toQuat_mul, Hurwitz.toQuat_mul, Hurwitz.toQuat_conj] at hq
  have hre := congrArg QuaternionAlgebra.re hq
  simp only [Hurwitz.toQuat, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] at hre
  have htr0 : (2 * w.c0 + w.c3 : ℚ) = 0 := by exact_mod_cast htr
  have hrat : ((2 * w.c1 + w.c3 : ℤ) : ℚ) * ((2 * α.c1 + α.c3 : ℤ) : ℚ) +
      ((2 * w.c2 + w.c3 : ℤ) : ℚ) * ((2 * α.c2 + α.c3 : ℤ) : ℚ) +
      (w.c3 : ℚ) * (α.c3 : ℚ) = 0 := by
    push_cast; ring_nf at hre ⊢; linarith
  exact_mod_cast hrat

/-- Divisibility of orthogonal norms by `kScale k`: every `w ∈ J₀` satisfies `kScale k ∣ w.norm`. -/
theorem baseJSub_norm_dvd {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w : Hurwitz} (hw : w ∈ baseJSub k a₀ α₀) :
    (kScale k : ℤ) ∣ w.norm := by
  have htα : OrderKind.inTarget8 k (OrderKind.localParam k n) a₀ (HurwitzMod.ofHurwitz 8 α₀) = true := by
    cases k <;> exact hα₀.2.2
  rw [OrderKind.inTarget8_iff_lift rfl, OrderKind.inOrb8_iff_exists_r8] at htα
  rcases htα with ⟨r8, hr8_in, hr8_odd, hr8_eq⟩
  have ha8_odd := OrderKind.rep8_isOddNorm k a₀
  let R8 : HurwitzMod 8 := r8 * OrderKind.rep8 k a₀
  let R₁ : Hurwitz := ⟨(R8.c0.val : ℤ), (R8.c1.val : ℤ), (R8.c2.val : ℤ), (R8.c3.val : ℤ)⟩
  have hR8 : HurwitzMod.ofHurwitz 8 R₁ = R8 := by apply HurwitzMod.ext <;> simp [HurwitzMod.ofHurwitz, R₁]
  have hR8_odd : HurwitzMod.IsOddNorm8 R8 := HurwitzMod.isOddNorm8_mul hr8_odd ha8_odd
  have hR1_odd : R₁.norm % 2 = 1 := (HurwitzMod.isOddNorm8_ofHurwitz_iff R₁).mp (hR8.symm ▸ hR8_odd)
  let w' : Hurwitz := R₁ * w * R₁.conj
  let α' : Hurwitz := R₁ * α₀ * R₁.conj
  have hw'_inR4 : OrderKind.inR4 k (HurwitzMod.ofHurwitz 4 w') = true := by
    have h4 : HurwitzMod.ofHurwitz 4 w' =
        HurwitzMod.ofScalar (R₁.norm : ZMod 4) *
          (HurwitzMod.proj8to4 r8 *
            (OrderKind.rep4 k a₀ * HurwitzMod.ofHurwitz 4 w *
              HurwitzMod.invMod4 (OrderKind.rep4 k a₀)) *
            HurwitzMod.invMod4 (HurwitzMod.proj8to4 r8)) := by
      have hR4 : HurwitzMod.ofHurwitz 4 R₁ = HurwitzMod.proj8to4 r8 * OrderKind.rep4 k a₀ := by
        rw [← HurwitzMod.proj8to4_ofHurwitz, hR8, map_mul]; rfl
      have hRc4 : HurwitzMod.ofHurwitz 4 R₁.conj =
          HurwitzMod.ofScalar (R₁.norm : ZMod 4) *
            (HurwitzMod.invMod4 (OrderKind.rep4 k a₀) * HurwitzMod.invMod4 (HurwitzMod.proj8to4 r8)) := by
        have hmul : HurwitzMod.ofHurwitz 4 R₁ * HurwitzMod.ofHurwitz 4 R₁.conj =
            HurwitzMod.ofScalar (R₁.norm : ZMod 4) := by
          rw [← map_mul, Hurwitz.mul_conj, Hurwitz.ofHurwitz_intCast]
        have hr4_odd : HurwitzMod.IsOddNorm4 (HurwitzMod.proj8to4 r8) :=
          (HurwitzMod.isOddNorm8_iff_proj r8).mp hr8_odd
        have ha4_odd := OrderKind.rep4_isOddNorm k a₀
        calc HurwitzMod.ofHurwitz 4 R₁.conj
            = (HurwitzMod.invMod4 (OrderKind.rep4 k a₀) * HurwitzMod.invMod4 (HurwitzMod.proj8to4 r8)) *
                (HurwitzMod.ofHurwitz 4 R₁ * HurwitzMod.ofHurwitz 4 R₁.conj) := by
              rw [hR4]; simp only [mul_assoc]
              rw [← mul_assoc (HurwitzMod.invMod4 (HurwitzMod.proj8to4 r8)),
                HurwitzMod.invMod4_mul hr4_odd, one_mul,
                ← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 k a₀)),
                HurwitzMod.invMod4_mul ha4_odd, one_mul]
          _ = HurwitzMod.ofScalar (R₁.norm : ZMod 4) *
                (HurwitzMod.invMod4 (OrderKind.rep4 k a₀) * HurwitzMod.invMod4 (HurwitzMod.proj8to4 r8)) := by
              rw [hmul, HurwitzMod.ofScalar_mul_comm]
      dsimp only [w']
      rw [map_mul, map_mul, hR4, hRc4]
      rw [← mul_assoc (HurwitzMod.proj8to4 r8 * OrderKind.rep4 k a₀ * HurwitzMod.ofHurwitz 4 w),
        ← HurwitzMod.ofScalar_mul_comm]
      simp only [mul_assoc]
    rw [h4, HurwitzMod.ofScalar_mul]
    exact OrderKind.inR4_smulZ k _ (OrderKind.inR4_mul k (OrderKind.inR4_mul k hr8_in hw.1)
      (OrderKind.inR4_invMod4 k hr8_in))
  have hα'_mod8 : HurwitzMod.ofHurwitz 8 α' =
      HurwitzMod.ofScalar (R₁.norm : ZMod 8) * OrderKind.targ8 k (OrderKind.localParam k n) := by
    have hRc8 : HurwitzMod.ofHurwitz 8 R₁.conj =
        HurwitzMod.ofScalar (R₁.norm : ZMod 8) * HurwitzMod.invMod8 R8 := by
      have hmul : R8 * HurwitzMod.ofHurwitz 8 R₁.conj = HurwitzMod.ofScalar (R₁.norm : ZMod 8) := by
        rw [← hR8, ← map_mul, Hurwitz.mul_conj, Hurwitz.ofHurwitz_intCast]
      calc HurwitzMod.ofHurwitz 8 R₁.conj
          = HurwitzMod.invMod8 R8 * (R8 * HurwitzMod.ofHurwitz 8 R₁.conj) := by
            rw [← mul_assoc, HurwitzMod.invMod8_mul hR8_odd, one_mul]
        _ = HurwitzMod.ofScalar (R₁.norm : ZMod 8) * HurwitzMod.invMod8 R8 := by
            rw [hmul, HurwitzMod.ofScalar_mul_comm]
    have hinvR8 : HurwitzMod.invMod8 R8 = HurwitzMod.invMod8 (OrderKind.rep8 k a₀) * HurwitzMod.invMod8 r8 := by
      have hmul : R8 * (HurwitzMod.invMod8 (OrderKind.rep8 k a₀) * HurwitzMod.invMod8 r8) = 1 := by
        dsimp only [R8]; simp only [mul_assoc]
        rw [← mul_assoc (OrderKind.rep8 k a₀), HurwitzMod.mul_invMod8 ha8_odd, one_mul,
          HurwitzMod.mul_invMod8 hr8_odd]
      calc HurwitzMod.invMod8 R8 = HurwitzMod.invMod8 R8 * 1 := (mul_one _).symm
        _ = HurwitzMod.invMod8 R8 * (R8 * (HurwitzMod.invMod8 (OrderKind.rep8 k a₀) * HurwitzMod.invMod8 r8)) := by
            rw [hmul]
        _ = HurwitzMod.invMod8 (OrderKind.rep8 k a₀) * HurwitzMod.invMod8 r8 := by
            rw [← mul_assoc, HurwitzMod.invMod8_mul hR8_odd, one_mul]
    dsimp only [α']
    rw [map_mul, map_mul, hR8, hRc8, hinvR8]
    calc R8 * HurwitzMod.ofHurwitz 8 α₀ *
          (HurwitzMod.ofScalar (R₁.norm : ZMod 8) *
            (HurwitzMod.invMod8 (OrderKind.rep8 k a₀) * HurwitzMod.invMod8 r8))
        = HurwitzMod.ofScalar (R₁.norm : ZMod 8) *
            (r8 * (OrderKind.rep8 k a₀ * HurwitzMod.ofHurwitz 8 α₀ *
              HurwitzMod.invMod8 (OrderKind.rep8 k a₀)) * HurwitzMod.invMod8 r8) := by
          dsimp only [R8]
          rw [← mul_assoc (r8 * OrderKind.rep8 k a₀ * HurwitzMod.ofHurwitz 8 α₀),
            ← HurwitzMod.ofScalar_mul_comm]
          simp only [mul_assoc]
      _ = HurwitzMod.ofScalar (R₁.norm : ZMod 8) * OrderKind.targ8 k (OrderKind.localParam k n) := by
          rw [← hr8_eq]
          simp only [mul_assoc]
          rw [← mul_assoc r8, HurwitzMod.mul_invMod8 hr8_odd, one_mul, mul_one]
  have hw'_tr : w'.trace = 0 := by
    have htr : ∀ x y : Hurwitz, (x * y).trace = (y * x).trace := fun x y => by
      simp only [Hurwitz.trace, Hurwitz.mul_c0, Hurwitz.mul_c3]; ring
    calc w'.trace = (R₁.conj * (R₁ * w)).trace := htr _ _
      _ = ((R₁.conj * R₁) * w).trace := by rw [mul_assoc]
      _ = ((R₁.norm : Hurwitz) * w).trace := by rw [Hurwitz.conj_mul_self]
      _ = R₁.norm * w.trace := by rw [Hurwitz.intCast_eq]; simp [Hurwitz.trace]; ring
      _ = 0 := by rw [baseJSub_trace_zero hm hα₀ hw, mul_zero]
  have hw'_anti : w' * α' = α'.conj * w' := by
    have h1 : R₁.conj * R₁ = (R₁.norm : Hurwitz) := Hurwitz.conj_mul_self R₁
    have hαc : α'.conj = R₁ * α₀.conj * R₁.conj := by
      dsimp only [α']; rw [Hurwitz.conj_mul, Hurwitz.conj_mul, Hurwitz.conj_conj, mul_assoc]
    rw [hαc]
    calc w' * α' = R₁ * w * (R₁.conj * R₁) * α₀ * R₁.conj := by dsimp only [w', α']; simp only [mul_assoc]
      _ = (R₁.norm : Hurwitz) * (R₁ * (w * α₀) * R₁.conj) := by
          rw [h1, ← Hurwitz.intCast_mul_comm R₁.norm (R₁ * w)]; simp only [mul_assoc]
      _ = (R₁.norm : Hurwitz) * (R₁ * (α₀.conj * w) * R₁.conj) := by rw [hw.2]
      _ = R₁ * α₀.conj * (R₁.conj * R₁) * w * R₁.conj := by
          rw [h1, ← Hurwitz.intCast_mul_comm R₁.norm (R₁ * α₀.conj)]; simp only [mul_assoc]
      _ = R₁ * α₀.conj * R₁.conj * w' := by dsimp only [w']; simp only [mul_assoc]
  -- Extract exact orthogonality in ℤ:
  have horth : (2 * w'.c1 + w'.c3) * (2 * α'.c1 + α'.c3) +
      (2 * w'.c2 + w'.c3) * (2 * α'.c2 + α'.c3) + w'.c3 * α'.c3 = 0 :=
    anticomm_orth_int hw'_tr hw'_anti
  have hw'_c3 : w'.c3 = -2 * w'.c0 := by change 2 * w'.c0 + w'.c3 = 0 at hw'_tr; omega
  have hw'_norm_eq : w'.norm = (w'.c1 - w'.c0) ^ 2 + (w'.c2 - w'.c0) ^ 2 + w'.c0 ^ 2 := by
    have h4 := Hurwitz.four_mul_norm w'
    rw [hw'_c3] at h4; linarith
  have hw'_norm_rel : w'.norm = R₁.norm ^ 2 * w.norm := by
    dsimp only [w']
    rw [Hurwitz.norm_mul, Hurwitz.norm_mul, Hurwitz.norm_conj]; ring
  suffices hdvd' : (kScale k : ℤ) ∣ w'.norm by
    have hcop : IsCoprime (kScale k : ℤ) (R₁.norm ^ 2) := by
      have hk_pow : ∃ r : ℕ, (kScale k : ℤ) = 2 ^ r := by
        cases k
        · exact ⟨5, by norm_num [kScale]⟩
        · exact ⟨3, by norm_num [kScale]⟩
        · exact ⟨2, by norm_num [kScale]⟩
        · exact ⟨2, by norm_num [kScale]⟩
      obtain ⟨r, hr⟩ := hk_pow
      rw [hr]
      have h2R : IsCoprime (2 : ℤ) R₁.norm := by
        refine ⟨(1 - R₁.norm) / 2, 1, ?_⟩; omega
      exact (h2R.pow_left).pow_right
    rw [hw'_norm_rel] at hdvd'
    exact hcop.dvd_of_dvd_mul_left hdvd'
  -- Helper: extract ZMod 4 and ZMod 8 congruences
  have hz4 : ∀ a b : ℤ, (a : ZMod 4) = (b : ZMod 4) → 4 ∣ (a - b) := fun a b h =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 4).mp (by rw [Int.cast_sub, h, sub_self])
  have hz8 : ∀ a b : ℤ, (a : ZMod 8) = (b : ZMod 8) → 8 ∣ (a - b) := fun a b h =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 8).mp (by rw [Int.cast_sub, h, sub_self])
  cases k
  · -- Rw: kScale = 32
    rw [OrderKind.inR4, decide_eq_true_eq] at hw'_inR4
    simp only [ofHurwitz_c1, ofHurwitz_c2] at hw'_inR4
    have hc1 : 4 ∣ w'.c1 := by simpa using hz4 w'.c1 0 hw'_inR4.1
    have hc2 : 4 ∣ w'.c2 := by simpa using hz4 w'.c2 0 hw'_inR4.2
    have hα_c1 := congrArg HurwitzMod.c1 hα'_mod8
    have hα_c2 := congrArg HurwitzMod.c2 hα'_mod8
    have hα_c3 := congrArg HurwitzMod.c3 hα'_mod8
    rw [HurwitzMod.ofScalar_mul] at hα_c1 hα_c2 hα_c3
    simp only [ofHurwitz_c1, ofHurwitz_c2, ofHurwitz_c3, HurwitzMod.smulZ, OrderKind.targ8,
      mul_zero] at hα_c1 hα_c2 hα_c3
    have hb1 : 8 ∣ α'.c1 := by simpa using hz8 α'.c1 0 hα_c1
    have hb2 : 8 ∣ α'.c2 := by simpa using hz8 α'.c2 0 hα_c2
    have hs_odd : (OrderKind.localParam .Rw n).val % 2 = 1 := by
      simp only [OrderKind.localParam]; split_ifs <;> decide
    have hb3_odd : α'.c3 % 2 = 1 := by
      have h8 := hz8 α'.c3 (R₁.norm * (OrderKind.localParam .Rw n).val) (by
        rw [hα_c3]; push_cast; simp)
      obtain ⟨t, ht⟩ := h8
      have hmul_odd : (R₁.norm * ((OrderKind.localParam .Rw n).val : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, hR1_odd, show ((OrderKind.localParam .Rw n).val : ℤ) % 2 = 1 by omega]
        norm_num
      omega
    obtain ⟨x1, hx1⟩ := hc1
    obtain ⟨x2, hx2⟩ := hc2
    obtain ⟨y1, hy1⟩ := hb1
    obtain ⟨y2, hy2⟩ := hb2
    have horth2 : (16 * y1 + α'.c3) * (4 * x1 - w'.c0) + (16 * y2 + α'.c3) * (4 * x2 - w'.c0) -
        α'.c3 * w'.c0 = 0 := by
      have h1 : (2 * w'.c1 + w'.c3) * (2 * α'.c1 + α'.c3) +
          (2 * w'.c2 + w'.c3) * (2 * α'.c2 + α'.c3) + w'.c3 * α'.c3 =
          2 * ((16 * y1 + α'.c3) * (4 * x1 - w'.c0) + (16 * y2 + α'.c3) * (4 * x2 - w'.c0) -
            α'.c3 * w'.c0) := by
        rw [hw'_c3, hx1, hx2, hy1, hy2]; ring
      omega
    have hc0 : 4 ∣ w'.c0 := by
      have hmod4 : (3 * α'.c3 * w'.c0) % 4 = 0 := by
        have : 3 * α'.c3 * w'.c0 = 4 * (α'.c3 * (x1 + x2) + 4 * y1 * (4 * x1 - w'.c0) +
            4 * y2 * (4 * x2 - w'.c0)) := by linarith
        omega
      have h3a : (3 * α'.c3) % 2 = 1 := by omega
      have h4_eq : w'.c0 % 4 = 0 := by
        have h1 : (3 * α'.c3) % 4 = 1 ∨ (3 * α'.c3) % 4 = 3 := by omega
        have h2 : w'.c0 % 4 = 0 ∨ w'.c0 % 4 = 1 ∨ w'.c0 % 4 = 2 ∨ w'.c0 % 4 = 3 := by omega
        rw [Int.mul_emod] at hmod4
        rcases h1 with ha | ha <;> rcases h2 with hb | hb | hb | hb <;> rw [ha, hb] at hmod4 <;> omega
      exact Int.dvd_of_emod_eq_zero h4_eq
    obtain ⟨x0, hx0⟩ := hc0
    have hpar : (x1 + x2 - 3 * x0) % 2 = 0 := by
      have hdiv4 : (16 * y1 + α'.c3) * (x1 - x0) + (16 * y2 + α'.c3) * (x2 - x0) - α'.c3 * x0 = 0 := by
        rw [hx0] at horth2; linarith
      have h2 : (α'.c3 * (x1 + x2 - 3 * x0)) % 2 = 0 :=
        Int.emod_eq_zero_of_dvd ⟨-(8 * y1 * (x1 - x0) + 8 * y2 * (x2 - x0)), by linarith⟩
      rw [Int.mul_emod, hb3_odd, one_mul, Int.emod_emod] at h2
      exact h2
    have hsum_even : ((x1 - x0) ^ 2 + (x2 - x0) ^ 2 + x0 ^ 2) % 2 = 0 := by
      have hsq : ∀ u : ℤ, u ^ 2 % 2 = u % 2 := fun u => by
        rcases Int.emod_two_eq_zero_or_one u with h0 | h1
        · obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h0
          have : (2 * q) ^ 2 = 2 * (2 * q ^ 2) := by ring
          omega
        · have : u = 2 * (u / 2) + 1 := by omega
          conv_lhs => rw [this]
          have : (2 * (u / 2) + 1) ^ 2 = 2 * (2 * (u / 2) ^ 2 + 2 * (u / 2)) + 1 := by ring
          omega
      have h1 := hsq (x1 - x0)
      have h2 := hsq (x2 - x0)
      have h3 := hsq x0
      omega
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsum_even
    refine ⟨q, ?_⟩
    change w'.norm = 32 * q
    rw [hw'_norm_eq, hx1, hx2, hx0]
    have hcalc : (4 * x1 - 4 * x0) ^ 2 + (4 * x2 - 4 * x0) ^ 2 + (4 * x0) ^ 2 =
        16 * ((x1 - x0) ^ 2 + (x2 - x0) ^ 2 + x0 ^ 2) := by ring
    rw [hcalc, hq]; ring
  · -- Ri: kScale = 8
    rw [OrderKind.inR4, decide_eq_true_eq] at hw'_inR4
    simp only [ofHurwitz_c2, ofHurwitz_c3] at hw'_inR4
    have hc2 : 4 ∣ w'.c2 := by simpa using hz4 w'.c2 0 hw'_inR4.1
    have hc3 : 4 ∣ w'.c3 := by simpa using hz4 w'.c3 0 hw'_inR4.2
    have hα_c1 := congrArg HurwitzMod.c1 hα'_mod8
    have hα_c2 := congrArg HurwitzMod.c2 hα'_mod8
    have hα_c3 := congrArg HurwitzMod.c3 hα'_mod8
    rw [HurwitzMod.ofScalar_mul] at hα_c1 hα_c2 hα_c3
    simp only [ofHurwitz_c1, ofHurwitz_c2, ofHurwitz_c3, HurwitzMod.smulZ, OrderKind.targ8,
      mul_zero] at hα_c1 hα_c2 hα_c3
    have hb2 : 8 ∣ α'.c2 := by simpa using hz8 α'.c2 0 hα_c2
    have hb3 : 8 ∣ α'.c3 := by simpa using hz8 α'.c3 0 hα_c3
    have hs_odd : (OrderKind.localParam .Ri n).val % 2 = 1 := by
      simp only [OrderKind.localParam]; split_ifs <;> decide
    have hb1_odd : α'.c1 % 2 = 1 := by
      have h8 := hz8 α'.c1 (R₁.norm * (OrderKind.localParam .Ri n).val) (by
        rw [hα_c1]; push_cast; simp)
      obtain ⟨t, ht⟩ := h8
      have hmul_odd : (R₁.norm * ((OrderKind.localParam .Ri n).val : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, hR1_odd, show ((OrderKind.localParam .Ri n).val : ℤ) % 2 = 1 by omega]
        norm_num
      omega
    obtain ⟨x2, hx2⟩ := hc2
    obtain ⟨x0, hx0⟩ : 2 ∣ w'.c0 := by obtain ⟨t, ht⟩ := hc3; exact ⟨-t, by omega⟩
    obtain ⟨y2, hy2⟩ := hb2
    obtain ⟨y3, hy3⟩ := hb3
    have horth2 : (2 * α'.c1 + 8 * y3) * (w'.c1 - 2 * x0) +
        (16 * y2 + 8 * y3) * (4 * x2 - 2 * x0) - 8 * y3 * (2 * x0) = 0 := by
      have h1 : (2 * w'.c1 + w'.c3) * (2 * α'.c1 + α'.c3) +
          (2 * w'.c2 + w'.c3) * (2 * α'.c2 + α'.c3) + w'.c3 * α'.c3 =
          2 * ((2 * α'.c1 + 8 * y3) * (w'.c1 - 2 * x0) +
            (16 * y2 + 8 * y3) * (4 * x2 - 2 * x0) - 8 * y3 * (2 * x0)) := by
        rw [hw'_c3, hx0, hx2, hy2, hy3]; ring
      omega
    have hd4 : 4 ∣ (w'.c1 - 2 * x0) := by
      have h8 : 8 ∣ (2 * α'.c1 + 8 * y3) * (w'.c1 - 2 * x0) :=
        ⟨-((2 * y2 + y3) * (4 * x2 - 2 * x0) - 2 * y3 * x0), by linarith⟩
      obtain ⟨t, ht⟩ := h8
      have h4 : (α'.c1 * (w'.c1 - 2 * x0)) % 4 = 0 := by
        have : α'.c1 * (w'.c1 - 2 * x0) = 4 * (t - y3 * (w'.c1 - 2 * x0)) := by linarith
        omega
      have h1 : α'.c1 % 4 = 1 ∨ α'.c1 % 4 = 3 := by omega
      have h2 : (w'.c1 - 2 * x0) % 4 = 0 ∨ (w'.c1 - 2 * x0) % 4 = 1 ∨
          (w'.c1 - 2 * x0) % 4 = 2 ∨ (w'.c1 - 2 * x0) % 4 = 3 := by omega
      rw [Int.mul_emod] at h4
      rcases h1 with ha | ha <;> rcases h2 with hb | hb | hb | hb <;> rw [ha, hb] at h4 <;>
        exact Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨u1, hu1⟩ := hd4
    refine ⟨2 * u1 ^ 2 + 2 * x2 ^ 2 - 2 * x2 * x0 + x0 ^ 2, ?_⟩
    change w'.norm = 8 * _
    rw [hw'_norm_eq, hx0, hx2, hu1]; ring
  · -- Rs2: kScale = 4
    rw [OrderKind.inR4, decide_eq_true_eq] at hw'_inR4
    simp only [ofHurwitz_c1, ofHurwitz_c2, ofHurwitz_c3] at hw'_inR4
    have hc12 : 4 ∣ (w'.c1 - w'.c2) := hz4 w'.c1 w'.c2 hw'_inR4.1
    have hc3 : 4 ∣ w'.c3 := by simpa using hz4 w'.c3 0 hw'_inR4.2
    have hα_c1 := congrArg HurwitzMod.c1 hα'_mod8
    have hα_c2 := congrArg HurwitzMod.c2 hα'_mod8
    have hα_c3 := congrArg HurwitzMod.c3 hα'_mod8
    rw [HurwitzMod.ofScalar_mul] at hα_c1 hα_c2 hα_c3
    simp only [ofHurwitz_c1, ofHurwitz_c2, ofHurwitz_c3, HurwitzMod.smulZ, OrderKind.targ8,
      mul_zero] at hα_c1 hα_c2 hα_c3
    have hb3 : 8 ∣ α'.c3 := by simpa using hz8 α'.c3 0 hα_c3
    have hb12 : 8 ∣ (α'.c1 - α'.c2) := hz8 α'.c1 α'.c2 (hα_c1.trans hα_c2.symm)
    have hs_odd : (OrderKind.localParam .Rs2 n).val % 2 = 1 := by
      simp only [OrderKind.localParam]; split_ifs <;> decide
    have hb2_odd : α'.c2 % 2 = 1 := by
      have h8 := hz8 α'.c2 (R₁.norm * (OrderKind.localParam .Rs2 n).val) (by
        rw [hα_c2]; push_cast; simp)
      obtain ⟨t, ht⟩ := h8
      have hmul_odd : (R₁.norm * ((OrderKind.localParam .Rs2 n).val : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, hR1_odd, show ((OrderKind.localParam .Rs2 n).val : ℤ) % 2 = 1 by omega]
        norm_num
      omega
    obtain ⟨x0, hx0⟩ : 2 ∣ w'.c0 := by obtain ⟨t, ht⟩ := hc3; exact ⟨-t, by omega⟩
    obtain ⟨t12, ht12⟩ := hc12
    obtain ⟨y12, hy12⟩ := hb12
    obtain ⟨y3, hy3⟩ := hb3
    have hw_c1 : w'.c1 = w'.c2 + 4 * t12 := by omega
    have hα_c1' : α'.c1 = α'.c2 + 8 * y12 := by omega
    have hc2_even : 2 ∣ w'.c2 := by
      have h1 : (2 * w'.c1 + w'.c3) * (2 * α'.c1 + α'.c3) +
          (2 * w'.c2 + w'.c3) * (2 * α'.c2 + α'.c3) + w'.c3 * α'.c3 =
          8 * (α'.c2 * w'.c2) + 16 * (α'.c2 * t12 + 2 * y12 * (w'.c2 + 4 * t12 - 2 * x0) +
            2 * y3 * (w'.c2 + 2 * t12 - 3 * x0) - α'.c2 * x0) := by
        rw [hw'_c3, hx0, hw_c1, hα_c1', hy3]; ring
      have h2 : 2 ∣ α'.c2 * w'.c2 :=
        ⟨-(α'.c2 * t12 + 2 * y12 * (w'.c2 + 4 * t12 - 2 * x0) +
          2 * y3 * (w'.c2 + 2 * t12 - 3 * x0) - α'.c2 * x0), by linarith⟩
      have hmod : (α'.c2 * w'.c2) % 2 = 0 := Int.emod_eq_zero_of_dvd h2
      rw [Int.mul_emod, hb2_odd, one_mul, Int.emod_emod] at hmod
      exact Int.dvd_of_emod_eq_zero hmod
    obtain ⟨x2, hx2⟩ := hc2_even
    refine ⟨(x2 + 2 * t12 - x0) ^ 2 + (x2 - x0) ^ 2 + x0 ^ 2, ?_⟩
    change w'.norm = 4 * _
    rw [hw'_norm_eq, hx0, hw_c1, hx2]; ring
  · -- Rs10: kScale = 4
    rw [OrderKind.inR4, decide_eq_true_eq] at hw'_inR4
    simp only [ofHurwitz_c1, ofHurwitz_c2, ofHurwitz_c3] at hw'_inR4
    have hc12 : 4 ∣ (w'.c1 + w'.c2) := by
      have := hz4 (w'.c1 + w'.c2) 0 (by simpa using hw'_inR4.1)
      simpa using this
    have hc3 : 4 ∣ w'.c3 := by simpa using hz4 w'.c3 0 hw'_inR4.2
    have hα_c1 := congrArg HurwitzMod.c1 hα'_mod8
    have hα_c2 := congrArg HurwitzMod.c2 hα'_mod8
    have hα_c3 := congrArg HurwitzMod.c3 hα'_mod8
    rw [HurwitzMod.ofScalar_mul] at hα_c1 hα_c2 hα_c3
    simp only [ofHurwitz_c1, ofHurwitz_c2, ofHurwitz_c3, HurwitzMod.smulZ, OrderKind.targ8,
      mul_zero] at hα_c1 hα_c2 hα_c3
    have hb3 : 8 ∣ α'.c3 := by simpa using hz8 α'.c3 0 hα_c3
    have hb12 : 4 ∣ (α'.c1 + α'.c2) := by
      have h4sum : ((α'.c1 + α'.c2 : ℤ) : ZMod 4) = 0 := by
        have h8sum : ((α'.c1 + α'.c2 : ℤ) : ZMod 8) =
            (R₁.norm : ZMod 8) * (4 * OrderKind.localParam .Rs10 n) := by
          rw [Int.cast_add, hα_c1, hα_c2]; ring
        have hd8 : 8 ∣ (α'.c1 + α'.c2 - R₁.norm * (4 * ((OrderKind.localParam .Rs10 n).val : ℤ))) :=
          hz8 _ _ (by rw [h8sum]; push_cast; simp)
        obtain ⟨t, ht⟩ := hd8
        have hd4 : 4 ∣ (α'.c1 + α'.c2) := ⟨2 * t + R₁.norm * (OrderKind.localParam .Rs10 n).val, by linarith⟩
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd4
      simpa using hz4 (α'.c1 + α'.c2) 0 h4sum
    have hs_odd : (OrderKind.localParam .Rs10 n).val % 2 = 1 := by
      simp only [OrderKind.localParam]; split_ifs <;> decide
    have hb1_odd : α'.c1 % 2 = 1 := by
      have h8 := hz8 α'.c1 (R₁.norm * (OrderKind.localParam .Rs10 n).val) (by
        rw [hα_c1]; push_cast; simp)
      obtain ⟨t, ht⟩ := h8
      have hmul_odd : (R₁.norm * ((OrderKind.localParam .Rs10 n).val : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, hR1_odd, show ((OrderKind.localParam .Rs10 n).val : ℤ) % 2 = 1 by omega]
        norm_num
      omega
    obtain ⟨x0, hx0⟩ : 2 ∣ w'.c0 := by obtain ⟨t, ht⟩ := hc3; exact ⟨-t, by omega⟩
    obtain ⟨t12, ht12⟩ := hc12
    obtain ⟨y12, hy12⟩ := hb12
    obtain ⟨y3, hy3⟩ := hb3
    have hw_c2 : w'.c2 = -w'.c1 + 4 * t12 := by omega
    have hα_c2' : α'.c2 = -α'.c1 + 4 * y12 := by omega
    have hc1_even : 2 ∣ w'.c1 := by
      have h1 : (2 * w'.c1 + w'.c3) * (2 * α'.c1 + α'.c3) +
          (2 * w'.c2 + w'.c3) * (2 * α'.c2 + α'.c3) + w'.c3 * α'.c3 =
          8 * (α'.c1 * w'.c1) + 16 * (-α'.c1 * t12 + y12 * (-w'.c1 + 4 * t12 - 2 * x0) +
            2 * y3 * (2 * t12 - 3 * x0)) := by
        rw [hw'_c3, hx0, hw_c2, hα_c2', hy3]; ring
      have h2 : 2 ∣ α'.c1 * w'.c1 :=
        ⟨-(-α'.c1 * t12 + y12 * (-w'.c1 + 4 * t12 - 2 * x0) + 2 * y3 * (2 * t12 - 3 * x0)), by
          linarith⟩
      have hmod : (α'.c1 * w'.c1) % 2 = 0 := Int.emod_eq_zero_of_dvd h2
      rw [Int.mul_emod, hb1_odd, one_mul, Int.emod_emod] at hmod
      exact Int.dvd_of_emod_eq_zero hmod
    obtain ⟨x1, hx1⟩ := hc1_even
    refine ⟨(x1 - x0) ^ 2 + (-x1 + 2 * t12 - x0) ^ 2 + x0 ^ 2, ?_⟩
    change w'.norm = 4 * _
    rw [hw'_norm_eq, hx0, hw_c2, hx1]; ring

end NormDivisibility

section IntegralSplitting

private lemma inR4_Ri_anticomm_mod2 :
    ∀ x y : HurwitzMod 4, OrderKind.inR4 .Ri x = true → OrderKind.inR4 .Ri y = true →
      HurwitzMod.proj4to2 (x * y + y * x) = 0 := by
  rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ hx hy
  simp only [OrderKind.inR4, decide_eq_true_eq] at hx hy
  rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
  have hcomm : (⟨x0, x1, 0, 0⟩ : HurwitzMod 4) * ⟨y0, y1, 0, 0⟩ =
      ⟨y0, y1, 0, 0⟩ * ⟨x0, x1, 0, 0⟩ := by
    apply HurwitzMod.ext <;> simp <;> ring
  rw [hcomm, map_add]
  apply HurwitzMod.ext <;> simp [CharTwo.add_self_eq_zero]

private lemma inR4_Rs2_proj_mod4 :
    ∀ s ∈ ([1, 3] : List (ZMod 8)), ∀ x : HurwitzMod 4, OrderKind.inR4 .Rs2 x = true →
      HurwitzMod.ofScalar (2 : ZMod 4) * x -
        HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 s) * x *
          HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 s) = 0 := by
  intro s hs ⟨x0, x1, x2, x3⟩ hx
  simp only [OrderKind.inR4, decide_eq_true_eq] at hx
  rcases hx with ⟨rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> revert x0 x1 <;> decide

private lemma inR4_Rs10_proj_mod4 :
    ∀ s ∈ ([1, 3] : List (ZMod 8)), ∀ x : HurwitzMod 4, OrderKind.inR4 .Rs10 x = true →
      HurwitzMod.ofScalar (2 : ZMod 4) * x -
        HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 s) * x *
          HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 s) = 0 := by
  intro s hs ⟨x0, x1, x2, x3⟩ hx
  simp only [OrderKind.inR4, decide_eq_true_eq] at hx
  rcases hx with ⟨h12, rfl⟩
  have hx2 : x2 = -x1 := eq_neg_of_add_eq_zero_right h12
  subst hx2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> revert x0 x1 <;> decide

private lemma exists_div_two_of_proj4to2_eq_zero {z : Hurwitz}
    (h : HurwitzMod.proj4to2 (HurwitzMod.ofHurwitz 4 z) = 0) :
    ∃ y : Hurwitz, (2 : Hurwitz) * y = z := by
  have hd : ∀ a : ℤ, HurwitzMod.zmod4to2 (a : ZMod 4) = 0 → ∃ b : ℤ, 2 * b = a := fun a ha => by
    have h4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases h4 with h' | h' | h' | h'
    · exact ⟨a / 2, by omega⟩
    · exfalso; rw [zmod4_of_int_mod4 h'] at ha; exact absurd ha (by decide)
    · exact ⟨a / 2, by omega⟩
    · exfalso; rw [zmod4_of_int_mod4 h'] at ha; exact absurd ha (by decide)
  obtain ⟨b0, hb0⟩ := hd z.c0 (congrArg HurwitzMod.c0 h)
  obtain ⟨b1, hb1⟩ := hd z.c1 (congrArg HurwitzMod.c1 h)
  obtain ⟨b2, hb2⟩ := hd z.c2 (congrArg HurwitzMod.c2 h)
  obtain ⟨b3, hb3⟩ := hd z.c3 (congrArg HurwitzMod.c3 h)
  refine ⟨⟨b0, b1, b2, b3⟩, ?_⟩
  rw [show (2 : Hurwitz) = ((2 : ℤ) : Hurwitz) from rfl, Hurwitz.intCast_eq]
  apply Hurwitz.ext <;> simp [hb0, hb1, hb2, hb3]

private lemma exists_div_four_of_ofHurwitz4_eq_zero {z : Hurwitz}
    (h : HurwitzMod.ofHurwitz 4 z = 0) :
    ∃ y : Hurwitz, (4 : Hurwitz) * y = z := by
  have hd : ∀ a : ℤ, (a : ZMod 4) = 0 → ∃ b : ℤ, 4 * b = a := fun a ha => by
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp ha
    exact ⟨b, hb.symm⟩
  obtain ⟨b0, hb0⟩ := hd z.c0 (congrArg HurwitzMod.c0 h)
  obtain ⟨b1, hb1⟩ := hd z.c1 (congrArg HurwitzMod.c1 h)
  obtain ⟨b2, hb2⟩ := hd z.c2 (congrArg HurwitzMod.c2 h)
  obtain ⟨b3, hb3⟩ := hd z.c3 (congrArg HurwitzMod.c3 h)
  refine ⟨⟨b0, b1, b2, b3⟩, ?_⟩
  rw [show (4 : Hurwitz) = ((4 : ℤ) : Hurwitz) from rfl, Hurwitz.intCast_eq]
  apply Hurwitz.ext <;> simp [hb0, hb1, hb2, hb3]

private lemma exists_integral_splitting_Rw {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches .Rw n)
    {a₀ : Fin (OrderKind.classNum .Rw)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet .Rw n a₀)
    {u : Hurwitz} (hu : u ∈ baseOrder .Rw a₀) :
    ∃ x : QuadRing n, x ∈ ramOddIdeal (n := n) ∧
      ((oddPart n : Hurwitz) * u -
        embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x) ∈
      baseJSub .Rw a₀ α₀ := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have h3 : n % 8 = 3 := hm
  have hodd : oddPart n = n := by simp [oddPart]; omega
  let x₀H : Hurwitz := u - α₀ * u - u * α₀
  have hchar : α₀ * α₀ = α₀ - (α₀.norm : Hurwitz) := by
    have hc := Hurwitz.charpoly α₀
    rw [sq, hα₀.1, Int.cast_one, one_mul] at hc
    calc α₀ * α₀ = (α₀ * α₀ - α₀ + (α₀.norm : Hurwitz)) + (α₀ - (α₀.norm : Hurwitz)) := by abel
      _ = α₀ - (α₀.norm : Hurwitz) := by rw [hc, zero_add]
  have hx₀_comm : x₀H * α₀ = α₀ * x₀H := by
    have hnc := Hurwitz.intCast_mul_comm α₀.norm u
    calc x₀H * α₀ = u * α₀ - α₀ * u * α₀ - u * (α₀ * α₀) := by dsimp only [x₀H]; noncomm_ring
      _ = u * α₀ - α₀ * u * α₀ - u * (α₀ - (α₀.norm : Hurwitz)) := by rw [hchar]
      _ = u * (α₀.norm : Hurwitz) - α₀ * u * α₀ := by noncomm_ring
      _ = (α₀.norm : Hurwitz) * u - α₀ * u * α₀ := by rw [hnc]
      _ = α₀ * u - (α₀ - (α₀.norm : Hurwitz)) * u - α₀ * u * α₀ := by noncomm_ring
      _ = α₀ * u - (α₀ * α₀) * u - α₀ * u * α₀ := by rw [hchar]
      _ = α₀ * x₀H := by dsimp only [x₀H]; noncomm_ring
  obtain ⟨y₀, hy₀⟩ := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα₀ x₀H).mp hx₀_comm
  let x : QuadRing n := (2 * QuadraticAlgebra.omega - 1) * y₀
  have hx_mem : x ∈ ramOddIdeal (n := n) := by
    rw [ramOddIdeal_eq_explicit]; simp only [h3, ↓reduceIte]
    exact Ideal.mem_span_singleton.mpr ⟨y₀, rfl⟩
  have hφαx : φα x = (2 * α₀ - 1) * x₀H := by
    dsimp only [x, φα]
    rw [map_mul, map_sub, map_mul, map_ofNat, embedQuad_omega, map_one, hy₀]
  have hθ_sq : (2 * α₀ - 1) * (2 * α₀ - 1) = -(n : Hurwitz) := by
    have h4nm : (4 : Hurwitz) * (α₀.norm : Hurwitz) = (n : Hurwitz) + 1 := by
      rw [show (4 : Hurwitz) = ((4 : ℤ) : Hurwitz) from rfl, ← Int.cast_mul, hα₀.2.1,
        Int.cast_add, Int.cast_natCast, Int.cast_one]
    calc (2 * α₀ - 1) * (2 * α₀ - 1) = 4 * (α₀ * α₀) - 4 * α₀ + 1 := by noncomm_ring
      _ = 4 * (α₀ - (α₀.norm : Hurwitz)) - 4 * α₀ + 1 := by rw [hchar]
      _ = -(4 * (α₀.norm : Hurwitz)) + 1 := by noncomm_ring
      _ = -(n : Hurwitz) := by rw [h4nm]; abel
  have h2φαx : (2 : Hurwitz) * φα x = (n : Hurwitz) * u - (2 * α₀ - 1) * u * (2 * α₀ - 1) := by
    calc (2 : Hurwitz) * φα x = (2 * α₀ - 1) * (-(2 * α₀ - 1) * u - u * (2 * α₀ - 1)) := by
          rw [hφαx]; dsimp only [x₀H]; noncomm_ring
      _ = -((2 * α₀ - 1) * (2 * α₀ - 1)) * u - (2 * α₀ - 1) * u * (2 * α₀ - 1) := by noncomm_ring
      _ = (n : Hurwitz) * u - (2 * α₀ - 1) * u * (2 * α₀ - 1) := by rw [hθ_sq]; noncomm_ring
  let w : Hurwitz := (oddPart n : Hurwitz) * u - φα x
  have hw_ord : w ∈ baseOrder .Rw a₀ :=
    (baseOrder .Rw a₀).sub_mem
      (OrderKind.inHom_intCast_mul .Rw (oddPart n : ℤ) hu)
      (embedQuad_inHom hm hα₀ x)
  have h2w : (2 : Hurwitz) * w = (n : Hurwitz) * u + (2 * α₀ - 1) * u * (2 * α₀ - 1) := by
    dsimp only [w]; rw [hodd, mul_sub, h2φαx]; noncomm_ring
  have hw_anti : w * α₀ = α₀.conj * w := by
    have hαc : α₀.conj = 1 - α₀ := by
      have h := Hurwitz.add_conj α₀; rw [hα₀.1, Int.cast_one] at h
      calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
        _ = 1 - α₀ := by rw [h]
    rw [hαc]
    have h4eq : ((4 : ℤ) : Hurwitz) * (w * α₀) = ((4 : ℤ) : Hurwitz) * ((1 - α₀) * w) := by
      have h1 : ((2 : Hurwitz) * w) * (2 * α₀ - 1) = -(2 * α₀ - 1) * ((2 : Hurwitz) * w) := by
        have hnu := Hurwitz.natCast_mul_comm n (2 * α₀ - 1)
        have hsq1 : (2 * α₀ - 1) * u * ((2 * α₀ - 1) * (2 * α₀ - 1)) =
            -((n : Hurwitz) * ((2 * α₀ - 1) * u)) := by
          rw [hθ_sq, mul_neg, ← Hurwitz.natCast_mul_comm n ((2 * α₀ - 1) * u)]
        have hsq2 : ((2 * α₀ - 1) * (2 * α₀ - 1)) * (u * (2 * α₀ - 1)) =
            -((n : Hurwitz) * (u * (2 * α₀ - 1))) := by
          rw [hθ_sq, neg_mul]
        calc ((2 : Hurwitz) * w) * (2 * α₀ - 1)
            = (n : Hurwitz) * (u * (2 * α₀ - 1)) +
                (2 * α₀ - 1) * u * ((2 * α₀ - 1) * (2 * α₀ - 1)) := by rw [h2w]; noncomm_ring
          _ = (n : Hurwitz) * (u * (2 * α₀ - 1)) - (n : Hurwitz) * ((2 * α₀ - 1) * u) := by
              rw [hsq1]; abel
          _ = -((n : Hurwitz) * ((2 * α₀ - 1) * u)) - (-((n : Hurwitz) * (u * (2 * α₀ - 1)))) := by
              abel
          _ = -((2 * α₀ - 1) * ((n : Hurwitz) * u)) -
                ((2 * α₀ - 1) * (2 * α₀ - 1)) * (u * (2 * α₀ - 1)) := by
              rw [← mul_assoc (n : Hurwitz), hnu, mul_assoc (2 * α₀ - 1), hsq2]
          _ = -(2 * α₀ - 1) * ((2 : Hurwitz) * w) := by rw [h2w]; noncomm_ring
      calc ((4 : ℤ) : Hurwitz) * (w * α₀)
          = ((2 : Hurwitz) * w) * (2 * α₀ - 1) + (2 : Hurwitz) * w := by
            rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl]; noncomm_ring
        _ = -(2 * α₀ - 1) * ((2 : Hurwitz) * w) + (2 : Hurwitz) * w := by rw [h1]
        _ = ((4 : ℤ) : Hurwitz) * ((1 - α₀) * w) := by
            rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl]; noncomm_ring
    exact Hurwitz.intCast_mul_cancel (c := 4) (by norm_num) h4eq
  exact ⟨x, hx_mem, hw_ord, hw_anti⟩

private lemma conj_add_mul_mod4 (r ri a u : HurwitzMod 4) (hri : ri * r = 1) :
    r * (a * u + u * a) * ri = (r * a * ri) * (r * u * ri) + (r * u * ri) * (r * a * ri) := by
  rw [mul_add, add_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc r * (a * u) * ri = r * a * (1 * u) * ri := by rw [one_mul]; simp only [mul_assoc]
      _ = r * a * ((ri * r) * u) * ri := by rw [hri]
      _ = (r * a * ri) * (r * u * ri) := by simp only [mul_assoc]
  · calc r * (u * a) * ri = r * u * (1 * a) * ri := by rw [one_mul]; simp only [mul_assoc]
      _ = r * u * ((ri * r) * a) * ri := by rw [hri]
      _ = (r * u * ri) * (r * a * ri) := by simp only [mul_assoc]

private lemma conj_sub_mul_mod4 (r ri a u : HurwitzMod 4) (s : ZMod 4) (hri : ri * r = 1) :
    r * (HurwitzMod.ofScalar s * u - a * u * a) * ri =
      HurwitzMod.ofScalar s * (r * u * ri) - (r * a * ri) * (r * u * ri) * (r * a * ri) := by
  rw [mul_sub, sub_mul]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← mul_assoc r, ← HurwitzMod.ofScalar_mul_comm]; simp only [mul_assoc]
  · calc r * (a * u * a) * ri = r * a * (1 * u) * (1 * a) * ri := by
          rw [one_mul, one_mul]; simp only [mul_assoc]
      _ = r * a * ((ri * r) * u) * ((ri * r) * a) * ri := by rw [hri]
      _ = (r * a * ri) * (r * u * ri) * (r * a * ri) := by simp only [mul_assoc]

private lemma exists_integral_splitting_Ri {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches .Ri n)
    {a₀ : Fin (OrderKind.classNum .Ri)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet .Ri n a₀)
    {u : Hurwitz} (hu : u ∈ baseOrder .Ri a₀) :
    ∃ x : QuadRing n, x ∈ ramOddIdeal (n := n) ∧
      ((oddPart n : Hurwitz) * u -
        embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x) ∈
      baseJSub .Ri a₀ α₀ := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have h1 : n % 8 = 1 := hm
  have hodd : oddPart n = n := by simp [oddPart]; omega
  have hα2 : α₀ * α₀ = -(n : Hurwitz) := by
    have hc := Hurwitz.charpoly α₀
    rw [sq, hα₀.1, Int.cast_zero, zero_mul, sub_zero, hα₀.2.1, Int.cast_natCast] at hc
    calc α₀ * α₀ = (α₀ * α₀ + (n : Hurwitz)) - (n : Hurwitz) := by abel
      _ = -(n : Hurwitz) := by rw [hc, zero_sub]
  have hmod2 : HurwitzMod.proj4to2 (HurwitzMod.ofHurwitz 4 (-(α₀ * u + u * α₀))) = 0 := by
    have ha4 := OrderKind.rep4_isOddNorm .Ri a₀
    have hα_in : OrderKind.inR4 .Ri (OrderKind.rep4 .Ri a₀ * HurwitzMod.ofHurwitz 4 α₀ *
        HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)) = true := by
      have h := embedQuad_inHom hm hα₀ QuadraticAlgebra.omega
      rw [embedQuad_omega] at h
      exact h
    have hconj := inR4_Ri_anticomm_mod2 _ _ hα_in hu
    have hrew : OrderKind.rep4 .Ri a₀ * HurwitzMod.ofHurwitz 4 (α₀ * u + u * α₀) *
        HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀) =
        (OrderKind.rep4 .Ri a₀ * HurwitzMod.ofHurwitz 4 α₀ * HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)) *
          (OrderKind.rep4 .Ri a₀ * HurwitzMod.ofHurwitz 4 u * HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)) +
        (OrderKind.rep4 .Ri a₀ * HurwitzMod.ofHurwitz 4 u * HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)) *
          (OrderKind.rep4 .Ri a₀ * HurwitzMod.ofHurwitz 4 α₀ * HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)) := by
      rw [map_add, map_mul, map_mul]
      exact conj_add_mul_mod4 _ _ _ _ (HurwitzMod.invMod4_mul ha4)
    rw [← hrew] at hconj
    have h2 := congrArg (fun z => HurwitzMod.proj4to2 (HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)) * z *
      HurwitzMod.proj4to2 (OrderKind.rep4 .Ri a₀)) hconj
    rw [mul_zero, zero_mul, ← map_mul, ← map_mul] at h2
    have hcancel : HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀) *
        (OrderKind.rep4 .Ri a₀ * HurwitzMod.ofHurwitz 4 (α₀ * u + u * α₀) *
          HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)) *
        OrderKind.rep4 .Ri a₀ = HurwitzMod.ofHurwitz 4 (α₀ * u + u * α₀) := by
      simp only [mul_assoc]
      rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 .Ri a₀)), HurwitzMod.invMod4_mul ha4, one_mul,
        mul_one]
    rw [hcancel] at h2
    rw [map_neg, map_neg, h2, neg_zero]
  obtain ⟨y₁, hy₁⟩ := exists_div_two_of_proj4to2_eq_zero hmod2
  have h2α : (2 : Hurwitz) * α₀ = α₀ * (2 : Hurwitz) := by
    simpa using Hurwitz.natCast_mul_comm 2 α₀
  have hy₁_comm : y₁ * α₀ = α₀ * y₁ := by
    apply Hurwitz.intCast_mul_cancel (c := 2) (by norm_num)
    calc ((2 : ℤ) : Hurwitz) * (y₁ * α₀) = ((2 : Hurwitz) * y₁) * α₀ := by
          rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl, mul_assoc]
      _ = -(α₀ * u + u * α₀) * α₀ := by rw [hy₁]
      _ = -(α₀ * u * α₀) - u * (α₀ * α₀) := by noncomm_ring
      _ = -(α₀ * u * α₀) + (n : Hurwitz) * u := by
          rw [hα2, mul_neg, ← Hurwitz.natCast_mul_comm n u]; abel
      _ = -(α₀ * α₀) * u - α₀ * u * α₀ := by rw [hα2]; noncomm_ring
      _ = α₀ * (-(α₀ * u + u * α₀)) := by noncomm_ring
      _ = α₀ * ((2 : Hurwitz) * y₁) := by rw [hy₁]
      _ = ((2 : ℤ) : Hurwitz) * (α₀ * y₁) := by
          rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl, ← mul_assoc, ← h2α, mul_assoc]
  obtain ⟨y₀, hy₀⟩ := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα₀ y₁).mp hy₁_comm
  let x : QuadRing n := QuadraticAlgebra.omega * y₀
  have hx_mem : x ∈ ramOddIdeal (n := n) := by
    rw [ramOddIdeal_eq_explicit]; simp only [show ¬ n % 8 = 3 by omega, ↓reduceIte]
    exact Ideal.mul_mem_right y₀ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have h2φαx : (2 : Hurwitz) * φα x = (n : Hurwitz) * u - α₀ * u * α₀ := by
    have hφx : φα x = α₀ * y₁ := by dsimp only [x, φα]; rw [map_mul, embedQuad_omega, hy₀]
    calc (2 : Hurwitz) * φα x = α₀ * ((2 : Hurwitz) * y₁) := by
          rw [hφx, ← mul_assoc, h2α, mul_assoc]
      _ = α₀ * (-(α₀ * u + u * α₀)) := by rw [hy₁]
      _ = -(α₀ * α₀) * u - α₀ * u * α₀ := by noncomm_ring
      _ = (n : Hurwitz) * u - α₀ * u * α₀ := by rw [hα2]; noncomm_ring
  let w : Hurwitz := (oddPart n : Hurwitz) * u - φα x
  have hw_ord : w ∈ baseOrder .Ri a₀ :=
    (baseOrder .Ri a₀).sub_mem
      (OrderKind.inHom_intCast_mul .Ri (oddPart n : ℤ) hu)
      (embedQuad_inHom hm hα₀ x)
  have h2w : (2 : Hurwitz) * w = (n : Hurwitz) * u + α₀ * u * α₀ := by
    dsimp only [w]; rw [hodd, mul_sub, h2φαx]; noncomm_ring
  have hw_anti : w * α₀ = α₀.conj * w := by
    have hαc : α₀.conj = -α₀ := by
      have h := Hurwitz.add_conj α₀; rw [hα₀.1, Int.cast_zero] at h
      calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
        _ = -α₀ := by rw [h, zero_sub]
    rw [hαc]
    apply Hurwitz.intCast_mul_cancel (c := 2) (by norm_num)
    have hnu := Hurwitz.natCast_mul_comm n α₀
    have hsq1 : α₀ * u * (α₀ * α₀) = -((n : Hurwitz) * (α₀ * u)) := by
      rw [hα2, mul_neg, ← Hurwitz.natCast_mul_comm n (α₀ * u)]
    calc ((2 : ℤ) : Hurwitz) * (w * α₀) = ((2 : Hurwitz) * w) * α₀ := by
          rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl, mul_assoc]
      _ = (n : Hurwitz) * (u * α₀) + α₀ * u * (α₀ * α₀) := by rw [h2w]; noncomm_ring
      _ = (n : Hurwitz) * (u * α₀) - (n : Hurwitz) * (α₀ * u) := by rw [hsq1]; abel
      _ = -((α₀ * (n : Hurwitz)) * u) - (-(n : Hurwitz)) * (u * α₀) := by rw [← hnu]; noncomm_ring
      _ = -α₀ * ((n : Hurwitz) * u + α₀ * u * α₀) := by rw [← hα2]; noncomm_ring
      _ = -α₀ * ((2 : Hurwitz) * w) := by rw [h2w]
      _ = ((2 : ℤ) : Hurwitz) * (-α₀ * w) := by
          rw [show ((2 : ℤ) : Hurwitz) = (2 : Hurwitz) from rfl, neg_mul, ← mul_assoc, ← h2α]
          noncomm_ring
  exact ⟨x, hx_mem, hw_ord, hw_anti⟩

private lemma exists_integral_splitting_Rs2 {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches .Rs2 n)
    {a₀ : Fin (OrderKind.classNum .Rs2)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet .Rs2 n a₀)
    {u : Hurwitz} (hu : u ∈ baseOrder .Rs2 a₀) :
    ∃ x : QuadRing n, x ∈ ramOddIdeal (n := n) ∧
      ((oddPart n : Hurwitz) * u -
        embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x) ∈
      baseJSub .Rs2 a₀ α₀ := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have h2 : n % 16 = 2 := hm
  have hn_eq : n = 2 * oddPart n := by
    simp only [oddPart, show n % 2 = 0 by omega, ↓reduceIte]; omega
  have hα2 : α₀ * α₀ = -(n : Hurwitz) := by
    have hc := Hurwitz.charpoly α₀
    rw [sq, hα₀.1, Int.cast_zero, zero_mul, sub_zero, hα₀.2.1, Int.cast_natCast] at hc
    calc α₀ * α₀ = (α₀ * α₀ + (n : Hurwitz)) - (n : Hurwitz) := by abel
      _ = -(n : Hurwitz) := by rw [hc, zero_sub]
  have hmod4 : HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀) = 0 := by
    have ha4 := OrderKind.rep4_isOddNorm .Rs2 a₀
    have htα := embSet_proj4_eq_targ4 hα₀
    have hs : OrderKind.localParam .Rs2 n ∈ ([1, 3] : List (ZMod 8)) := by
      simp only [OrderKind.localParam, List.mem_cons, List.not_mem_nil, or_false]
      split_ifs <;> simp
    have hconj := inR4_Rs2_proj_mod4 _ hs _ hu
    have hn4 : (n : ZMod 4) = 2 := by rw [zmod4_of_nat_mod4 (show n % 4 = 2 by omega)]; rfl
    have hrew : OrderKind.rep4 .Rs2 a₀ * HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀) *
        HurwitzMod.invMod4 (OrderKind.rep4 .Rs2 a₀) =
        HurwitzMod.ofScalar (2 : ZMod 4) *
          (OrderKind.rep4 .Rs2 a₀ * HurwitzMod.ofHurwitz 4 u * HurwitzMod.invMod4 (OrderKind.rep4 .Rs2 a₀)) -
        HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 (OrderKind.localParam .Rs2 n)) *
          (OrderKind.rep4 .Rs2 a₀ * HurwitzMod.ofHurwitz 4 u * HurwitzMod.invMod4 (OrderKind.rep4 .Rs2 a₀)) *
          HurwitzMod.proj8to4 (OrderKind.targ8 .Rs2 (OrderKind.localParam .Rs2 n)) := by
      rw [← htα, map_sub, map_mul, map_mul, map_mul, Hurwitz.ofHurwitz_natCast 4 n, hn4]
      exact conj_sub_mul_mod4 _ _ _ _ 2 (HurwitzMod.invMod4_mul ha4)
    rw [← hrew] at hconj
    calc HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀)
        = HurwitzMod.invMod4 (OrderKind.rep4 .Rs2 a₀) *
            (OrderKind.rep4 .Rs2 a₀ * HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀) *
              HurwitzMod.invMod4 (OrderKind.rep4 .Rs2 a₀)) * OrderKind.rep4 .Rs2 a₀ := by
          simp only [mul_assoc]
          rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 .Rs2 a₀)), HurwitzMod.invMod4_mul ha4,
            one_mul, mul_one]
      _ = 0 := by rw [hconj, mul_zero, zero_mul]
  obtain ⟨z₁, hz₁⟩ := exists_div_four_of_ofHurwitz4_eq_zero hmod4
  have h4α : (4 : Hurwitz) * α₀ = α₀ * (4 : Hurwitz) := by
    simpa using Hurwitz.natCast_mul_comm 4 α₀
  have hz₁_comm : z₁ * α₀ = α₀ * z₁ := by
    apply Hurwitz.intCast_mul_cancel (c := 4) (by norm_num)
    have hnu := Hurwitz.natCast_mul_comm n α₀
    have hsq1 : α₀ * u * (α₀ * α₀) = -((n : Hurwitz) * (α₀ * u)) := by
      rw [hα2, mul_neg, ← Hurwitz.natCast_mul_comm n (α₀ * u)]
    calc ((4 : ℤ) : Hurwitz) * (z₁ * α₀) = ((4 : Hurwitz) * z₁) * α₀ := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, mul_assoc]
      _ = ((n : Hurwitz) * u - α₀ * u * α₀) * α₀ := by rw [hz₁]
      _ = (n : Hurwitz) * (u * α₀) + (n : Hurwitz) * (α₀ * u) := by
          rw [sub_mul, mul_assoc (n : Hurwitz), mul_assoc (α₀ * u), hsq1]; abel
      _ = α₀ * ((n : Hurwitz) * u) - (-(n : Hurwitz)) * (u * α₀) := by
          rw [← mul_assoc α₀, ← hnu]; noncomm_ring
      _ = α₀ * ((n : Hurwitz) * u - α₀ * u * α₀) := by rw [← hα2]; noncomm_ring
      _ = α₀ * ((4 : Hurwitz) * z₁) := by rw [hz₁]
      _ = ((4 : ℤ) : Hurwitz) * (α₀ * z₁) := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, ← mul_assoc, ← h4α, mul_assoc]
  obtain ⟨x, hx⟩ := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα₀ z₁).mp hz₁_comm
  have hx_mem : x ∈ ramOddIdeal (n := n) := by
    rw [ramOddIdeal_eq_explicit]; simp only [show ¬ n % 8 = 3 by omega, ↓reduceIte]
    have htr_eq : 8 * x.re = 4 * (oddPart n : ℤ) * u.trace := by
      have h1 := congrArg Hurwitz.trace hz₁
      have htr_4 : ((4 : Hurwitz) * z₁).trace = 4 * z₁.trace := by
        rw [show (4 : Hurwitz) = ((4 : ℤ) : Hurwitz) from rfl, Hurwitz.intCast_eq]
        simp [Hurwitz.trace]; ring
      have htr_z1 : z₁.trace = 2 * x.re := by
        rw [← hx]; change ((x.re : Hurwitz) + (x.im : Hurwitz) * α₀).trace = 2 * x.re
        have hα0 : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
        rw [Hurwitz.intCast_eq, Hurwitz.intCast_eq]
        simp only [Hurwitz.trace, Hurwitz.add_c0, Hurwitz.add_c3, Hurwitz.mul_c0, Hurwitz.mul_c3]
        linear_combination x.im * hα0
      have htr_rhs : ((n : Hurwitz) * u - α₀ * u * α₀).trace = 2 * (n : ℤ) * u.trace := by
        have htr_sub : ∀ a b : Hurwitz, (a - b).trace = a.trace - b.trace := fun a b => by
          simp only [Hurwitz.trace, Hurwitz.sub_c0, Hurwitz.sub_c3]; ring
        have htr_comm : ∀ a b : Hurwitz, (a * b).trace = (b * a).trace := fun a b => by
          simp only [Hurwitz.trace, Hurwitz.mul_c0, Hurwitz.mul_c3]; ring
        have htr_nu : ((n : Hurwitz) * u).trace = (n : ℤ) * u.trace := by
          rw [Hurwitz.natCast_eq]; simp [Hurwitz.trace]; ring
        have htr_αuα : (α₀ * u * α₀).trace = -(n : ℤ) * u.trace := by
          rw [htr_comm (α₀ * u) α₀, ← mul_assoc, hα2, neg_mul]
          have hneg_tr : ∀ a : Hurwitz, (-a).trace = -a.trace := fun a => by
            simp only [Hurwitz.trace, Hurwitz.neg_c0, Hurwitz.neg_c3]; ring
          rw [hneg_tr, htr_nu]; ring
        rw [htr_sub, htr_nu, htr_αuα]; ring
      rw [htr_4, htr_z1, htr_rhs] at h1
      have hnZ : (n : ℤ) = 2 * (oddPart n : ℤ) := by exact_mod_cast hn_eq
      rw [hnZ] at h1; linarith
    have hodd_d : Odd (oddPart n) := oddPart_odd hnFact.out
    have hdvd_re : (oddPart n : ℤ) ∣ x.re := by
      have h2 : (oddPart n : ℤ) ∣ 2 * x.re := ⟨u.trace, by linarith⟩
      have hcop : IsCoprime (oddPart n : ℤ) 2 := by
        rcases hodd_d with ⟨t, ht⟩
        refine ⟨1, -(t : ℤ), ?_⟩; omega
      exact hcop.dvd_of_dvd_mul_left (mul_comm 2 x.re ▸ h2)
    obtain ⟨q, hq⟩ := hdvd_re
    have hx_split : x = (q : QuadRing n) * (oddPart n : QuadRing n) +
        (x.im : QuadRing n) * QuadraticAlgebra.omega := by
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_natCast,
          QuadraticAlgebra.omega, Int.cast_id, mul_zero, add_zero]
        linarith
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.omega, Int.cast_id]
        ring
    rw [hx_split]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  let w : Hurwitz := (oddPart n : Hurwitz) * u - φα x
  have hw_ord : w ∈ baseOrder .Rs2 a₀ :=
    (baseOrder .Rs2 a₀).sub_mem
      (OrderKind.inHom_intCast_mul .Rs2 (oddPart n : ℤ) hu)
      (embedQuad_inHom hm hα₀ x)
  have h4w : (4 : Hurwitz) * w = (n : Hurwitz) * u + α₀ * u * α₀ := by
    have h2d : (2 : Hurwitz) * (oddPart n : Hurwitz) = (n : Hurwitz) := by
      rw [show (2 : Hurwitz) = ((2 : ℕ) : Hurwitz) from rfl, ← Nat.cast_mul, ← hn_eq]
    dsimp only [w]
    calc (4 : Hurwitz) * ((oddPart n : Hurwitz) * u - φα x)
        = 2 * ((2 : Hurwitz) * (oddPart n : Hurwitz) * u) - (4 : Hurwitz) * z₁ := by
          rw [← hx]; noncomm_ring
      _ = (n : Hurwitz) * u + α₀ * u * α₀ := by rw [h2d, hz₁]; noncomm_ring
  have hw_anti : w * α₀ = α₀.conj * w := by
    have hαc : α₀.conj = -α₀ := by
      have h := Hurwitz.add_conj α₀; rw [hα₀.1, Int.cast_zero] at h
      calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
        _ = -α₀ := by rw [h, zero_sub]
    rw [hαc]
    apply Hurwitz.intCast_mul_cancel (c := 4) (by norm_num)
    have hnu := Hurwitz.natCast_mul_comm n α₀
    have hsq1 : α₀ * u * (α₀ * α₀) = -((n : Hurwitz) * (α₀ * u)) := by
      rw [hα2, mul_neg, ← Hurwitz.natCast_mul_comm n (α₀ * u)]
    calc ((4 : ℤ) : Hurwitz) * (w * α₀) = ((4 : Hurwitz) * w) * α₀ := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, mul_assoc]
      _ = (n : Hurwitz) * (u * α₀) + α₀ * u * (α₀ * α₀) := by rw [h4w]; noncomm_ring
      _ = (n : Hurwitz) * (u * α₀) - (n : Hurwitz) * (α₀ * u) := by rw [hsq1]; abel
      _ = -((α₀ * (n : Hurwitz)) * u) - (-(n : Hurwitz)) * (u * α₀) := by rw [← hnu]; noncomm_ring
      _ = -α₀ * ((n : Hurwitz) * u + α₀ * u * α₀) := by rw [← hα2]; noncomm_ring
      _ = -α₀ * ((4 : Hurwitz) * w) := by rw [h4w]
      _ = ((4 : ℤ) : Hurwitz) * (-α₀ * w) := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, neg_mul, ← mul_assoc, ← h4α]
          noncomm_ring
  exact ⟨x, hx_mem, hw_ord, hw_anti⟩

private lemma exists_integral_splitting_Rs10 {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches .Rs10 n)
    {a₀ : Fin (OrderKind.classNum .Rs10)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet .Rs10 n a₀)
    {u : Hurwitz} (hu : u ∈ baseOrder .Rs10 a₀) :
    ∃ x : QuadRing n, x ∈ ramOddIdeal (n := n) ∧
      ((oddPart n : Hurwitz) * u -
        embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x) ∈
      baseJSub .Rs10 a₀ α₀ := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have h10 : n % 16 = 10 := hm
  have hn_eq : n = 2 * oddPart n := by
    simp only [oddPart, show n % 2 = 0 by omega, ↓reduceIte]; omega
  have hα2 : α₀ * α₀ = -(n : Hurwitz) := by
    have hc := Hurwitz.charpoly α₀
    rw [sq, hα₀.1, Int.cast_zero, zero_mul, sub_zero, hα₀.2.1, Int.cast_natCast] at hc
    calc α₀ * α₀ = (α₀ * α₀ + (n : Hurwitz)) - (n : Hurwitz) := by abel
      _ = -(n : Hurwitz) := by rw [hc, zero_sub]
  have hmod4 : HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀) = 0 := by
    have ha4 := OrderKind.rep4_isOddNorm .Rs10 a₀
    have htα := embSet_proj4_eq_targ4 hα₀
    have hs : OrderKind.localParam .Rs10 n ∈ ([1, 3] : List (ZMod 8)) := by
      simp only [OrderKind.localParam, List.mem_cons, List.not_mem_nil, or_false]
      split_ifs <;> simp
    have hconj := inR4_Rs10_proj_mod4 _ hs _ hu
    have hn4 : (n : ZMod 4) = 2 := by rw [zmod4_of_nat_mod4 (show n % 4 = 2 by omega)]; rfl
    have hrew : OrderKind.rep4 .Rs10 a₀ * HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀) *
        HurwitzMod.invMod4 (OrderKind.rep4 .Rs10 a₀) =
        HurwitzMod.ofScalar (2 : ZMod 4) *
          (OrderKind.rep4 .Rs10 a₀ * HurwitzMod.ofHurwitz 4 u * HurwitzMod.invMod4 (OrderKind.rep4 .Rs10 a₀)) -
        HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 (OrderKind.localParam .Rs10 n)) *
          (OrderKind.rep4 .Rs10 a₀ * HurwitzMod.ofHurwitz 4 u * HurwitzMod.invMod4 (OrderKind.rep4 .Rs10 a₀)) *
          HurwitzMod.proj8to4 (OrderKind.targ8 .Rs10 (OrderKind.localParam .Rs10 n)) := by
      rw [← htα, map_sub, map_mul, map_mul, map_mul, Hurwitz.ofHurwitz_natCast 4 n, hn4]
      exact conj_sub_mul_mod4 _ _ _ _ 2 (HurwitzMod.invMod4_mul ha4)
    rw [← hrew] at hconj
    calc HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀)
        = HurwitzMod.invMod4 (OrderKind.rep4 .Rs10 a₀) *
            (OrderKind.rep4 .Rs10 a₀ * HurwitzMod.ofHurwitz 4 ((n : Hurwitz) * u - α₀ * u * α₀) *
              HurwitzMod.invMod4 (OrderKind.rep4 .Rs10 a₀)) * OrderKind.rep4 .Rs10 a₀ := by
          simp only [mul_assoc]
          rw [← mul_assoc (HurwitzMod.invMod4 (OrderKind.rep4 .Rs10 a₀)), HurwitzMod.invMod4_mul ha4,
            one_mul, mul_one]
      _ = 0 := by rw [hconj, mul_zero, zero_mul]
  obtain ⟨z₁, hz₁⟩ := exists_div_four_of_ofHurwitz4_eq_zero hmod4
  have h4α : (4 : Hurwitz) * α₀ = α₀ * (4 : Hurwitz) := by
    simpa using Hurwitz.natCast_mul_comm 4 α₀
  have hz₁_comm : z₁ * α₀ = α₀ * z₁ := by
    apply Hurwitz.intCast_mul_cancel (c := 4) (by norm_num)
    have hnu := Hurwitz.natCast_mul_comm n α₀
    have hsq1 : α₀ * u * (α₀ * α₀) = -((n : Hurwitz) * (α₀ * u)) := by
      rw [hα2, mul_neg, ← Hurwitz.natCast_mul_comm n (α₀ * u)]
    calc ((4 : ℤ) : Hurwitz) * (z₁ * α₀) = ((4 : Hurwitz) * z₁) * α₀ := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, mul_assoc]
      _ = ((n : Hurwitz) * u - α₀ * u * α₀) * α₀ := by rw [hz₁]
      _ = (n : Hurwitz) * (u * α₀) + (n : Hurwitz) * (α₀ * u) := by
          rw [sub_mul, mul_assoc (n : Hurwitz), mul_assoc (α₀ * u), hsq1]; abel
      _ = α₀ * ((n : Hurwitz) * u) - (-(n : Hurwitz)) * (u * α₀) := by
          rw [← mul_assoc α₀, ← hnu]; noncomm_ring
      _ = α₀ * ((n : Hurwitz) * u - α₀ * u * α₀) := by rw [← hα2]; noncomm_ring
      _ = α₀ * ((4 : Hurwitz) * z₁) := by rw [hz₁]
      _ = ((4 : ℤ) : Hurwitz) * (α₀ * z₁) := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, ← mul_assoc, ← h4α, mul_assoc]
  obtain ⟨x, hx⟩ := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα₀ z₁).mp hz₁_comm
  have hx_mem : x ∈ ramOddIdeal (n := n) := by
    rw [ramOddIdeal_eq_explicit]; simp only [show ¬ n % 8 = 3 by omega, ↓reduceIte]
    have htr_eq : 8 * x.re = 4 * (oddPart n : ℤ) * u.trace := by
      have h1 := congrArg Hurwitz.trace hz₁
      have htr_4 : ((4 : Hurwitz) * z₁).trace = 4 * z₁.trace := by
        rw [show (4 : Hurwitz) = ((4 : ℤ) : Hurwitz) from rfl, Hurwitz.intCast_eq]
        simp [Hurwitz.trace]; ring
      have htr_z1 : z₁.trace = 2 * x.re := by
        rw [← hx]; change ((x.re : Hurwitz) + (x.im : Hurwitz) * α₀).trace = 2 * x.re
        have hα0 : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
        rw [Hurwitz.intCast_eq, Hurwitz.intCast_eq]
        simp only [Hurwitz.trace, Hurwitz.add_c0, Hurwitz.add_c3, Hurwitz.mul_c0, Hurwitz.mul_c3]
        linear_combination x.im * hα0
      have htr_rhs : ((n : Hurwitz) * u - α₀ * u * α₀).trace = 2 * (n : ℤ) * u.trace := by
        have htr_sub : ∀ a b : Hurwitz, (a - b).trace = a.trace - b.trace := fun a b => by
          simp only [Hurwitz.trace, Hurwitz.sub_c0, Hurwitz.sub_c3]; ring
        have htr_comm : ∀ a b : Hurwitz, (a * b).trace = (b * a).trace := fun a b => by
          simp only [Hurwitz.trace, Hurwitz.mul_c0, Hurwitz.mul_c3]; ring
        have htr_nu : ((n : Hurwitz) * u).trace = (n : ℤ) * u.trace := by
          rw [Hurwitz.natCast_eq]; simp [Hurwitz.trace]; ring
        have htr_αuα : (α₀ * u * α₀).trace = -(n : ℤ) * u.trace := by
          rw [htr_comm (α₀ * u) α₀, ← mul_assoc, hα2, neg_mul]
          have hneg_tr : ∀ a : Hurwitz, (-a).trace = -a.trace := fun a => by
            simp only [Hurwitz.trace, Hurwitz.neg_c0, Hurwitz.neg_c3]; ring
          rw [hneg_tr, htr_nu]; ring
        rw [htr_sub, htr_nu, htr_αuα]; ring
      rw [htr_4, htr_z1, htr_rhs] at h1
      have hnZ : (n : ℤ) = 2 * (oddPart n : ℤ) := by exact_mod_cast hn_eq
      rw [hnZ] at h1; linarith
    have hodd_d : Odd (oddPart n) := oddPart_odd hnFact.out
    have hdvd_re : (oddPart n : ℤ) ∣ x.re := by
      have h2 : (oddPart n : ℤ) ∣ 2 * x.re := ⟨u.trace, by linarith⟩
      have hcop : IsCoprime (oddPart n : ℤ) 2 := by
        rcases hodd_d with ⟨t, ht⟩
        refine ⟨1, -(t : ℤ), ?_⟩; omega
      exact hcop.dvd_of_dvd_mul_left (mul_comm 2 x.re ▸ h2)
    obtain ⟨q, hq⟩ := hdvd_re
    have hx_split : x = (q : QuadRing n) * (oddPart n : QuadRing n) +
        (x.im : QuadRing n) * QuadraticAlgebra.omega := by
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_natCast,
          QuadraticAlgebra.omega, Int.cast_id, mul_zero, add_zero]
        linarith
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.omega, Int.cast_id]
        ring
    rw [hx_split]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  let w : Hurwitz := (oddPart n : Hurwitz) * u - φα x
  have hw_ord : w ∈ baseOrder .Rs10 a₀ :=
    (baseOrder .Rs10 a₀).sub_mem
      (OrderKind.inHom_intCast_mul .Rs10 (oddPart n : ℤ) hu)
      (embedQuad_inHom hm hα₀ x)
  have h4w : (4 : Hurwitz) * w = (n : Hurwitz) * u + α₀ * u * α₀ := by
    have h2d : (2 : Hurwitz) * (oddPart n : Hurwitz) = (n : Hurwitz) := by
      rw [show (2 : Hurwitz) = ((2 : ℕ) : Hurwitz) from rfl, ← Nat.cast_mul, ← hn_eq]
    dsimp only [w]
    calc (4 : Hurwitz) * ((oddPart n : Hurwitz) * u - φα x)
        = 2 * ((2 : Hurwitz) * (oddPart n : Hurwitz) * u) - (4 : Hurwitz) * z₁ := by
          rw [← hx]; noncomm_ring
      _ = (n : Hurwitz) * u + α₀ * u * α₀ := by rw [h2d, hz₁]; noncomm_ring
  have hw_anti : w * α₀ = α₀.conj * w := by
    have hαc : α₀.conj = -α₀ := by
      have h := Hurwitz.add_conj α₀; rw [hα₀.1, Int.cast_zero] at h
      calc α₀.conj = (α₀ + α₀.conj) - α₀ := by abel
        _ = -α₀ := by rw [h, zero_sub]
    rw [hαc]
    apply Hurwitz.intCast_mul_cancel (c := 4) (by norm_num)
    have hnu := Hurwitz.natCast_mul_comm n α₀
    have hsq1 : α₀ * u * (α₀ * α₀) = -((n : Hurwitz) * (α₀ * u)) := by
      rw [hα2, mul_neg, ← Hurwitz.natCast_mul_comm n (α₀ * u)]
    calc ((4 : ℤ) : Hurwitz) * (w * α₀) = ((4 : Hurwitz) * w) * α₀ := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, mul_assoc]
      _ = (n : Hurwitz) * (u * α₀) + α₀ * u * (α₀ * α₀) := by rw [h4w]; noncomm_ring
      _ = (n : Hurwitz) * (u * α₀) - (n : Hurwitz) * (α₀ * u) := by rw [hsq1]; abel
      _ = -((α₀ * (n : Hurwitz)) * u) - (-(n : Hurwitz)) * (u * α₀) := by rw [← hnu]; noncomm_ring
      _ = -α₀ * ((n : Hurwitz) * u + α₀ * u * α₀) := by rw [← hα2]; noncomm_ring
      _ = -α₀ * ((4 : Hurwitz) * w) := by rw [h4w]
      _ = ((4 : ℤ) : Hurwitz) * (-α₀ * w) := by
          rw [show ((4 : ℤ) : Hurwitz) = (4 : Hurwitz) from rfl, neg_mul, ← mul_assoc, ← h4α]
          noncomm_ring
  exact ⟨x, hx_mem, hw_ord, hw_anti⟩

/-- Existence and uniqueness of the integral splitting `d_odd * u = φα₀(x) + w`
with `x ∈ ramOddIdeal` and `w ∈ J₀`. -/
theorem exists_integral_splitting {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {u : Hurwitz} (hu : u ∈ baseOrder k a₀) :
    ∃ x : QuadRing n, x ∈ ramOddIdeal (n := n) ∧
      ((oddPart n : Hurwitz) * u -
        embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x) ∈
      baseJSub k a₀ α₀ := by
  cases k
  · exact exists_integral_splitting_Rw hm hα₀ hu
  · exact exists_integral_splitting_Ri hm hα₀ hu
  · exact exists_integral_splitting_Rs2 hm hα₀ hu
  · exact exists_integral_splitting_Rs10 hm hα₀ hu

lemma baseKSub_orth_baseJSub {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (x : QuadRing n) {w : Hurwitz} (hw : w ∈ baseJSub k a₀ α₀) :
    (embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x * w.conj).trace = 0 := by
  have h1 := baseJSub_left_mul_quad hm hα₀ x hw
  have h2 := baseJSub_trace_zero hm hα₀ h1
  rw [baseJSub_conj hm hα₀ hw, mul_neg]
  have hneg : ∀ z : Hurwitz, (-z).trace = -z.trace := fun z => by
    simp only [Hurwitz.trace, Hurwitz.neg_c0, Hurwitz.neg_c3]; ring
  rw [hneg, h2, neg_zero]

lemma norm_add_of_orth {x w : Hurwitz} (horth : (x * w.conj).trace = 0) :
    (x + w).norm = x.norm + w.norm := by
  have h1 : (x + w) * (x + w).conj = x * x.conj + w * w.conj + (x * w.conj + (x * w.conj).conj) := by
    rw [Hurwitz.conj_add, Hurwitz.conj_mul, Hurwitz.conj_conj]; noncomm_ring
  rw [Hurwitz.mul_conj, Hurwitz.mul_conj, Hurwitz.mul_conj, Hurwitz.add_conj, horth,
    Int.cast_zero, add_zero] at h1
  have h2 : ((x + w).norm : Hurwitz) = ((x.norm + w.norm : ℤ) : Hurwitz) := by
    rw [Int.cast_add]; exact h1
  have h3 := congrArg Hurwitz.c0 h2
  rw [Hurwitz.intCast_eq, Hurwitz.intCast_eq] at h3
  exact h3

lemma baseKSub_disjoint_baseJSub {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀) :
    Disjoint (baseKSub hm hα₀) (baseJSub k a₀ α₀) := by
  rw [AddSubgroup.disjoint_def]
  rintro z ⟨x, rfl⟩ hzJ
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have h0 : (φα x * (φα x).conj).trace = 0 := baseKSub_orth_baseJSub hm hα₀ x hzJ
  have htr : (φα x * (φα x).conj).trace = 2 * (φα x).norm := by
    rw [Hurwitz.mul_conj, Hurwitz.intCast_eq]; simp [Hurwitz.trace]
  rw [htr] at h0
  exact (Hurwitz.norm_eq_zero_iff (φα x)).mp (by omega)

/-- The integral `+`-projection `splitPos u ∈ ramOddIdeal` for `u ∈ baseOrder k a₀`. -/
noncomputable def splitPos {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (u : baseOrder k a₀) : QuadRing n :=
  (exists_integral_splitting hm hα₀ u.2).choose

/-- The integral `-`-projection `splitNeg u ∈ J₀` for `u ∈ baseOrder k a₀`. -/
noncomputable def splitNeg {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (u : baseOrder k a₀) : Hurwitz :=
  (oddPart n : Hurwitz) * u.1 -
    embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 (splitPos hm hα₀ u)

lemma splitPos_mem_ramOddIdeal {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (u : baseOrder k a₀) : splitPos hm hα₀ u ∈ ramOddIdeal (n := n) :=
  (exists_integral_splitting hm hα₀ u.2).choose_spec.1

lemma splitNeg_mem_baseJSub {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (u : baseOrder k a₀) : splitNeg hm hα₀ u ∈ baseJSub k a₀ α₀ :=
  (exists_integral_splitting hm hα₀ u.2).choose_spec.2

lemma split_add_eq {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (u : baseOrder k a₀) :
    embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 (splitPos hm hα₀ u) +
      splitNeg hm hα₀ u = (oddPart n : Hurwitz) * u.1 := by
  dsimp only [splitNeg]; abel

lemma split_unique {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {u : baseOrder k a₀} {x : QuadRing n} {w : Hurwitz}
    (hw : w ∈ baseJSub k a₀ α₀)
    (heq : embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x + w =
      (oddPart n : Hurwitz) * u.1) :
    x = splitPos hm hα₀ u ∧ w = splitNeg hm hα₀ u := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have hdiff : φα (x - splitPos hm hα₀ u) = splitNeg hm hα₀ u - w := by
    rw [map_sub]
    have h0 := split_add_eq hm hα₀ u
    calc φα x - φα (splitPos hm hα₀ u)
        = (φα x + w) - (φα (splitPos hm hα₀ u) + w) := by abel
      _ = (φα (splitPos hm hα₀ u) + splitNeg hm hα₀ u) - (φα (splitPos hm hα₀ u) + w) := by
          rw [heq, h0]
      _ = splitNeg hm hα₀ u - w := by abel
  have hmemK : φα (x - splitPos hm hα₀ u) ∈ baseKSub hm hα₀ := ⟨x - splitPos hm hα₀ u, rfl⟩
  have hmemJ : φα (x - splitPos hm hα₀ u) ∈ baseJSub k a₀ α₀ :=
    hdiff ▸ (baseJSub k a₀ α₀).sub_mem (splitNeg_mem_baseJSub hm hα₀ u) hw
  have h0 : φα (x - splitPos hm hα₀ u) = 0 :=
    AddSubgroup.disjoint_def.mp (baseKSub_disjoint_baseJSub hm hα₀) hmemK hmemJ
  have hx : x = splitPos hm hα₀ u :=
    sub_eq_zero.mp (embedQuad_injective _ _ (h0.trans (map_zero _).symm))
  refine ⟨hx, ?_⟩
  rw [h0] at hdiff
  exact (sub_eq_zero.mp hdiff.symm).symm

lemma splitPos_add {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (u v : baseOrder k a₀) :
    splitPos hm hα₀ (u + v) = splitPos hm hα₀ u + splitPos hm hα₀ v := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  refine (split_unique hm hα₀
    ((baseJSub k a₀ α₀).add_mem (splitNeg_mem_baseJSub hm hα₀ u) (splitNeg_mem_baseJSub hm hα₀ v))
    ?_).1.symm
  change φα (splitPos hm hα₀ u + splitPos hm hα₀ v) + _ = _
  rw [map_add]
  calc φα (splitPos hm hα₀ u) + φα (splitPos hm hα₀ v) +
        (splitNeg hm hα₀ u + splitNeg hm hα₀ v)
      = (φα (splitPos hm hα₀ u) + splitNeg hm hα₀ u) +
        (φα (splitPos hm hα₀ v) + splitNeg hm hα₀ v) := by abel
    _ = (oddPart n : Hurwitz) * u.1 + (oddPart n : Hurwitz) * v.1 := by
        rw [split_add_eq, split_add_eq]
    _ = (oddPart n : Hurwitz) * (u + v).1 := (mul_add _ _ _).symm

lemma split_norm_eq {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (u : baseOrder k a₀) :
    (splitPos hm hα₀ u).norm + (splitNeg hm hα₀ u).norm = (oddPart n : ℤ) ^ 2 * u.1.norm := by
  have h1 := norm_add_of_orth (baseKSub_orth_baseJSub hm hα₀ (splitPos hm hα₀ u)
    (splitNeg_mem_baseJSub hm hα₀ u))
  rw [split_add_eq, Hurwitz.norm_mul, embedQuad_norm] at h1
  have hd : (oddPart n : Hurwitz).norm = (oddPart n : ℤ) ^ 2 := by
    rw [Hurwitz.natCast_eq]; simp [Hurwitz.norm]
  rw [hd] at h1
  exact h1.symm

end IntegralSplitting

end Conjectures.MathEncyclopedia.TunnellConverseOdd
