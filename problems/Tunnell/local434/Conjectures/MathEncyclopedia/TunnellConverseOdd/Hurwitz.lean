import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
# Hurwitz Quaternions and Modular Quotients

We represent the Hurwitz maximal order `ℋ` over `ℤ` in the `ℤ`-basis `(1, i, j, ω)` where
`ω = (1 + i + j + k) / 2`, prove left/right Euclidean division and principality of left/right
ideals, enumerate the 24 units and 144 norm-5 elements, and establish the modular rings
`HurwitzMod m` together with explicit inverses and projections mod 8, 4, and 2.
-/

/-- Hurwitz quaternion `c0 + c1 * i + c2 * j + c3 * ω` with `ω = (1 + i + j + k) / 2`. -/
structure Hurwitz where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

namespace Hurwitz

lemma ext {x y : Hurwitz} (h₀ : x.c0 = y.c0) (h₁ : x.c1 = y.c1)
    (h₂ : x.c2 = y.c2) (h₃ : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

instance : Zero Hurwitz := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Hurwitz := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Hurwitz := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg Hurwitz := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Sub Hurwitz := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩

/-- Multiplication in the `(1, i, j, ω)` basis of Hurwitz integers. -/
def mul (x y : Hurwitz) : Hurwitz where
  c0 := x.c0 * y.c0 - x.c1 * y.c1 - x.c1 * y.c2 - x.c1 * y.c3 +
    x.c2 * y.c1 - x.c2 * y.c2 - x.c3 * y.c2 - x.c3 * y.c3
  c1 := x.c0 * y.c1 + x.c1 * y.c0 - x.c1 * y.c2 + x.c2 * y.c1 +
    x.c2 * y.c3 + x.c3 * y.c1 - x.c3 * y.c2
  c2 := x.c0 * y.c2 - x.c1 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 +
    x.c2 * y.c1 + x.c2 * y.c3 + x.c3 * y.c1
  c3 := x.c0 * y.c3 + 2 * x.c1 * y.c2 + x.c1 * y.c3 - 2 * x.c2 * y.c1 -
    x.c2 * y.c3 + x.c3 * y.c0 - x.c3 * y.c1 + x.c3 * y.c2 + x.c3 * y.c3

instance : Mul Hurwitz := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : Hurwitz).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Hurwitz).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Hurwitz).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Hurwitz).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : Hurwitz).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Hurwitz).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Hurwitz).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Hurwitz).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : Hurwitz) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Hurwitz) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Hurwitz) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Hurwitz) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : Hurwitz) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Hurwitz) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Hurwitz) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Hurwitz) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : Hurwitz) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Hurwitz) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Hurwitz) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Hurwitz) : (x - y).c3 = x.c3 - y.c3 := rfl

@[simp] lemma mul_c0 (x y : Hurwitz) : (x * y).c0 =
    x.c0 * y.c0 - x.c1 * y.c1 - x.c1 * y.c2 - x.c1 * y.c3 +
    x.c2 * y.c1 - x.c2 * y.c2 - x.c3 * y.c2 - x.c3 * y.c3 := rfl
@[simp] lemma mul_c1 (x y : Hurwitz) : (x * y).c1 =
    x.c0 * y.c1 + x.c1 * y.c0 - x.c1 * y.c2 + x.c2 * y.c1 +
    x.c2 * y.c3 + x.c3 * y.c1 - x.c3 * y.c2 := rfl
@[simp] lemma mul_c2 (x y : Hurwitz) : (x * y).c2 =
    x.c0 * y.c2 - x.c1 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 +
    x.c2 * y.c1 + x.c2 * y.c3 + x.c3 * y.c1 := rfl
@[simp] lemma mul_c3 (x y : Hurwitz) : (x * y).c3 =
    x.c0 * y.c3 + 2 * x.c1 * y.c2 + x.c1 * y.c3 - 2 * x.c2 * y.c1 -
    x.c2 * y.c3 + x.c3 * y.c0 - x.c3 * y.c1 + x.c3 * y.c2 + x.c3 * y.c3 := rfl

instance : Ring Hurwitz :=
  { Ring.ofMinimalAxioms
      (fun _ _ _ => by apply ext <;> simp <;> ring)
      (fun _ => by apply ext <;> simp)
      (fun _ => by apply ext <;> simp)
      (fun _ _ _ => by apply ext <;> simp <;> ring)
      (fun _ => by apply ext <;> simp)
      (fun _ => by apply ext <;> simp)
      (fun _ _ _ => by apply ext <;> simp <;> ring)
      (fun _ _ _ => by apply ext <;> simp <;> ring) with
    sub := (· - ·)
    sub_eq_add_neg := fun _ _ => by apply ext <;> simp [sub_eq_add_neg] }

/-- Quaternion conjugation on Hurwitz integers. -/
def conj (x : Hurwitz) : Hurwitz :=
  ⟨x.c0 + x.c3, -x.c1, -x.c2, -x.c3⟩

/-- Reduced norm on Hurwitz integers. -/
def norm (x : Hurwitz) : ℤ :=
  x.c0 ^ 2 + x.c1 ^ 2 + x.c2 ^ 2 + x.c3 ^ 2 + (x.c0 + x.c1 + x.c2) * x.c3

/-- Reduced trace on Hurwitz integers. -/
def trace (x : Hurwitz) : ℤ :=
  2 * x.c0 + x.c3

/-- Natural-number reduced norm. -/
def normNat (x : Hurwitz) : ℕ := x.norm.toNat

lemma natCast_eq (n : ℕ) : (n : Hurwitz) = ⟨(n : ℤ), 0, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    apply Hurwitz.ext <;> simp

lemma intCast_eq (n : ℤ) : (n : Hurwitz) = ⟨n, 0, 0, 0⟩ := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using natCast_eq k
  | negSucc k =>
    rw [Int.cast_negSucc, natCast_eq]
    apply Hurwitz.ext <;> simp [Int.negSucc_eq]

lemma conj_one : conj 1 = 1 := by apply Hurwitz.ext <;> simp [conj]
lemma conj_zero : conj 0 = 0 := by apply Hurwitz.ext <;> simp [conj]
lemma conj_add (x y : Hurwitz) : conj (x + y) = conj x + conj y := by
  apply Hurwitz.ext <;> (simp [conj]; ring)
lemma conj_neg (x : Hurwitz) : conj (-x) = -conj x := by
  apply Hurwitz.ext
  · simp [conj]; ring
  · simp [conj]
  · simp [conj]
  · simp [conj]
lemma conj_sub (x y : Hurwitz) : conj (x - y) = conj x - conj y := by
  apply Hurwitz.ext <;> (simp [conj]; ring)
lemma conj_conj (x : Hurwitz) : conj (conj x) = x := by apply Hurwitz.ext <;> simp [conj]
lemma conj_mul (x y : Hurwitz) : conj (x * y) = conj y * conj x := by
  apply Hurwitz.ext <;> simp [conj] <;> ring

lemma mul_conj (x : Hurwitz) : x * conj x = (x.norm : Hurwitz) := by
  rw [intCast_eq]
  apply Hurwitz.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, conj, norm] <;> ring

lemma conj_mul_self (x : Hurwitz) : conj x * x = (x.norm : Hurwitz) := by
  rw [intCast_eq]
  apply Hurwitz.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, conj, norm] <;> ring

lemma add_conj (x : Hurwitz) : x + conj x = (x.trace : Hurwitz) := by
  rw [intCast_eq]
  apply Hurwitz.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, conj, trace] <;> ring

lemma norm_conj (x : Hurwitz) : (conj x).norm = x.norm := by
  simp only [conj, norm]; ring

lemma norm_mul (x y : Hurwitz) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_c0, mul_c1, mul_c2, mul_c3]; ring

lemma norm_one : (1 : Hurwitz).norm = 1 := by simp [norm]
lemma norm_zero : (0 : Hurwitz).norm = 0 := by simp [norm]

lemma four_mul_norm (x : Hurwitz) :
    4 * x.norm = (2 * x.c0 + x.c3) ^ 2 + (2 * x.c1 + x.c3) ^ 2 +
      (2 * x.c2 + x.c3) ^ 2 + x.c3 ^ 2 := by
  simp only [norm]; ring

lemma norm_nonneg (x : Hurwitz) : 0 ≤ x.norm := by
  have h := four_mul_norm x
  have s0 := sq_nonneg (2 * x.c0 + x.c3)
  have s1 := sq_nonneg (2 * x.c1 + x.c3)
  have s2 := sq_nonneg (2 * x.c2 + x.c3)
  have s3 := sq_nonneg x.c3
  nlinarith

lemma normNat_cast (x : Hurwitz) : (x.normNat : ℤ) = x.norm :=
  Int.toNat_of_nonneg (norm_nonneg x)

lemma norm_eq_zero_iff (x : Hurwitz) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm x
    rw [h] at h4
    have s0 := sq_nonneg (2 * x.c0 + x.c3)
    have s1 := sq_nonneg (2 * x.c1 + x.c3)
    have s2 := sq_nonneg (2 * x.c2 + x.c3)
    have s3 := sq_nonneg x.c3
    have h0 : 2 * x.c0 + x.c3 = 0 := by nlinarith
    have h1 : 2 * x.c1 + x.c3 = 0 := by nlinarith
    have h2 : 2 * x.c2 + x.c3 = 0 := by nlinarith
    have h3 : x.c3 = 0 := by nlinarith
    apply Hurwitz.ext <;> simp <;> omega
  · rintro rfl; exact norm_zero

lemma norm_pos_of_ne_zero {x : Hurwitz} (hx : x ≠ 0) : 0 < x.norm :=
  lt_of_le_of_ne (norm_nonneg x) (Ne.symm (mt (norm_eq_zero_iff x).mp hx))

lemma charpoly (x : Hurwitz) : x ^ 2 - (x.trace : Hurwitz) * x + (x.norm : Hurwitz) = 0 := by
  rw [sq, intCast_eq x.trace, intCast_eq x.norm]
  apply Hurwitz.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, sub_c0, sub_c1, sub_c2, sub_c3,
    mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3, trace, norm] <;> ring

lemma mul_eq_zero_iff (x y : Hurwitz) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← norm_eq_zero_iff, norm_mul, mul_eq_zero, norm_eq_zero_iff, norm_eq_zero_iff]

instance : NoZeroDivisors Hurwitz where
  eq_zero_or_eq_zero_of_mul_eq_zero h := (mul_eq_zero_iff _ _).mp h

instance : Nontrivial Hurwitz :=
  ⟨⟨0, 1, by intro h; have := congrArg Hurwitz.c0 h; simp at this⟩⟩

/-- Canonical embedding of `Hurwitz` into the rational Hamilton quaternions `Quaternion ℚ`. -/
def toQuat (x : Hurwitz) : Quaternion ℚ :=
  ⟨(2 * x.c0 + x.c3 : ℚ) / 2, (2 * x.c1 + x.c3 : ℚ) / 2,
    (2 * x.c2 + x.c3 : ℚ) / 2, (x.c3 : ℚ) / 2⟩

def toQuatRingHom : Hurwitz →+* Quaternion ℚ where
  toFun := toQuat
  map_one' := by ext <;> simp [toQuat]
  map_mul' x y := by ext <;> simp [toQuat] <;> ring
  map_zero' := by ext <;> simp [toQuat]
  map_add' x y := by ext <;> simp [toQuat] <;> ring

lemma toQuat_zero : toQuat 0 = 0 := toQuatRingHom.map_zero
lemma toQuat_one : toQuat 1 = 1 := toQuatRingHom.map_one
lemma toQuat_add (x y : Hurwitz) : toQuat (x + y) = toQuat x + toQuat y :=
  toQuatRingHom.map_add x y
lemma toQuat_sub (x y : Hurwitz) : toQuat (x - y) = toQuat x - toQuat y :=
  toQuatRingHom.map_sub x y
lemma toQuat_mul (x y : Hurwitz) : toQuat (x * y) = toQuat x * toQuat y :=
  toQuatRingHom.map_mul x y

lemma toQuat_injective : Function.Injective toQuat := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [toQuat] at h0 h1 h2 h3
  have hc3 : x.c3 = y.c3 := by exact_mod_cast (by linarith : (x.c3 : ℚ) = y.c3)
  have hc0 : x.c0 = y.c0 := by
    have : (2 * x.c0 + x.c3 : ℚ) = 2 * y.c0 + y.c3 := by linarith
    have : (x.c0 : ℚ) = y.c0 := by rw [hc3] at this; linarith
    exact_mod_cast this
  have hc1 : x.c1 = y.c1 := by
    have : (2 * x.c1 + x.c3 : ℚ) = 2 * y.c1 + y.c3 := by linarith
    have : (x.c1 : ℚ) = y.c1 := by rw [hc3] at this; linarith
    exact_mod_cast this
  have hc2 : x.c2 = y.c2 := by
    have : (2 * x.c2 + x.c3 : ℚ) = 2 * y.c2 + y.c3 := by linarith
    have : (x.c2 : ℚ) = y.c2 := by rw [hc3] at this; linarith
    exact_mod_cast this
  apply Hurwitz.ext <;> assumption

lemma toQuat_conj (x : Hurwitz) : toQuat (conj x) = star (toQuat x) := by
  ext <;> simp [toQuat, conj] <;> ring

lemma toQuat_normSq (x : Hurwitz) : Quaternion.normSq (toQuat x) = (x.norm : ℚ) := by
  simp only [Quaternion.normSq_def', toQuat, norm]
  push_cast
  ring

/-- Lipschitz quaternion `a + b*i + c*j + d*k` as a Hurwitz integer. -/
def ofLipschitz (a b c d : ℤ) : Hurwitz :=
  ⟨a - d, b - d, c - d, 2 * d⟩

lemma ofLipschitz_injective :
    Function.Injective (fun t : ℤ × ℤ × ℤ × ℤ => ofLipschitz t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
  have e0 := congrArg Hurwitz.c0 h
  have e1 := congrArg Hurwitz.c1 h
  have e2 := congrArg Hurwitz.c2 h
  have e3 := congrArg Hurwitz.c3 h
  simp only [ofLipschitz] at e0 e1 e2 e3
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma toQuat_ofLipschitz (a b c d : ℤ) :
    toQuat (ofLipschitz a b c d) = ⟨a, b, c, d⟩ := by
  ext <;> simp [toQuat, ofLipschitz] <;> ring

/-- Pure imaginary Lipschitz quaternion `b*i + c*j + d*k`. -/
def ofPureInt (b c d : ℤ) : Hurwitz := ofLipschitz 0 b c d

@[simp] lemma trace_ofPureInt (b c d : ℤ) : (ofPureInt b c d).trace = 0 := by
  simp [ofPureInt, ofLipschitz, trace]

@[simp] lemma norm_ofPureInt (b c d : ℤ) :
    (ofPureInt b c d).norm = b ^ 2 + c ^ 2 + d ^ 2 := by
  simp [ofPureInt, ofLipschitz, norm]; ring

/-- Half-integer Hurwitz quaternion `(a + b*i + c*j + d*k) / 2` for odd `a, b, c, d`. -/
def ofHalfOdd4 (a b c d : ℤ) : Hurwitz :=
  ⟨(a - d) / 2, (b - d) / 2, (c - d) / 2, d⟩

/-- Half-integer Hurwitz quaternion `(1 + b*i + c*j + d*k) / 2` for odd `b, c, d`. -/
def ofHalfOdd (b c d : ℤ) : Hurwitz := ofHalfOdd4 1 b c d

lemma trace_ofHalfOdd {b c d : ℤ} (hd : d % 2 = 1) :
    (ofHalfOdd b c d).trace = 1 := by
  simp only [ofHalfOdd, ofHalfOdd4, trace]; omega

lemma four_mul_norm_ofHalfOdd4 {a b c d : ℤ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1) :
    4 * (ofHalfOdd4 a b c d).norm = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [four_mul_norm]
  simp only [ofHalfOdd4]
  have h0 : 2 * ((a - d) / 2) + d = a := by omega
  have h1 : 2 * ((b - d) / 2) + d = b := by omega
  have h2 : 2 * ((c - d) / 2) + d = c := by omega
  rw [h0, h1, h2]

lemma four_mul_norm_ofHalfOdd {b c d : ℤ} (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1) :
    4 * (ofHalfOdd b c d).norm = 1 + b ^ 2 + c ^ 2 + d ^ 2 := by
  simpa [ofHalfOdd] using four_mul_norm_ofHalfOdd4 (by omega : (1 : ℤ) % 2 = 1) hb hc hd

/-! ### Left and Right Euclidean Division and Principal Ideals -/

private lemma exists_nearest_int (r : ℚ) : ∃ m : ℤ, |r - m| ≤ (1 : ℚ) / 2 := by
  refine ⟨round r, ?_⟩
  simpa [abs_sub_comm] using abs_sub_round r

/-- Left Euclidean division in the Hurwitz ring. -/
theorem exists_left_div (x y : Hurwitz) (hy : y ≠ 0) :
    ∃ q r : Hurwitz, x = q * y + r ∧ r.norm < y.norm := by
  have hyq : toQuat y ≠ 0 := fun h => hy (toQuat_injective (h.trans toQuat_zero.symm))
  set z : Quaternion ℚ := toQuat x * (toQuat y)⁻¹
  obtain ⟨a0, ha0⟩ := exists_nearest_int z.re
  obtain ⟨b0, hb0⟩ := exists_nearest_int z.imI
  obtain ⟨c0, hc0⟩ := exists_nearest_int z.imJ
  obtain ⟨d0, hd0⟩ := exists_nearest_int z.imK
  have hsq : ∀ u : ℚ, |u| ≤ 1 / 2 → u ^ 2 ≤ 1 / 4 := fun u hu => by
    have := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    linarith
  have hsq_lt : ∀ u : ℚ, |u| < 1 / 2 → u ^ 2 < 1 / 4 := fun u hu => by
    have h1 := (abs_lt.mp hu).1
    have h2 := (abs_lt.mp hu).2
    nlinarith
  by_cases hall : |z.re - a0| = 1 / 2 ∧ |z.imI - b0| = 1 / 2 ∧
      |z.imJ - c0| = 1 / 2 ∧ |z.imK - d0| = 1 / 2
  · rcases hall with ⟨ha, hb, hc, hd⟩
    have half_odd : ∀ (u : ℚ) (m : ℤ), |u - m| = 1 / 2 → ∃ k : ℤ, u = (k : ℚ) / 2 ∧ k % 2 = 1 := by
      intro u m hm
      rcases eq_or_eq_neg_of_abs_eq hm with h | h
      · refine ⟨2 * m + 1, ?_, by omega⟩; push_cast; linarith
      · refine ⟨2 * m - 1, ?_, by omega⟩; push_cast; linarith
    obtain ⟨ka, hka, hka_odd⟩ := half_odd z.re a0 ha
    obtain ⟨kb, hkb, hkb_odd⟩ := half_odd z.imI b0 hb
    obtain ⟨kc, hkc, hkc_odd⟩ := half_odd z.imJ c0 hc
    obtain ⟨kd, hkd, hkd_odd⟩ := half_odd z.imK d0 hd
    let q : Hurwitz := ofHalfOdd4 ka kb kc kd
    have hqz : toQuat q = z := by
      ext
      · simp only [toQuat, q, ofHalfOdd4, hka]
        have : 2 * ((ka - kd) / 2) + kd = ka := by omega
        exact_mod_cast congrArg (fun t : ℤ => (t : ℚ) / 2) this
      · simp only [toQuat, q, ofHalfOdd4, hkb]
        have : 2 * ((kb - kd) / 2) + kd = kb := by omega
        exact_mod_cast congrArg (fun t : ℤ => (t : ℚ) / 2) this
      · simp only [toQuat, q, ofHalfOdd4, hkc]
        have : 2 * ((kc - kd) / 2) + kd = kc := by omega
        exact_mod_cast congrArg (fun t : ℤ => (t : ℚ) / 2) this
      · simp only [toQuat, q, ofHalfOdd4, hkd]
    refine ⟨q, 0, ?_, ?_⟩
    · rw [add_zero]
      apply toQuat_injective
      rw [toQuat_mul, hqz]
      simp [z, hyq]
    · rw [norm_zero]
      exact norm_pos_of_ne_zero hy
  · let q : Hurwitz := ofLipschitz a0 b0 c0 d0
    refine ⟨q, x - q * y, by abel, ?_⟩
    have hdiff : toQuat (x - q * y) = (z - toQuat q) * toQuat y := by
      rw [toQuat_sub, toQuat_mul, sub_mul]
      simp [z, hyq]
    have hnorm_lt : Quaternion.normSq (z - toQuat q) < 1 := by
      rw [Quaternion.normSq_def', toQuat_ofLipschitz]
      change (z.re - a0) ^ 2 + (z.imI - b0) ^ 2 + (z.imJ - c0) ^ 2 + (z.imK - d0) ^ 2 < 1
      have h1 := hsq _ ha0
      have h2 := hsq _ hb0
      have h3 := hsq _ hc0
      have h4 := hsq _ hd0
      push Not at hall
      by_cases hA : |z.re - a0| < 1 / 2
      · linarith [hsq_lt _ hA]
      · have heA : |z.re - a0| = 1 / 2 := le_antisymm ha0 (not_lt.mp hA)
        by_cases hB : |z.imI - b0| < 1 / 2
        · linarith [hsq_lt _ hB]
        · have heB : |z.imI - b0| = 1 / 2 := le_antisymm hb0 (not_lt.mp hB)
          by_cases hC : |z.imJ - c0| < 1 / 2
          · linarith [hsq_lt _ hC]
          · have heC : |z.imJ - c0| = 1 / 2 := le_antisymm hc0 (not_lt.mp hC)
            have hD : |z.imK - d0| < 1 / 2 := lt_of_le_of_ne hd0 (hall heA heB heC)
            linarith [hsq_lt _ hD]
    have hq_norm : ((x - q * y).norm : ℚ) < (y.norm : ℚ) := by
      rw [← toQuat_normSq, hdiff, map_mul, toQuat_normSq]
      have hypos : (0 : ℚ) < (y.norm : ℚ) := by exact_mod_cast norm_pos_of_ne_zero hy
      nlinarith
    exact_mod_cast hq_norm

/-- Right Euclidean division in the Hurwitz ring. -/
theorem exists_right_div (x y : Hurwitz) (hy : y ≠ 0) :
    ∃ q r : Hurwitz, x = y * q + r ∧ r.norm < y.norm := by
  have hyc : conj y ≠ 0 := fun h => hy (by rw [← conj_conj y, h, conj_zero])
  obtain ⟨q, r, hdiv, hlt⟩ := exists_left_div (conj x) (conj y) hyc
  refine ⟨conj q, conj r, ?_, ?_⟩
  · have h := congrArg conj hdiv
    rw [conj_conj, conj_add, conj_mul, conj_conj] at h
    exact h
  · simpa [norm_conj] using hlt

/-- Every left ideal of the Hurwitz ring is principal. -/
theorem exists_left_ideal_gen (L : AddSubgroup Hurwitz)
    (hL : ∀ a x : Hurwitz, x ∈ L → a * x ∈ L) :
    ∃ γ : Hurwitz, ∀ x : Hurwitz, x ∈ L ↔ ∃ a : Hurwitz, x = a * γ := by
  classical
  by_cases htriv : ∀ x ∈ L, x = 0
  · refine ⟨0, fun x => ⟨fun hx => ⟨0, by simp [htriv x hx]⟩, ?_⟩⟩
    rintro ⟨a, rfl⟩; simp
  · push Not at htriv
    have hne : ∃ n : ℕ, ∃ γ ∈ L, γ ≠ 0 ∧ γ.normNat = n := by
      rcases htriv with ⟨x, hx, hx0⟩
      exact ⟨x.normNat, x, hx, hx0, rfl⟩
    obtain ⟨γ, hγL, hγ0, hγn⟩ := Nat.find_spec hne
    refine ⟨γ, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨q, r, hxr, hlt⟩ := exists_left_div x γ hγ0
      have hrL : r ∈ L := by
        have : r = x - q * γ := by rw [hxr]; abel
        rw [this]
        exact L.sub_mem hx (hL q γ hγL)
      have hr0 : r = 0 := by
        by_contra hrne
        have hr_lt : r.normNat < Nat.find hne := by
          rw [← hγn]
          have h1 : (r.normNat : ℤ) < (γ.normNat : ℤ) := by
            rw [normNat_cast, normNat_cast]; exact hlt
          exact_mod_cast h1
        exact Nat.find_min hne hr_lt ⟨r, hrL, hrne, rfl⟩
      exact ⟨q, by rw [hxr, hr0, add_zero]⟩
    · rintro ⟨a, rfl⟩
      exact hL a γ hγL

/-- Every right ideal of the Hurwitz ring is principal. -/
theorem exists_right_ideal_gen (L : AddSubgroup Hurwitz)
    (hL : ∀ a x : Hurwitz, x ∈ L → x * a ∈ L) :
    ∃ γ : Hurwitz, ∀ x : Hurwitz, x ∈ L ↔ ∃ a : Hurwitz, x = γ * a := by
  let L' : AddSubgroup Hurwitz :=
    { add_mem' := fun ha hb => by change conj (_ + _) ∈ L; rw [conj_add]; exact L.add_mem ha hb
      carrier := {x | conj x ∈ L}
      zero_mem' := by change conj 0 ∈ L; rw [conj_zero]; exact L.zero_mem
      neg_mem' := fun ha => by change conj (-_) ∈ L; rw [conj_neg]; exact L.neg_mem ha }
  have hL' : ∀ a x : Hurwitz, x ∈ L' → a * x ∈ L' := by
    intro a x hx
    change conj (a * x) ∈ L
    rw [conj_mul]
    exact hL (conj a) (conj x) hx
  obtain ⟨γ', hγ'⟩ := exists_left_ideal_gen L' hL'
  refine ⟨conj γ', fun x => ?_⟩
  have hx : x ∈ L ↔ conj x ∈ L' := by simp [L', conj_conj]
  rw [hx, hγ']
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨conj a, ?_⟩
    have := congrArg conj ha
    rw [conj_conj, conj_mul] at this
    exact this
  · rintro ⟨a, rfl⟩
    exact ⟨conj a, by rw [conj_mul, conj_conj]⟩

/-! ### Direct Duplicate-Free Lists of Units (`|U| = 24`) and Norm-5 Elements (`|N5| = 144`) -/

/-- Explicit duplicate-free list of the 24 Hurwitz units. -/
def unitsList : List Hurwitz :=
  [ofLipschitz 1 0 0 0, ofLipschitz (-1) 0 0 0,
   ofLipschitz 0 1 0 0, ofLipschitz 0 (-1) 0 0,
   ofLipschitz 0 0 1 0, ofLipschitz 0 0 (-1) 0,
   ofLipschitz 0 0 0 1, ofLipschitz 0 0 0 (-1)] ++
  ([-1, 1] : List ℤ).flatMap fun a =>
  ([-1, 1] : List ℤ).flatMap fun b =>
  ([-1, 1] : List ℤ).flatMap fun c =>
  ([-1, 1] : List ℤ).map fun d => ofHalfOdd4 a b c d

lemma unitsList_nodup : unitsList.Nodup := by decide
lemma unitsList_length : unitsList.length = 24 := by decide

/-- The `Finset` of 24 Hurwitz units. -/
def unitsFinset : Finset Hurwitz := ⟨unitsList, unitsList_nodup⟩

lemma card_unitsFinset : unitsFinset.card = 24 := unitsList_length

lemma mem_unitsList_iff (x : Hurwitz) : x ∈ unitsList ↔ x.norm = 1 := by
  constructor
  · intro hx
    revert x hx
    decide
  · intro hx
    have h4 := four_mul_norm x
    rw [hx] at h4
    set a := 2 * x.c0 + x.c3
    set b := 2 * x.c1 + x.c3
    set c := 2 * x.c2 + x.c3
    set d := x.c3
    rcases Int.emod_two_eq_zero_or_one d with hd0 | hd1
    · have ea : 2 * (a / 2) = a := by omega
      have eb : 2 * (b / 2) = b := by omega
      have ec : 2 * (c / 2) = c := by omega
      have ed : 2 * (d / 2) = d := by omega
      have h1 : (a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2 + (d / 2) ^ 2 = 1 := by
        rw [← ea, ← eb, ← ec, ← ed] at h4
        linarith
      have hax : x = ofLipschitz (a / 2) (b / 2) (c / 2) (d / 2) := by
        apply Hurwitz.ext <;> simp [ofLipschitz, a, b, c, d] <;> omega
      rw [hax]
      have bnd1 : ∀ u : ℤ, u ^ 2 ≤ 1 → u ∈ ([-1, 0, 1] : List ℤ) := fun u hu => by
        have : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hp := bnd1 (a / 2) (by nlinarith [sq_nonneg (b / 2), sq_nonneg (c / 2), sq_nonneg (d / 2)])
      have hq := bnd1 (b / 2) (by nlinarith [sq_nonneg (a / 2), sq_nonneg (c / 2), sq_nonneg (d / 2)])
      have hr := bnd1 (c / 2) (by nlinarith [sq_nonneg (a / 2), sq_nonneg (b / 2), sq_nonneg (d / 2)])
      have hs := bnd1 (d / 2) (by nlinarith [sq_nonneg (a / 2), sq_nonneg (b / 2), sq_nonneg (c / 2)])
      have hcheck : ∀ p ∈ ([-1, 0, 1] : List ℤ),
          ∀ q ∈ ([-1, 0, 1] : List ℤ),
          ∀ r ∈ ([-1, 0, 1] : List ℤ),
          ∀ s ∈ ([-1, 0, 1] : List ℤ),
          p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 1 → ofLipschitz p q r s ∈ unitsList := by decide
      exact hcheck _ hp _ hq _ hr _ hs h1
    · have hax : x = ofHalfOdd4 a b c d := by
        apply Hurwitz.ext <;> simp [ofHalfOdd4, a, b, c, d]
      rw [hax]
      have odd_one : ∀ u : ℤ, u % 2 = 1 → u ^ 2 ≤ 4 → u = -1 ∨ u = 1 := fun u hu hsq => by
        have : -2 ≤ u ∧ u ≤ 2 := by constructor <;> nlinarith
        omega
      have ha : a = -1 ∨ a = 1 :=
        odd_one a (by omega) (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
      have hb : b = -1 ∨ b = 1 :=
        odd_one b (by omega) (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
      have hc : c = -1 ∨ c = 1 :=
        odd_one c (by omega) (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
      have hd : d = -1 ∨ d = 1 :=
        odd_one d hd1 (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
      simp only [unitsList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false]
      right
      exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩

lemma mem_unitsFinset_iff (x : Hurwitz) : x ∈ unitsFinset ↔ x.norm = 1 :=
  mem_unitsList_iff x

/-- Explicit duplicate-free list of the 48 Lipschitz norm-5 Hurwitz integers. -/
private def norm5EvenTuples : List (ℤ × ℤ × ℤ × ℤ) :=
  ([(2, 1), (2, -1), (-2, 1), (-2, -1)] : List (ℤ × ℤ)).flatMap fun s =>
    [(s.1, s.2, 0, 0), (s.1, 0, s.2, 0), (s.1, 0, 0, s.2),
     (s.2, s.1, 0, 0), (0, s.1, s.2, 0), (0, s.1, 0, s.2),
     (s.2, 0, s.1, 0), (0, s.2, s.1, 0), (0, 0, s.1, s.2),
     (s.2, 0, 0, s.1), (0, s.2, 0, s.1), (0, 0, s.2, s.1)]

private def norm5EvenList : List Hurwitz :=
  norm5EvenTuples.map fun t => ofLipschitz t.1 t.2.1 t.2.2.1 t.2.2.2

/-- Explicit duplicate-free list of the 96 half-integer norm-5 Hurwitz integers. -/
private def norm5OddTuples : List (ℤ × ℤ × ℤ × ℤ) :=
  ([-1, 1] : List ℤ).flatMap fun s0 =>
  ([-1, 1] : List ℤ).flatMap fun s1 =>
  ([-1, 1] : List ℤ).flatMap fun s2 =>
  ([-1, 1] : List ℤ).flatMap fun s3 =>
    [(3 * s0, 3 * s1, s2, s3), (3 * s0, s1, 3 * s2, s3), (3 * s0, s1, s2, 3 * s3),
     (s0, 3 * s1, 3 * s2, s3), (s0, 3 * s1, s2, 3 * s3), (s0, s1, 3 * s2, 3 * s3)]

private def norm5OddList : List Hurwitz :=
  norm5OddTuples.map fun t => ofHalfOdd4 t.1 t.2.1 t.2.2.1 t.2.2.2

/-- Explicit duplicate-free list of all 144 norm-5 Hurwitz integers. -/
def norm5List : List Hurwitz := norm5EvenList ++ norm5OddList

private lemma norm5EvenTuples_nodup : norm5EvenTuples.Nodup := by decide
private lemma norm5OddTuples_nodup : norm5OddTuples.Nodup := by decide

lemma norm5List_nodup : norm5List.Nodup := by
  rw [norm5List, List.nodup_append]
  refine ⟨norm5EvenTuples_nodup.map ofLipschitz_injective, ?_, ?_⟩
  · apply List.Nodup.map_on _ norm5OddTuples_nodup
    intro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 heq
    have hodd : ∀ t ∈ norm5OddTuples,
        t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1 := by decide
    obtain ⟨ha1, hb1, hc1, hd1⟩ := hodd _ h1
    obtain ⟨ha2, hb2, hc2, hd2⟩ := hodd _ h2
    dsimp only at ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2
    have e0 := congrArg Hurwitz.c0 heq
    have e1 := congrArg Hurwitz.c1 heq
    have e2 := congrArg Hurwitz.c2 heq
    have e3 := congrArg Hurwitz.c3 heq
    simp only [ofHalfOdd4] at e0 e1 e2 e3
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, e3⟩
  · intro x hx1 y hx2 hxy
    subst hxy
    rcases List.mem_map.mp hx1 with ⟨t1, _, ht1⟩
    rcases List.mem_map.mp hx2 with ⟨t2, ht2, ht2eq⟩
    have hodd : ∀ t ∈ norm5OddTuples, t.2.2.2 % 2 = 1 := by decide
    have hd1 := hodd t2 ht2
    have e3 := congrArg Hurwitz.c3 (ht1.trans ht2eq.symm)
    simp only [ofLipschitz, ofHalfOdd4] at e3
    omega

lemma norm5List_length : norm5List.length = 144 := by
  rw [norm5List, List.length_append, norm5EvenList, norm5OddList, List.length_map, List.length_map]
  decide

/-- The `Finset` of 144 Hurwitz integers of norm 5. -/
def norm5Finset : Finset Hurwitz := ⟨norm5List, norm5List_nodup⟩

lemma card_norm5Finset : norm5Finset.card = 144 := norm5List_length

lemma mem_norm5List_iff (x : Hurwitz) : x ∈ norm5List ↔ x.norm = 5 := by
  constructor
  · intro hx
    rcases List.mem_append.mp hx with he | ho
    · rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
      have h5 : ∀ u ∈ norm5EvenTuples, (ofLipschitz u.1 u.2.1 u.2.2.1 u.2.2.2).norm = 5 := by decide
      exact h5 t ht
    · rcases List.mem_map.mp ho with ⟨t, ht, rfl⟩
      have h5 : ∀ u ∈ norm5OddTuples, (ofHalfOdd4 u.1 u.2.1 u.2.2.1 u.2.2.2).norm = 5 := by decide
      exact h5 t ht
  · intro hx
    have h4 := four_mul_norm x
    rw [hx] at h4
    set a := 2 * x.c0 + x.c3
    set b := 2 * x.c1 + x.c3
    set c := 2 * x.c2 + x.c3
    set d := x.c3
    rcases Int.emod_two_eq_zero_or_one d with hd0 | hd1
    · apply List.mem_append_left
      have ea : 2 * (a / 2) = a := by omega
      have eb : 2 * (b / 2) = b := by omega
      have ec : 2 * (c / 2) = c := by omega
      have ed : 2 * (d / 2) = d := by omega
      have h5 : (a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2 + (d / 2) ^ 2 = 5 := by
        rw [← ea, ← eb, ← ec, ← ed] at h4
        linarith
      have hax : x = ofLipschitz (a / 2) (b / 2) (c / 2) (d / 2) := by
        apply Hurwitz.ext <;> simp [ofLipschitz, a, b, c, d] <;> omega
      rw [hax]
      refine List.mem_map.mpr ⟨(a / 2, b / 2, c / 2, d / 2), ?_, rfl⟩
      have bnd5 : ∀ u : ℤ, u ^ 2 ≤ 5 → u ∈ ([-2, -1, 0, 1, 2] : List ℤ) := fun u hu => by
        have : -2 ≤ u ∧ u ≤ 2 := by constructor <;> nlinarith
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have ha' := bnd5 (a / 2) (by nlinarith [sq_nonneg (b / 2), sq_nonneg (c / 2), sq_nonneg (d / 2)])
      have hb' := bnd5 (b / 2) (by nlinarith [sq_nonneg (a / 2), sq_nonneg (c / 2), sq_nonneg (d / 2)])
      have hc' := bnd5 (c / 2) (by nlinarith [sq_nonneg (a / 2), sq_nonneg (b / 2), sq_nonneg (d / 2)])
      have hd' := bnd5 (d / 2) (by nlinarith [sq_nonneg (a / 2), sq_nonneg (b / 2), sq_nonneg (c / 2)])
      have hcheck : ∀ p ∈ ([-2, -1, 0, 1, 2] : List ℤ),
          ∀ q ∈ ([-2, -1, 0, 1, 2] : List ℤ),
          ∀ r ∈ ([-2, -1, 0, 1, 2] : List ℤ),
          ∀ s ∈ ([-2, -1, 0, 1, 2] : List ℤ),
          p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 5 → (p, q, r, s) ∈ norm5EvenTuples := by decide
      exact hcheck _ ha' _ hb' _ hc' _ hd' h5
    · apply List.mem_append_right
      have hax : x = ofHalfOdd4 a b c d := by
        apply Hurwitz.ext <;> simp [ofHalfOdd4, a, b, c, d]
      rw [hax]
      refine List.mem_map.mpr ⟨(a, b, c, d), ?_, rfl⟩
      have bnd20 : ∀ u : ℤ, u % 2 = 1 → u ^ 2 ≤ 20 → u ∈ ([-3, -1, 1, 3] : List ℤ) :=
        fun u hu hsq => by
          have : -4 ≤ u ∧ u ≤ 4 := by constructor <;> nlinarith
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have ha' := bnd20 a (by omega) (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
      have hb' := bnd20 b (by omega) (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
      have hc' := bnd20 c (by omega) (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
      have hd' := bnd20 d hd1 (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
      have hcheck : ∀ A ∈ ([-3, -1, 1, 3] : List ℤ),
          ∀ B ∈ ([-3, -1, 1, 3] : List ℤ),
          ∀ C ∈ ([-3, -1, 1, 3] : List ℤ),
          ∀ D ∈ ([-3, -1, 1, 3] : List ℤ),
          A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = 20 → (A, B, C, D) ∈ norm5OddTuples := by decide
      exact hcheck _ ha' _ hb' _ hc' _ hd' (by linarith)

lemma mem_norm5Finset_iff (x : Hurwitz) : x ∈ norm5Finset ↔ x.norm = 5 :=
  mem_norm5List_iff x

private lemma countP_flatMap {α β : Type*} (L : List α) (f : α → List β) (p : β → Bool) :
    (L.flatMap f).countP p = (L.map (fun x => (f x).countP p)).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.countP_append, ih]

/-- Shallow-depth decomposition of `norm5List.countP p` (max list length 12) for fast kernel reduction. -/
lemma countP_norm5List (p : Hurwitz → Bool) :
    norm5List.countP p =
      (([(2, 1), (2, -1), (-2, 1), (-2, -1)] : List (ℤ × ℤ)).map fun s =>
        ([(s.1, s.2, 0, 0), (s.1, 0, s.2, 0), (s.1, 0, 0, s.2),
          (s.2, s.1, 0, 0), (0, s.1, s.2, 0), (0, s.1, 0, s.2),
          (s.2, 0, s.1, 0), (0, s.2, s.1, 0), (0, 0, s.1, s.2),
          (s.2, 0, 0, s.1), (0, s.2, 0, s.1), (0, 0, s.2, s.1)] : List (ℤ × ℤ × ℤ × ℤ)).countP
          (fun t => p (ofLipschitz t.1 t.2.1 t.2.2.1 t.2.2.2))).sum +
      (([-1, 1] : List ℤ).map fun s0 =>
        (([-1, 1] : List ℤ).map fun s1 =>
          (([-1, 1] : List ℤ).map fun s2 =>
            (([-1, 1] : List ℤ).map fun s3 =>
              ([(3 * s0, 3 * s1, s2, s3), (3 * s0, s1, 3 * s2, s3), (3 * s0, s1, s2, 3 * s3),
                (s0, 3 * s1, 3 * s2, s3), (s0, 3 * s1, s2, 3 * s3), (s0, s1, 3 * s2, 3 * s3)] :
                List (ℤ × ℤ × ℤ × ℤ)).countP
                (fun t => p (ofHalfOdd4 t.1 t.2.1 t.2.2.1 t.2.2.2))).sum).sum).sum).sum := by
  simp only [norm5List, norm5EvenList, norm5OddList, norm5EvenTuples, norm5OddTuples,
    List.countP_append, List.countP_map, countP_flatMap, Function.comp_def]

end Hurwitz

/-! ### Hurwitz Quaternions Modulo `m` -/

/-- Hurwitz integers reduced modulo `m`, represented in the `(1, i, j, ω)` basis. -/
structure HurwitzMod (m : ℕ) where
  c0 : ZMod m
  c1 : ZMod m
  c2 : ZMod m
  c3 : ZMod m
  deriving DecidableEq

namespace HurwitzMod

variable {m : ℕ}

lemma ext {x y : HurwitzMod m} (h₀ : x.c0 = y.c0) (h₁ : x.c1 = y.c1)
    (h₂ : x.c2 = y.c2) (h₃ : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

instance : Zero (HurwitzMod m) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (HurwitzMod m) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (HurwitzMod m) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg (HurwitzMod m) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Sub (HurwitzMod m) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩

def mul (x y : HurwitzMod m) : HurwitzMod m where
  c0 := x.c0 * y.c0 - x.c1 * y.c1 - x.c1 * y.c2 - x.c1 * y.c3 +
    x.c2 * y.c1 - x.c2 * y.c2 - x.c3 * y.c2 - x.c3 * y.c3
  c1 := x.c0 * y.c1 + x.c1 * y.c0 - x.c1 * y.c2 + x.c2 * y.c1 +
    x.c2 * y.c3 + x.c3 * y.c1 - x.c3 * y.c2
  c2 := x.c0 * y.c2 - x.c1 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 +
    x.c2 * y.c1 + x.c2 * y.c3 + x.c3 * y.c1
  c3 := x.c0 * y.c3 + 2 * x.c1 * y.c2 + x.c1 * y.c3 - 2 * x.c2 * y.c1 -
    x.c2 * y.c3 + x.c3 * y.c0 - x.c3 * y.c1 + x.c3 * y.c2 + x.c3 * y.c3

instance : Mul (HurwitzMod m) := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : HurwitzMod m).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : HurwitzMod m).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : HurwitzMod m).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : HurwitzMod m).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : HurwitzMod m).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : HurwitzMod m).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : HurwitzMod m).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : HurwitzMod m).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : HurwitzMod m) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : HurwitzMod m) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : HurwitzMod m) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : HurwitzMod m) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : HurwitzMod m) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : HurwitzMod m) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : HurwitzMod m) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : HurwitzMod m) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : HurwitzMod m) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : HurwitzMod m) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : HurwitzMod m) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : HurwitzMod m) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma mul_c0 (x y : HurwitzMod m) : (x * y).c0 =
    x.c0 * y.c0 - x.c1 * y.c1 - x.c1 * y.c2 - x.c1 * y.c3 +
    x.c2 * y.c1 - x.c2 * y.c2 - x.c3 * y.c2 - x.c3 * y.c3 := rfl
@[simp] lemma mul_c1 (x y : HurwitzMod m) : (x * y).c1 =
    x.c0 * y.c1 + x.c1 * y.c0 - x.c1 * y.c2 + x.c2 * y.c1 +
    x.c2 * y.c3 + x.c3 * y.c1 - x.c3 * y.c2 := rfl
@[simp] lemma mul_c2 (x y : HurwitzMod m) : (x * y).c2 =
    x.c0 * y.c2 - x.c1 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 +
    x.c2 * y.c1 + x.c2 * y.c3 + x.c3 * y.c1 := rfl
@[simp] lemma mul_c3 (x y : HurwitzMod m) : (x * y).c3 =
    x.c0 * y.c3 + 2 * x.c1 * y.c2 + x.c1 * y.c3 - 2 * x.c2 * y.c1 -
    x.c2 * y.c3 + x.c3 * y.c0 - x.c3 * y.c1 + x.c3 * y.c2 + x.c3 * y.c3 := rfl

instance : Ring (HurwitzMod m) :=
  { Ring.ofMinimalAxioms
      (fun _ _ _ => by apply ext <;> simp <;> ring)
      (fun _ => by apply ext <;> simp)
      (fun _ => by apply ext <;> simp)
      (fun _ _ _ => by apply ext <;> simp <;> ring)
      (fun _ => by apply ext <;> simp)
      (fun _ => by apply ext <;> simp)
      (fun _ _ _ => by apply ext <;> simp <;> ring)
      (fun _ _ _ => by apply ext <;> simp <;> ring) with
    sub := (· - ·)
    sub_eq_add_neg := fun _ _ => by apply ext <;> simp [sub_eq_add_neg] }

/-- Equivalence between `HurwitzMod m` and `(ZMod m)^4`. -/
def equivProd (m : ℕ) : HurwitzMod m ≃ ZMod m × ZMod m × ZMod m × ZMod m where
  toFun x := (x.c0, x.c1, x.c2, x.c3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero m] : Fintype (HurwitzMod m) :=
  Fintype.ofEquiv _ (equivProd m).symm

/-- Scalar multiplication by `ZMod m` on `HurwitzMod m`. -/
def smulZ (s : ZMod m) (x : HurwitzMod m) : HurwitzMod m :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3⟩

/-- Embed `ZMod m` as scalars in `HurwitzMod m`. -/
def ofScalar (s : ZMod m) : HurwitzMod m := ⟨s, 0, 0, 0⟩

lemma ofScalar_mul (s : ZMod m) (x : HurwitzMod m) : ofScalar s * x = smulZ s x := by
  apply HurwitzMod.ext <;> simp [ofScalar, smulZ]

lemma mul_ofScalar (x : HurwitzMod m) (s : ZMod m) : x * ofScalar s = smulZ s x := by
  apply HurwitzMod.ext <;> simp [ofScalar, smulZ] <;> ring

/-- Conjugation on `HurwitzMod m`. -/
def conj (x : HurwitzMod m) : HurwitzMod m :=
  ⟨x.c0 + x.c3, -x.c1, -x.c2, -x.c3⟩

/-- Reduced norm on `HurwitzMod m`. -/
def norm (x : HurwitzMod m) : ZMod m :=
  x.c0 ^ 2 + x.c1 ^ 2 + x.c2 ^ 2 + x.c3 ^ 2 + (x.c0 + x.c1 + x.c2) * x.c3

lemma mul_conj (x : HurwitzMod m) : x * conj x = ofScalar x.norm := by
  apply HurwitzMod.ext <;> simp [conj, norm, ofScalar] <;> ring

lemma conj_mul_self (x : HurwitzMod m) : conj x * x = ofScalar x.norm := by
  apply HurwitzMod.ext <;> simp [conj, norm, ofScalar] <;> ring

lemma norm_mul (x y : HurwitzMod m) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_c0, mul_c1, mul_c2, mul_c3]; ring

lemma norm_one : (1 : HurwitzMod m).norm = 1 := by simp [norm]

/-- Reduction homomorphism `Hurwitz →+* HurwitzMod m`. -/
def ofHurwitz (m : ℕ) : Hurwitz →+* HurwitzMod m where
  toFun x := ⟨x.c0, x.c1, x.c2, x.c3⟩
  map_one' := by apply HurwitzMod.ext <;> simp
  map_mul' x y := by apply HurwitzMod.ext <;> simp
  map_zero' := by apply HurwitzMod.ext <;> simp
  map_add' x y := by apply HurwitzMod.ext <;> simp

lemma ofHurwitz_norm (m : ℕ) (x : Hurwitz) : (ofHurwitz m x).norm = (x.norm : ZMod m) := by
  simp [ofHurwitz, norm, Hurwitz.norm]

lemma ofHurwitz_conj (m : ℕ) (x : Hurwitz) : (ofHurwitz m x).conj = ofHurwitz m x.conj := by
  apply HurwitzMod.ext <;> simp [ofHurwitz, conj, Hurwitz.conj]

/-- Computable ring homomorphism `ZMod 8 →+* ZMod 4`. -/
def zmod8to4 : ZMod 8 →+* ZMod 4 where
  toFun z := (z.val : ZMod 4)
  map_one' := by decide
  map_mul' a b := by revert a b; decide
  map_zero' := by decide
  map_add' a b := by revert a b; decide

/-- Computable ring homomorphism `ZMod 4 →+* ZMod 2`. -/
def zmod4to2 : ZMod 4 →+* ZMod 2 where
  toFun z := (z.val : ZMod 2)
  map_one' := by decide
  map_mul' a b := by revert a b; decide
  map_zero' := by decide
  map_add' a b := by revert a b; decide

lemma zmod8to4_intCast (k : ℤ) : zmod8to4 (k : ZMod 8) = (k : ZMod 4) := by
  have h : (k : ZMod 8) = ((k % 8).toNat : ZMod 8) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ZMod.intCast_eq_intCast_iff]
    exact (Int.mod_modEq k 8).symm
  rw [h]
  change (((((k % 8).toNat : ZMod 8).val : ℕ) : ZMod 4)) = (k : ZMod 4)
  rw [ZMod.val_natCast_of_lt (by omega), ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
    ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  exact ⟨2 * (k / 8), by omega⟩

/-- Reduction `HurwitzMod 8 →+* HurwitzMod 4`. -/
def proj8to4 : HurwitzMod 8 →+* HurwitzMod 4 where
  toFun x := ⟨zmod8to4 x.c0, zmod8to4 x.c1, zmod8to4 x.c2, zmod8to4 x.c3⟩
  map_one' := by apply HurwitzMod.ext <;> simp [zmod8to4]
  map_mul' x y := by apply HurwitzMod.ext <;> simp [map_sub, map_add, map_mul, map_ofNat]
  map_zero' := by apply HurwitzMod.ext <;> simp
  map_add' x y := by apply HurwitzMod.ext <;> simp

lemma proj8to4_ofHurwitz (x : Hurwitz) :
    proj8to4 (ofHurwitz 8 x) = ofHurwitz 4 x := by
  apply HurwitzMod.ext <;> simp [proj8to4, ofHurwitz]

lemma proj8to4_norm (x : HurwitzMod 8) :
    (proj8to4 x).norm = zmod8to4 x.norm := by
  simp [proj8to4, norm, map_add, map_mul, map_pow]

/-- Reduction `HurwitzMod 4 →+* HurwitzMod 2`. -/
def proj4to2 : HurwitzMod 4 →+* HurwitzMod 2 where
  toFun x := ⟨zmod4to2 x.c0, zmod4to2 x.c1, zmod4to2 x.c2, zmod4to2 x.c3⟩
  map_one' := by apply HurwitzMod.ext <;> simp [zmod4to2]
  map_mul' x y := by apply HurwitzMod.ext <;> simp [map_sub, map_add, map_mul, map_ofNat]
  map_zero' := by apply HurwitzMod.ext <;> simp
  map_add' x y := by apply HurwitzMod.ext <;> simp

lemma proj4to2_norm (x : HurwitzMod 4) :
    (proj4to2 x).norm = zmod4to2 x.norm := by
  simp [proj4to2, norm, map_add, map_mul, map_pow]

/-- Odd-norm predicate on `HurwitzMod 4` (equivalent to being a unit). -/
def IsOddNorm4 (x : HurwitzMod 4) : Prop := x.norm.val % 2 = 1

instance : DecidablePred IsOddNorm4 := fun x => inferInstanceAs (Decidable (x.norm.val % 2 = 1))

/-- Odd-norm predicate on `HurwitzMod 8` (equivalent to being a unit). -/
def IsOddNorm8 (x : HurwitzMod 8) : Prop := x.norm.val % 2 = 1

instance : DecidablePred IsOddNorm8 := fun x => inferInstanceAs (Decidable (x.norm.val % 2 = 1))

lemma isOddNorm8_iff_proj (x : HurwitzMod 8) :
    IsOddNorm8 x ↔ IsOddNorm4 (proj8to4 x) := by
  simp only [IsOddNorm8, IsOddNorm4, proj8to4_norm]
  generalize x.norm = z
  revert z; decide

lemma isOddNorm4_mul {x y : HurwitzMod 4} (hx : IsOddNorm4 x) (hy : IsOddNorm4 y) :
    IsOddNorm4 (x * y) := by
  simp only [IsOddNorm4, norm_mul] at *
  generalize x.norm = a at hx ⊢
  generalize y.norm = b at hy ⊢
  revert a b hx hy; decide

lemma isOddNorm8_mul {x y : HurwitzMod 8} (hx : IsOddNorm8 x) (hy : IsOddNorm8 y) :
    IsOddNorm8 (x * y) := by
  simp only [IsOddNorm8, norm_mul] at *
  generalize x.norm = a at hx ⊢
  generalize y.norm = b at hy ⊢
  revert a b hx hy; decide

/-- Explicit inverse on `(HurwitzMod 4)^×`: since `n^2 = 1` for odd `n` mod 4, `x⁻¹ = n * conj x`. -/
def invMod4 (x : HurwitzMod 4) : HurwitzMod 4 := smulZ x.norm x.conj

/-- Explicit inverse on `(HurwitzMod 8)^×`: since `n^2 = 1` for odd `n` mod 8, `x⁻¹ = n * conj x`. -/
def invMod8 (x : HurwitzMod 8) : HurwitzMod 8 := smulZ x.norm x.conj

private lemma sq_eq_one_mod4 {a : ZMod 4} (ha : a.val % 2 = 1) : a * a = 1 := by
  revert a ha; decide

private lemma sq_eq_one_mod8 {a : ZMod 8} (ha : a.val % 2 = 1) : a * a = 1 := by
  revert a ha; decide

lemma mul_invMod4 {x : HurwitzMod 4} (hx : IsOddNorm4 x) : x * invMod4 x = 1 := by
  rw [invMod4, ← mul_ofScalar, ← mul_assoc, mul_conj, ofScalar_mul]
  apply HurwitzMod.ext <;> simp [ofScalar, smulZ, sq_eq_one_mod4 hx]

lemma invMod4_mul {x : HurwitzMod 4} (hx : IsOddNorm4 x) : invMod4 x * x = 1 := by
  rw [invMod4, ← ofScalar_mul, mul_assoc, conj_mul_self, ofScalar_mul]
  apply HurwitzMod.ext <;> simp [ofScalar, smulZ, sq_eq_one_mod4 hx]

lemma mul_invMod8 {x : HurwitzMod 8} (hx : IsOddNorm8 x) : x * invMod8 x = 1 := by
  rw [invMod8, ← mul_ofScalar, ← mul_assoc, mul_conj, ofScalar_mul]
  apply HurwitzMod.ext <;> simp [ofScalar, smulZ, sq_eq_one_mod8 hx]

lemma invMod8_mul {x : HurwitzMod 8} (hx : IsOddNorm8 x) : invMod8 x * x = 1 := by
  rw [invMod8, ← ofScalar_mul, mul_assoc, conj_mul_self, ofScalar_mul]
  apply HurwitzMod.ext <;> simp [ofScalar, smulZ, sq_eq_one_mod8 hx]

lemma isOddNorm4_invMod4 {x : HurwitzMod 4} (hx : IsOddNorm4 x) : IsOddNorm4 (invMod4 x) := by
  have h : (x * invMod4 x).norm = 1 := by rw [mul_invMod4 hx, norm_one]
  rw [norm_mul] at h
  simp only [IsOddNorm4] at hx ⊢
  generalize x.norm = a at hx h
  generalize (invMod4 x).norm = b at h ⊢
  revert a b hx h; decide

lemma isOddNorm8_invMod8 {x : HurwitzMod 8} (hx : IsOddNorm8 x) : IsOddNorm8 (invMod8 x) := by
  have h : (x * invMod8 x).norm = 1 := by rw [mul_invMod8 hx, norm_one]
  rw [norm_mul] at h
  simp only [IsOddNorm8] at hx ⊢
  generalize x.norm = a at hx h
  generalize (invMod8 x).norm = b at h ⊢
  revert a b hx h; decide

lemma proj8to4_invMod8 (x : HurwitzMod 8) : proj8to4 (invMod8 x) = invMod4 (proj8to4 x) := by
  have hn : zmod8to4 x.norm = (proj8to4 x).norm := (proj8to4_norm x).symm
  apply HurwitzMod.ext
  · change zmod8to4 (x.norm * (x.c0 + x.c3)) = (proj8to4 x).norm * (zmod8to4 x.c0 + zmod8to4 x.c3)
    rw [map_mul, map_add, hn]
  · change zmod8to4 (x.norm * -x.c1) = (proj8to4 x).norm * -zmod8to4 x.c1
    rw [map_mul, map_neg, hn]
  · change zmod8to4 (x.norm * -x.c2) = (proj8to4 x).norm * -zmod8to4 x.c2
    rw [map_mul, map_neg, hn]
  · change zmod8to4 (x.norm * -x.c3) = (proj8to4 x).norm * -zmod8to4 x.c3
    rw [map_mul, map_neg, hn]

lemma invMod4_mul_eq {x y : HurwitzMod 4} (hx : IsOddNorm4 x) (hy : IsOddNorm4 y) :
    invMod4 (x * y) = invMod4 y * invMod4 x := by
  have h1 : (invMod4 (x * y)) * (x * y) = (invMod4 y * invMod4 x) * (x * y) := by
    rw [invMod4_mul (isOddNorm4_mul hx hy)]
    calc (1 : HurwitzMod 4) = invMod4 y * y := (invMod4_mul hy).symm
      _ = invMod4 y * (1 * y) := by rw [one_mul]
      _ = invMod4 y * ((invMod4 x * x) * y) := by rw [invMod4_mul hx]
      _ = (invMod4 y * invMod4 x) * (x * y) := by simp [mul_assoc]
  have h2 := congrArg (· * invMod4 (x * y)) h1
  simp only [mul_assoc, mul_invMod4 (isOddNorm4_mul hx hy), mul_one] at h2
  exact h2

lemma invMod8_mul_eq {x y : HurwitzMod 8} (hx : IsOddNorm8 x) (hy : IsOddNorm8 y) :
    invMod8 (x * y) = invMod8 y * invMod8 x := by
  have h1 : (invMod8 (x * y)) * (x * y) = (invMod8 y * invMod8 x) * (x * y) := by
    rw [invMod8_mul (isOddNorm8_mul hx hy)]
    calc (1 : HurwitzMod 8) = invMod8 y * y := (invMod8_mul hy).symm
      _ = invMod8 y * (1 * y) := by rw [one_mul]
      _ = invMod8 y * ((invMod8 x * x) * y) := by rw [invMod8_mul hx]
      _ = (invMod8 y * invMod8 x) * (x * y) := by simp [mul_assoc]
  have h2 := congrArg (· * invMod8 (x * y)) h1
  simp only [mul_assoc, mul_invMod8 (isOddNorm8_mul hx hy), mul_one] at h2
  exact h2

/-- The 192 units of `HurwitzMod 4`. -/
def units4Finset : Finset (HurwitzMod 4) :=
  Finset.univ.filter IsOddNorm4

lemma card_units4Finset : units4Finset.card = 192 := by
  have hmap : ∀ x : HurwitzMod 4, IsOddNorm4 x ↔ (proj4to2 x).norm = 1 := by
    intro x
    rw [IsOddNorm4, proj4to2_norm]
    generalize x.norm = z
    revert z; decide
  have heq : units4Finset = Finset.univ.filter (fun x : HurwitzMod 4 => (proj4to2 x).norm = 1) := by
    ext x; simp only [units4Finset, Finset.mem_filter, Finset.mem_univ, true_and, hmap]
  rw [heq]
  let f : HurwitzMod 4 → HurwitzMod 2 := proj4to2
  rw [Finset.card_eq_sum_card_fiberwise (f := f)
    (t := Finset.univ.filter (fun y : HurwitzMod 2 => y.norm = 1))
    (by intro x hx; simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f] using hx)]
  have hfib : ∀ y ∈ Finset.univ.filter (fun y : HurwitzMod 2 => y.norm = 1),
      (Finset.filter (fun x => f x = y)
        (Finset.univ.filter (fun x : HurwitzMod 4 => (proj4to2 x).norm = 1))).card = 16 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hset : Finset.filter (fun x => f x = y)
        (Finset.univ.filter (fun x : HurwitzMod 4 => (proj4to2 x).norm = 1)) =
        Finset.univ.filter (fun x : HurwitzMod 4 => proj4to2 x = y) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hy, h⟩⟩
    rw [hset]
    let lift (t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) : HurwitzMod 4 :=
      ⟨(y.c0.val : ZMod 4) + 2 * (t.1.val : ZMod 4),
       (y.c1.val : ZMod 4) + 2 * (t.2.1.val : ZMod 4),
       (y.c2.val : ZMod 4) + 2 * (t.2.2.1.val : ZMod 4),
       (y.c3.val : ZMod 4) + 2 * (t.2.2.2.val : ZMod 4)⟩
    let toBit (z : ZMod 4) : ZMod 2 := ((z.val / 2 : ℕ) : ZMod 2)
    have hcard : (Finset.univ.filter (fun x : HurwitzMod 4 => proj4to2 x = y)).card =
        (Finset.univ : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).card := by
      refine Finset.card_bij
        (fun (x : HurwitzMod 4) _ => (toBit x.c0, toBit x.c1, toBit x.c2, toBit x.c3)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 hx1 x2 hx2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        have h12 : proj4to2 x1 = proj4to2 x2 := hx1.trans hx2.symm
        have e0 := congrArg HurwitzMod.c0 h12
        have e1 := congrArg HurwitzMod.c1 h12
        have e2 := congrArg HurwitzMod.c2 h12
        have e3 := congrArg HurwitzMod.c3 h12
        simp only [proj4to2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at e0 e1 e2 e3
        have p0 := congrArg Prod.fst h
        have p1 := congrArg (fun t => t.2.1) h
        have p2 := congrArg (fun t => t.2.2.1) h
        have p3 := congrArg (fun t => t.2.2.2) h
        have eq_z4 : ∀ a b : ZMod 4, zmod4to2 a = zmod4to2 b → toBit a = toBit b → a = b := by
          decide
        apply HurwitzMod.ext
        · exact eq_z4 x1.c0 x2.c0 e0 p0
        · exact eq_z4 x1.c1 x2.c1 e1 p1
        · exact eq_z4 x1.c2 x2.c2 e2 p2
        · exact eq_z4 x1.c3 x2.c3 e3 p3
      · intro t _
        refine ⟨lift t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have cast_lift : ∀ u v : ZMod 2,
              zmod4to2 ((u.val : ZMod 4) + 2 * (v.val : ZMod 4)) = u := by decide
          apply HurwitzMod.ext <;> exact cast_lift _ _
        · have div_lift : ∀ u v : ZMod 2,
              toBit ((u.val : ZMod 4) + 2 * (v.val : ZMod 4)) = v := by decide
          exact Prod.ext (div_lift y.c0 t.1)
            (Prod.ext (div_lift y.c1 t.2.1)
              (Prod.ext (div_lift y.c2 t.2.2.1) (div_lift y.c3 t.2.2.2)))
    rw [hcard]; decide
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have h12 : (Finset.univ.filter (fun x : HurwitzMod 2 => x.norm = 1)).card = 12 := by decide
  rw [h12]

/-- Reduction of the 24 Hurwitz units mod 4 is injective. -/
lemma ofHurwitz4_injOn_units :
    Set.InjOn (ofHurwitz 4) (Hurwitz.unitsFinset : Set Hurwitz) := by
  intro x hx y hy hxy
  have h : ∀ u ∈ Hurwitz.unitsList, ∀ v ∈ Hurwitz.unitsList,
      ofHurwitz 4 u = ofHurwitz 4 v → u = v := by decide
  exact h x hx y hy hxy

end HurwitzMod

end Conjectures.MathEncyclopedia.TunnellConverseOdd
