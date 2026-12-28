import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMTwist

/- The root number on both twists. At weight two the multiplier in the
   Fricke transformation is the negative of the root number. The formulas
   here hold for all odd m, including m = 1. -/

open Conjectures.MathEncyclopedia.TunnellConverseOdd
open UpperHalfPlane

noncomputable section
namespace TunnellParity

def sign (n : ℕ) : ℂ :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1

private lemma coprime_two {m : ℕ} (ho : Odd m) : Nat.Coprime 2 m := by
  have hm := Nat.odd_iff.mp ho
  exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)

lemma odd_sign {m : ℕ} (ho : Odd m) :
    (jacobiSym (-(32 : ℕ) : ℤ) m : ℂ) = sign m := by
  have hm := Nat.odd_iff.mp ho
  rw [show (-(32 : ℕ) : ℤ) = -2 * (4 : ℤ)^2 by norm_num, jacobiSym.mul_left,
    jacobiSym.at_neg_two ho, jacobiSym.pow_left, jacobiSym.at_four ho,
    ZMod.χ₈'_nat_eq_if_mod_eight]
  have hr : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases hr with h | h | h | h <;> norm_num [sign, hm, h]

lemma even_sign {m : ℕ} (ho : Odd m) :
    (jacobiSym (-(64 : ℕ) : ℤ) m : ℂ) = sign (2*m) := by
  have hm := Nat.odd_iff.mp ho
  rw [show (-(64 : ℕ) : ℤ) = -1 * (4 : ℤ)^3 by norm_num, jacobiSym.mul_left,
    jacobiSym.at_neg_one ho, jacobiSym.pow_left, jacobiSym.at_four ho,
    ZMod.χ₄_nat_eq_if_mod_four]
  have hr : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases hr with h | h
  · have he : 2 * m % 8 = 2 := by omega
    norm_num [sign, hm, h, he]
  · have he : 2 * m % 8 = 6 := by omega
    norm_num [sign, hm, h, he]

theorem odd_fricke {m : ℕ} [NeZero m] (ho : Odd m) (τ : ℍ) :
    fCongruentOdd m (UpperHalfPlane.ofComplex (-1 / (((32 * m^2 : ℕ) : ℂ) * (τ : ℂ)))) =
      -(sign m) * (((32 * m^2 : ℕ) : ℂ) * (τ : ℂ)^2) * fCongruentOdd m τ := by
  have h := twistCuspForm_fricke (N := 32) (m := m) ((coprime_two ho).pow_left 5) fCM (-1)
    (fun z => by simpa [neg_mul] using fCM_fricke z) τ
  rw [odd_sign ho, mul_neg_one] at h
  exact h

theorem even_fricke {m : ℕ} [NeZero m] (ho : Odd m) (τ : ℍ) :
    fCongruentEven m (UpperHalfPlane.ofComplex (-1 / (((64 * m^2 : ℕ) : ℂ) * (τ : ℂ)))) =
      -(sign (2*m)) * (((64 * m^2 : ℕ) : ℂ) * (τ : ℂ)^2) * fCongruentEven m τ := by
  have h := twistCuspForm_fricke (N := 64) (m := m) ((coprime_two ho).pow_left 6) fCM2 (-1)
    (fun z => by simpa [neg_mul] using fCM2_fricke z) τ
  rw [even_sign ho, mul_neg_one] at h
  exact h

end TunnellParity
end

#print axioms TunnellParity.odd_fricke
#print axioms TunnellParity.even_fricke
