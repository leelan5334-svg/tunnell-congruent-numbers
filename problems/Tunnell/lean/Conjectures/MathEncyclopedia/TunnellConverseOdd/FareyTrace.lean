import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyInverse
import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyFiveThirteen
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossThirteen
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossReduction

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The two prime projections remove the same boundary constant. This argument
does not assume an analytic class number formula. Its arithmetic inputs are
the interval counts for the off-diagonal term at 1, 5 and 13.
-/

namespace Farey

def GridOne (k : OrderKind) (n : ℕ) : Prop :=
  (grossOffDiagonal k n 1 : ℚ) = average n (quadDisc n) W

def GridPrime (k : OrderKind) (n p : ℕ) : Prop :=
  (grossOffDiagonal k n p : ℚ) = average n (p*quadDisc n) W +
    (discChar n p : ℚ)*average n (quadDisc n) W

noncomputable def residual (k : OrderKind) (n : ℕ) [Fact (IsTunnellN n)] : ℚ :=
  2 * grossDiagonal k n 1 + (1-(discChar n 32 : ℚ))*average n (quadDisc n) bern

variable {k : OrderKind} {n p : ℕ} [hn : Fact (IsTunnellN n)]

lemma diagonal_prime (k : OrderKind) (n : ℕ) [Fact (IsTunnellN n)] (hp : p.Prime) :
    grossDiagonal k n p = grossDiagonal k n 1 * (1 + discChar n p) := by
  rw [grossDiagonal,grossDiagonal,rDivisor_at_prime n hp,rDivisor_at_one]
  push_cast
  ring

lemma GridOne.average_potential (h₁ : GridOne k n) :
    average n (quadDisc n) potential = 2 * grossTrace k n 1 - residual k n := by
  rw [show potential = (fun x => Wminus x - bern x + correction x) from rfl,
    average_add,average_sub,average_Wminus (dvd_refl _) (quadDisc_pos hn.out),
    average_correction,grossTrace,h₁,residual]
  ring

lemma GridPrime.average_potential (hp : p.Prime) (ho : Odd p)
    (h₁ : GridOne k n) (h : GridPrime k n p) :
    average n (p*quadDisc n) potential =
      2*grossTrace k n p - 2*(discChar n p : ℚ)*grossTrace k n 1 - residual k n := by
  rw [show potential = (fun x => Wminus x - bern x + correction x) from rfl,
    average_add,average_sub,average_Wminus (dvd_mul_left _ p) (Nat.mul_pos hp.pos (quadDisc_pos hn.out)),
    average_correction_prime hp ho,average_bern_lift hp.pos,grossTrace,grossTrace,h,h₁,
    diagonal_prime _ _ hp,residual]
  ring

theorem project_as_trace (hp : p.Prime) (ho : Odd p)
    (h₁ : GridOne k n) (h : GridPrime k n p) :
    average n (quadDisc n) (periodCandidate p) =
      2*(((p:ℚ)+1)*grossTrace k n 1 - grossTrace k n p) -
      ((p:ℚ)-discChar n p)*residual k n := by
  rw [periodCandidate,average_project hp ho potential_per,h₁.average_potential,
    h.average_potential hp ho h₁]
  ring

theorem residual_eq_zero (hm : OrderMatches k n)
    (h₁ : GridOne k n) (h₅ : GridPrime k n 5) (h₁₃ : GridPrime k n 13) :
    residual k n = 0 := by
  have h := project_as_trace (by decide) (by decide) h₁ h₅
  rw [five_eq_thirteen,project_as_trace (by decide) (by decide) h₁ h₁₃,grossTrace_thirteen hm] at h
  have hne : (8:ℚ) + discChar n 5 - discChar n 13 ≠ 0 := by
    have he : (8:ℤ) + discChar n 5 - discChar n 13 ≠ 0 := by
      have := discChar_values n 5
      have := discChar_values n 13
      omega
    exact_mod_cast he
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  norm_num only [Nat.cast_ofNat] at h
  linear_combination -h

theorem weighted_period (hm : OrderMatches k n)
    (h₁ : GridOne k n) (h₅ : GridPrime k n 5) (h₁₃ : GridPrime k n 13) :
    average n (quadDisc n) (periodCandidate 5) =
      2*(6*grossTrace k n 1 - grossTrace k n 5) := by
  rw [project_as_trace (by decide) (by decide) h₁ h₅,residual_eq_zero hm h₁ h₅ h₁₃]
  norm_num

theorem weighted_period_zero (hm : OrderMatches k n)
    (h₁ : GridOne k n) (h₅ : GridPrime k n 5) (h₁₃ : GridPrime k n 13)
    (hz : GrossZero k n) : average n (quadDisc n) (periodCandidate 5) = 0 := by
  rw [weighted_period hm h₁ h₅ h₁₃,hz,sub_self,mul_zero]

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
