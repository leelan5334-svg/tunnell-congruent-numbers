import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMPositive
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CountsCentral

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The complete analytic criterion in both directions for squarefree n.
The period is proved nonzero by using n = 2, where the completed
L-value is an integral of a positive real function.
-/

open Complex Matrix ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

namespace Farey

lemma CuspPrimitive.period_ne_zero {P : ℂ → ℂ} (hP : CuspPrimitive fCM P)
    (hp : Function.Periodic P 1) : μ (oddLimit P) 3 ≠ 0 := by
  have ht : IsTunnellN (2*1) := ⟨by simpa using Nat.prime_two.squarefree,by decide⟩
  let _ : Fact (IsTunnellN (2*1)) := ⟨ht⟩
  have hm : OrderMatches .Rs2 (2*1) := rfl
  have h := hP.completed_trace hp (fCongruentEven 1)
    (cmAverage_even squarefree_one odd_one) hm (by decide)
  intro hz
  rw [hz,mul_zero,neg_zero] at h
  exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (discGauss_ne_zero _) I_ne_zero))
    completed_even_one_ne_zero h

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

lemma L_one_zero_iff_completed (f : CuspForm Γ 2) :
    ModularForm.L (by norm_num : (0:ℤ) < 2) f 1 = 0 ↔
      ModularForm.Λ (by norm_num : (0:ℤ) < 2) f 1 = 0 := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero,Complex.Gammaℂ_one]
  have hn : (2:ℂ) / (1 / (Real.pi:ℂ)) ≠ 0 :=
    div_ne_zero two_ne_zero (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact mul_eq_zero.trans (or_iff_left hn)

theorem counts_of_L_one_zero {n : ℕ} [hn : Fact (IsTunnellN n)] (h : n ≠ 1)
    (f : CuspForm Γ 2) (hf : ∀ τ : ℍ, cmAverage n τ = discGauss n * f τ)
    (hz : ModularForm.L (by norm_num : (0:ℤ) < 2) f 1 = 0) : TunnellCounts n := by
  obtain ⟨P,hP,hp⟩ := cmPrimitive_exists
  obtain ⟨k,hm⟩ := gross_order_exists hn.out
  have he := hP.completed_trace hp f hf hm h
  rw [(L_one_zero_iff_completed f).mp hz,mul_zero,eq_comm,neg_eq_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right (hP.period_ne_zero hp)
  apply (grossZero_iff_counts hm).mp
  rw [GrossZero,← sub_eq_zero]
  exact_mod_cast hz'

end Farey

theorem centralZero_one_impossible : ¬ HasCentralZero 1 := by
  rw [centralZero_iff_odd squarefree_one odd_one,Farey.L_one_zero_iff_completed]
  exact completed_odd_one_ne_zero

theorem centralZero_two_impossible : ¬ HasCentralZero 2 := by
  have h := centralZero_iff_even squarefree_one odd_one
  rw [Farey.L_one_zero_iff_completed] at h
  exact fun hz => completed_even_one_ne_zero (h.mp hz)

theorem counts_of_centralZero {n : ℕ} (hs : Squarefree n) (hz : HasCentralZero n) :
    TunnellCounts n := by
  have hne : n ≠ 1 := fun h => centralZero_one_impossible (h ▸ hz)
  rcases squarefree_mod_eight hs with h|h
  · let _ : Fact (IsTunnellN n) := ⟨h⟩
    by_cases he : Even n
    · obtain ⟨m,rfl,hs',ho⟩ := squarefree_even_factor hs he
      let _ : NeZero m := ⟨hs'.ne_zero⟩
      exact Farey.counts_of_L_one_zero hne _ (Farey.cmAverage_even hs' ho)
        ((centralZero_iff_even hs' ho).mp hz)
    · let _ : NeZero n := ⟨hs.ne_zero⟩
      have ho := Nat.not_even_iff_odd.mp he
      exact Farey.counts_of_L_one_zero hne _ (Farey.cmAverage_odd ho)
        ((centralZero_iff_odd hs ho).mp hz)
  · exact tunnellCounts_automatic h

theorem counts_iff_centralZero {n : ℕ} (hs : Squarefree n) :
    TunnellCounts n ↔ HasCentralZero n :=
  ⟨countsCentral n hs, counts_of_centralZero hs⟩

theorem counts_iff_positive_order {n : ℕ} (hs : Squarefree n)
    {L : ℂ → ℂ} (hL : CurveAnalytic (congruentCurve n) L) :
    TunnellCounts n ↔ (1 : ℕ∞) ≤ analyticOrderAt L 1 :=
  (counts_iff_centralZero hs).trans ((centralZero_iff hL).trans (one_le_analyticOrderAt_iff hL).symm)

end Conjectures.MathEncyclopedia.TunnellConverseOdd
