import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralPositivity
import standalone.SignCount

/- Quantitative separation between zero and a positive central value.
   The two signs are independent as soon as the odd part is greater than one.
   No external theorem on the rank of an elliptic curve is used. -/

namespace TunnellValues
open Conjectures.MathEncyclopedia.TunnellConverseOdd TunnellPrime

private theorem not_square {p : ℕ} (hs : Squarefree p) (hne : p ≠ 1) (y : ℤ) :
    (p:ℤ) ≠ y^2 := by
  intro h
  have e : p = y.natAbs * y.natAbs := by
    simpa only [sq, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h
  have hy : y.natAbs = 1 := Nat.isUnit_iff.mp (hs _ (by rw [e]))
  exact hne (by rw [e,hy,one_mul])

private theorem count_factor {p d t : ℕ} {g : ℤ} (hs : Squarefree p) (ho : Odd p)
    (hd : d = 2 ∨ d = 4) (ht : t = 8 ∨ t = 32)
    (hg : g = 2 ∨ g = 4 ∧ p ≠ 1) :
    g ∣ ((reps p d t).ncard : ℤ) := by
  have hf := reps_finite p (show 0 < d by omega) (show 0 < t by omega)
  let Y := {q | q ∈ reps p d t ∧ 0 < q.2.1}
  have nz : ∀ q ∈ reps p d t, q.2.1 ≠ 0 := by
    rintro ⟨x,y,z⟩ he (h : y = 0)
    subst y
    obtain ⟨k,hk⟩ := ho
    rcases hd with rfl | rfl <;> rcases ht with rfl | rfl <;>
      norm_num [reps] at he <;> omega
  have ey : (reps p d t).ncard = 2 * Y.ncard := by
    refine double_sign hf (fun q => q.2.1) (fun q => (q.1,-q.2.1,q.2.2))
      ?_ ?_ (fun _ => rfl) nz
    · intro q
      simp
    · intro q h
      simpa only [reps,Set.mem_ofPred_eq,neg_sq] using h
  rw [ey]
  rcases hg with rfl | ⟨rfl,hp⟩
  · exact ⟨(Y.ncard:ℤ),by simp only [Nat.cast_mul,Nat.cast_ofNat]⟩
  let f := fun q : ℤ × ℤ × ℤ => if q.1 = 0 then q.2.2 else q.1
  have hn : ∀ q ∈ Y, f q ≠ 0 := by
    rintro ⟨x,y,z⟩ ⟨he,_⟩
    by_cases hx : x = 0
    · subst x
      have hz : z ≠ 0 := by
        rintro rfl
        exact not_square hs hp y (by simpa [reps] using he)
      simpa [f] using hz
    · simp [f,hx]
  have hy : Y.Finite := hf.subset (fun _ h => h.1)
  have e := double_sign hy f (fun q => (-q.1,q.2.1,-q.2.2))
    (by intro q; simp)
    (by intro q h; simpa only [Y,reps,Set.mem_ofPred_eq,neg_sq] using h)
    (by intro q; by_cases h : q.1 = 0 <;> simp [f,h]) hn
  rw [e]
  push_cast
  exact ⟨({q | q ∈ Y ∧ 0 < f q}.ncard:ℤ),by ring⟩

private def unitSize (n : ℕ) : ℤ := if n ≤ 2 then 2 else 4

private theorem diff_odd {n : ℕ} (hs : Squarefree n) (ho : Odd n) :
    unitSize n ∣ tunnellOddDiff n := by
  have he (t : ℕ) : tunnellOddSet n (t:ℤ) = reps n 2 t := by
    ext ⟨x,y,z⟩
    simp [tunnellOddSet,reps]
  have h := he 32
  have k := he 8
  norm_num at h k
  have hg : unitSize n = 2 ∨ unitSize n = 4 ∧ n ≠ 1 := by
    unfold unitSize
    split <;> omega
  rw [tunnellOddDiff,h,k]
  exact dvd_sub (dvd_mul_of_dvd_right (count_factor hs ho (.inl rfl) (.inr rfl) hg) 2)
    (count_factor hs ho (.inl rfl) (.inl rfl) hg)

private theorem diff_even {n : ℕ} (hs : Squarefree n) (he : Even n) :
    unitSize n ∣ tunnellEvenDiff n := by
  obtain ⟨p,rfl,hs',ho⟩ := squarefree_even_factor hs he
  have eq (t : ℕ) : tunnellEvenSet (2*p) (2*(t:ℤ)) = reps p 4 t := by
    ext ⟨x,y,z⟩
    change (((2*p : ℕ) : ℤ) = 8*x^2 + 2*y^2 + 2*(t:ℤ)*z^2) ↔
      ((p:ℤ) = ((4:ℕ):ℤ)*x^2 + y^2 + (t:ℤ)*z^2)
    push_cast
    constructor <;> intro h <;> linarith
  have h := eq 32
  have k := eq 8
  norm_num at h k
  have hg : unitSize (2*p) = 2 ∨ unitSize (2*p) = 4 ∧ p ≠ 1 := by
    unfold unitSize
    split <;> omega
  rw [tunnellEvenDiff,h,k]
  exact dvd_sub (dvd_mul_of_dvd_right (count_factor hs' ho (.inr rfl) (.inr rfl) hg) 2)
    (count_factor hs' ho (.inr rfl) (.inl rfl) hg)

/-- The minimum positive scale allowed by the two sign symmetries. -/
def weight (n : ℕ) : ℕ :=
  if Odd n then (if n ≤ 2 then 1 else 4) else (if n ≤ 2 then 2 else 8)

theorem discrete_square {n : ℕ} (hs : Squarefree n) :
    ∃ k : ℤ, tunnellSquare n = (weight n : ℝ) * (k:ℝ)^2 := by
  by_cases h : Odd n
  · obtain ⟨k,hk⟩ := diff_odd hs h
    refine ⟨k,?_⟩
    simp only [tunnellSquare,weight,ite_eq_left h,hk,unitSize]
    split <;> push_cast <;> ring
  · have he : Even n := not_not.mp (mt Nat.not_even_iff_odd.mp h)
    obtain ⟨k,hk⟩ := diff_even hs he
    refine ⟨k,?_⟩
    simp only [tunnellSquare,weight,ite_eq_right h,hk,unitSize]
    split <;> push_cast <;> ring

variable {n : ℕ} {L L₁ : ℂ → ℂ}

theorem central_discrete (hs : Squarefree n) (hL : CurveAnalytic (congruentCurve n) L)
    (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    ∃ k : ℤ, Real.sqrt n * (L 1).re = (weight n : ℝ) * (k:ℝ)^2 * (L₁ 1).re := by
  obtain ⟨k,hk⟩ := discrete_square hs
  refine ⟨k,?_⟩
  have h := congrArg Complex.re (hL.central_value hs h₁)
  simpa only [hk,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

theorem below_gap_iff_counts (hs : Squarefree n) (hL : CurveAnalytic (congruentCurve n) L)
    (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    Real.sqrt n * (L 1).re < (weight n : ℝ) * (L₁ 1).re ↔ TunnellCounts n := by
  have hw : (0:ℝ) < weight n := by unfold weight; split <;> split <;> norm_num
  have ha : 0 < (L₁ 1).re := by
    have hn : L₁ 1 ≠ 0 := fun h => centralZero_one_impossible ((centralZero_iff h₁).mpr h)
    rw [h₁.value_one,Complex.ofReal_re]
    exact norm_pos_iff.mpr hn
  constructor
  · intro h
    by_contra hc
    have hp := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)))
      ((hL.positive_iff hs).mpr hc)
    obtain ⟨k,hk⟩ := central_discrete hs hL h₁
    have hn : k ≠ 0 := by
      rintro rfl
      simp [hk] at hp
    have hsq : (1:ℤ) ≤ k^2 := by
      have hpos : 0 < k^2 := sq_pos_of_ne_zero hn
      omega
    have hreal : (1:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hsq
    rw [hk] at h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hw.le hreal) ha.le)) h
  · intro hc
    have hz := (centralZero_iff hL).mp ((counts_iff_centralZero hs).mp hc)
    rw [hz,Complex.zero_re,mul_zero]
    exact mul_pos hw ha

end TunnellValues

#print axioms TunnellValues.discrete_square
#print axioms TunnellValues.central_discrete
#print axioms TunnellValues.below_gap_iff_counts
