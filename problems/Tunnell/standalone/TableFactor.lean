import Mathlib.Algebra.Squarefree.Basic

namespace TunnellTable

/-- Test all candidate square divisors with bases from 2 through k+1. -/
private def noSquares (m : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (m % ((k+2)*(k+2)) != 0) && noSquares m k

private theorem noSquares_sound {m k : ℕ} (h : noSquares m k = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ k+1 → ¬ d*d ∣ m := by
  induction k with
  | zero =>
    intro d hlo hhi
    omega
  | succ k ih =>
    rw [noSquares,Bool.and_eq_true] at h
    intro d hlo hhi hd
    by_cases heq : d = k+2
    · subst d
      exact (bne_iff_ne.mp h.1) (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 d hlo (by omega) hd

private theorem squarefree_of_test {m : ℕ} (hm : 0 < m) (hmax : m ≤ 10000)
    (h : noSquares m 99 = true) : Squarefree m := by
  intro d hd
  have hpos : 0 < d := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd hm)
  have hhi : d ≤ 100 := Nat.mul_self_le_mul_self_iff.mp
    (show d*d ≤ 100*100 from (Nat.le_of_dvd hm hd).trans hmax)
  have heq : d = 1 := by
    by_contra hne
    exact noSquares_sound h d (by omega) hhi hd
  rw [heq]
  exact isUnit_one

/-- Check a supplied square factor and its bounded squarefree remainder. -/
def factorOK (n s : ℕ) : Bool :=
  let m := n / (s*s)
  decide (0 < s ∧ 0 < m ∧ m ≤ 10000 ∧ s*s*m = n) && noSquares m 99

theorem factor_sound {n s : ℕ} (h : factorOK n s = true) :
    0 < s ∧ 0 < n / (s*s) ∧ n / (s*s) ≤ 10000 ∧ s*s*(n / (s*s)) = n ∧
      Squarefree (n / (s*s)) := by
  simp only [factorOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hm,hmax,hfac⟩,ht⟩ := h
  exact ⟨hs,hm,hmax,hfac,squarefree_of_test hm hmax ht⟩

end TunnellTable

#print axioms TunnellTable.factor_sound
