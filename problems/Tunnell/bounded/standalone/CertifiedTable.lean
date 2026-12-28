import standalone.FiniteCriterion
import standalone.TableFactor
import standalone.TableChunks

/- A table row records a scale and one of the entries from the bounded proof.
   Every lookup is checked against the equation at the squarefree part.
   A negative result is a count mismatch, with no claim about nonexistence. -/

namespace TunnellTable
open TunnellFinite TunnellWitness

abbrev Row := ℕ × Entry

def yes : Row → Bool
  | (_, .triangle _ _ _) => true
  | _ => false

def readRow (n : ℕ) : Row → Option Sides
  | (_, .triangle u v _) => some (sides n u v)
  | _ => none

def rowOK (n : ℕ) (r : Row) : Bool :=
  factorOK n r.1 &&
    (yes r == pass (n / (r.1 * r.1))) &&
    (!yes r || check n r.2)

def answer (f : ℕ → Option Row) (n : ℕ) : Option Sides :=
  (f n).bind (readRow n)

theorem read_yes (n : ℕ) (r : Row) : (readRow n r).isSome = yes r := by
  rcases r with ⟨s,e⟩
  cases e <;> rfl

theorem read_correct {n : ℕ} {r : Row} (h : rowOK n r = true)
    {t : Sides} (ht : readRow n r = some t) : Correct n t := by
  rcases r with ⟨s,e⟩
  cases e with
  | triangle u v z =>
    have hc : check n (.triangle u v z) = true := by
      simpa only [yes,Bool.not_true,Bool.false_or] using (Bool.and_eq_true _ _ |>.mp h).2
    have he : sides n u v = t := Option.some.inj ht
    exact he ▸ check_triangle hc
  | squareFactor d => cases ht
  | mismatch => cases ht

theorem answer_yes (f : ℕ → Option Row) (n : ℕ) :
    (answer f n).isSome = (f n).any yes := by
  unfold answer
  cases f n with
  | none => rfl
  | some r => exact read_yes n r

def Result (n : ℕ) (value : Option Sides) : Prop :=
  ∃ s m : ℕ, 0 < s ∧ 0 < m ∧ m ≤ 10000 ∧ s*s*m = n ∧ Squarefree m ∧
    (value.isSome = true ↔ pass m = true) ∧
    ∀ t, value = some t → Correct n t

theorem result_of_verified {lo hi k : ℕ} {f : ℕ → Option Row}
    (h : Verified rowOK yes lo hi k f) {n : ℕ} (hl : lo ≤ n) (hu : n < hi) :
    Result n (answer f n) := by
  obtain ⟨r,hr,hv⟩ := h.1 n hl hu
  have h' := hv
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq] at h'
  obtain ⟨hs,hm,hb,he,hf⟩ := factor_sound h'.1.1
  refine ⟨_,_,hs,hm,hb,he,hf,?_,?_⟩
  · rw [answer_yes,hr]
    change yes r = true ↔ _
    rw [h'.1.2]
  · intro t ht
    rw [answer,hr,Option.bind_some] at ht
    exact read_correct hv ht

theorem total_of_verified {lo hi k : ℕ} {f : ℕ → Option Row}
    (h : Verified rowOK yes lo hi k f) :
    (∑ n ∈ Finset.Ico lo hi, (answer f n).isSome.toNat) = k := by
  simp only [answer_yes]
  exact h.2

/-- Dropping the squarefree condition from the raw test fails already at 24. -/
theorem reduction_matters :
    let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (24:ℤ) = 8*x^2 + 2*y^2 + t*z^2}
    T 64 = 0 ∧ T 16 = 8 ∧ pass 6 = true ∧ Correct 24 (6,8,10) := by
  have ha := digit_count 8 2 64 24 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb := digit_count 8 2 16 24 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨ha.symm.trans ?_,hb.symm.trans ?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [Correct]

end TunnellTable

#print axioms TunnellTable.result_of_verified
#print axioms TunnellTable.total_of_verified
#print axioms TunnellTable.reduction_matters
