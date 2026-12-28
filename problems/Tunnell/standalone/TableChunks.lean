import Mathlib.Algebra.BigOperators.Intervals

/- A closed block is checked by list recursion. The proof translates the
   computed count into a sum over absolute indices. Adjacent blocks then
   combine without recomputing their rows. -/

namespace TunnellTable

variable {α : Type}

/-- Indexed starting at lo. Only lookups on the certified interval are specified. -/
def table (lo : ℕ) (rows : List α) (n : ℕ) : Option α := rows[n-lo]?

def join (mid : ℕ) (left right : ℕ → Option α) (n : ℕ) : Option α :=
  if n < mid then left n else right n

def Verified (valid : ℕ → α → Bool) (yes : α → Bool) (lo hi k : ℕ)
    (f : ℕ → Option α) : Prop :=
  (∀ n, lo ≤ n → n < hi → ∃ r, f n = some r ∧ valid n r = true) ∧
    (∑ n ∈ Finset.Ico lo hi, ((f n).any yes).toNat) = k

private def scan (valid : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | n, r :: rs => valid n r && scan valid (n+1) rs

private def tally (yes : α → Bool) : List α → ℕ
  | [] => 0
  | r :: rs => tally yes rs + (yes r).toNat

def checkBlock (valid : ℕ → α → Bool) (yes : α → Bool) (lo hi k : ℕ)
    (rows : List α) : Bool :=
  (lo + rows.length == hi) && (scan valid lo rows && (tally yes rows == k))

private theorem scan_spec (valid : ℕ → α → Bool) (lo : ℕ) (rows : List α)
    (h : scan valid lo rows = true) :
    ∀ n, lo ≤ n → n < lo + rows.length →
      ∃ r, table lo rows n = some r ∧ valid n r = true := by
  induction rows generalizing lo with
  | nil =>
    intro n hl hu
    rw [List.length_nil] at hu
    omega
  | cons r rs ih =>
    rw [scan,Bool.and_eq_true] at h
    intro n hl hu
    rw [List.length_cons] at hu
    by_cases he : n = lo
    · subst n
      exact ⟨r,by simp [table],h.1⟩
    obtain ⟨x,hx,hv⟩ := ih (lo+1) h.2 n (by omega) (by omega)
    refine ⟨x,?_,hv⟩
    rw [table,show n-lo = n-(lo+1)+1 by omega,List.getElem?_cons_succ]
    exact hx

private theorem tally_spec (yes : α → Bool) (rows : List α) :
    (∑ i ∈ Finset.range rows.length, (rows[i]?.any yes).toNat) = tally yes rows := by
  induction rows with
  | nil => simp [tally]
  | cons r rs ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp [ih,tally]

theorem checkedBlock (valid : ℕ → α → Bool) (yes : α → Bool) (lo hi k : ℕ)
    (rows : List α) (h : checkBlock valid yes lo hi k rows = true) :
    Verified valid yes lo hi k (table lo rows) := by
  simp only [checkBlock,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,hs,rfl⟩ := h
  refine ⟨scan_spec valid lo rows hs,?_⟩
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [table,Nat.add_sub_cancel_left,tally_spec]

theorem joined {valid : ℕ → α → Bool} {yes : α → Bool} {lo mid hi a b : ℕ}
    {f g : ℕ → Option α} (h₁ : Verified valid yes lo mid a f)
    (h₂ : Verified valid yes mid hi b g)
    (hl : lo ≤ mid := by omega) (hr : mid ≤ hi := by omega) :
    Verified valid yes lo hi (a+b) (join mid f g) := by
  constructor
  · intro n hlow hhigh
    by_cases hn : n < mid
    · simpa only [join,hn,↓reduceIte] using h₁.1 n hlow hn
    · simpa only [join,hn,↓reduceIte] using h₂.1 n (le_of_not_gt hn) hhigh
  · rw [← Finset.sum_Ico_consecutive _ hl hr,← h₁.2,← h₂.2]
    apply congrArg₂ Nat.add
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [join,(Finset.mem_Ico.mp hn).2,↓reduceIte]
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [join,not_lt_of_ge (Finset.mem_Ico.mp hn).1,↓reduceIte]

end TunnellTable

#print axioms TunnellTable.checkedBlock
#print axioms TunnellTable.joined
