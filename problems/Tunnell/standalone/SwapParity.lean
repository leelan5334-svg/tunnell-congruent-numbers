import Mathlib

namespace TunnellPrime

private def swapEnds (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (q.2.2,q.2.1,q.1)

private def smaller (S : Set (ℤ × ℤ × ℤ)) : Set (ℤ × ℤ × ℤ) :=
  {q | q ∈ S ∧ |q.1| < |q.2.2|}

/-- Count a predicate on both halves by transporting the second half to the first. -/
private theorem count_halves (S : Set (ℤ × ℤ × ℤ)) (hs : S.Finite)
    (hm : ∀ q ∈ S, (q.2.2,q.2.1,q.1) ∈ S) (hn : ∀ q ∈ S, |q.1| ≠ |q.2.2|)
    (P : ℤ × ℤ × ℤ → Prop) :
    {q | q ∈ S ∧ P q}.ncard =
      {q | q ∈ smaller S ∧ P q}.ncard + {q | q ∈ smaller S ∧ P (swapEnds q)}.ncard := by
  let T := {q | q ∈ S ∧ P q}
  let L := {q | q ∈ smaller S ∧ P q}
  have ht : T.Finite := hs.subset fun _ h => h.1
  have hl : L ⊆ T := fun _ h => ⟨h.1.1,h.2⟩
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hl ht
  have hswap : (T \ L).ncard = {q | q ∈ smaller S ∧ P (swapEnds q)}.ncard := by
    refine Set.ncard_congr (fun q _ => swapEnds q) ?_ ?_ ?_
    · intro q h
      have hlt : |q.2.2| < |q.1| :=
        (lt_or_gt_of_ne (hn q h.1.1)).resolve_left fun e => h.2 ⟨⟨h.1.1,e⟩,h.1.2⟩
      exact ⟨⟨hm q h.1.1,hlt⟩,h.1.2⟩
    · exact fun _ _ _ _ e => congrArg swapEnds e
    · intro q h
      exact ⟨swapEnds q,⟨⟨hm q h.1.1,h.2⟩,fun e => (not_lt_of_ge h.1.2.le) e.1.2⟩,rfl⟩
  rw [hswap] at hsum
  exact hsum.symm.trans (Nat.add_comm _ _)

/-- The imbalance of the last coordinate is determined by the two equal-parity
    classes on the half with smaller first coordinate. -/
theorem swap_balance (S : Set (ℤ × ℤ × ℤ)) (hs : S.Finite)
    (hm : ∀ q ∈ S, (q.2.2,q.2.1,q.1) ∈ S) (hn : ∀ q ∈ S, |q.1| ≠ |q.2.2|) :
    2 * {q | q ∈ S ∧ Even q.2.2}.ncard +
      2 * {q | q ∈ S ∧ |q.1| < |q.2.2| ∧ Odd q.1 ∧ Odd q.2.2}.ncard =
    S.ncard + 2 * {q | q ∈ S ∧ |q.1| < |q.2.2| ∧ Even q.1 ∧ Even q.2.2}.ncard := by
  let X := {q | q ∈ smaller S ∧ Even q.1}
  let Z := {q | q ∈ smaller S ∧ Even q.2.2}
  have ha : (smaller S).Finite := hs.subset fun _ h => h.1
  have hx : X ⊆ smaller S := fun _ h => h.1
  have hz : Z ⊆ smaller S := fun _ h => h.1
  have htotal : S.ncard = (smaller S).ncard + (smaller S).ncard := by
    simpa using count_halves S hs hm hn (fun _ => True)
  have heven : {q | q ∈ S ∧ Even q.2.2}.ncard = Z.ncard + X.ncard :=
    count_halves S hs hm hn (fun q => Even q.2.2)
  have hi := Set.ncard_union_add_ncard_inter X Z (ha.subset hx) (ha.subset hz)
  have hc := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hx hz) ha
  have hee : {q | q ∈ S ∧ |q.1| < |q.2.2| ∧ Even q.1 ∧ Even q.2.2} = X ∩ Z := by
    ext q
    simp only [X, Z, smaller, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  have hoo : {q | q ∈ S ∧ |q.1| < |q.2.2| ∧ Odd q.1 ∧ Odd q.2.2} =
      smaller S \ (X ∪ Z) := by
    ext q
    simp only [X, Z, smaller, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union,
      ← Int.not_even_iff_odd]
    tauto
  rw [hee, hoo]
  omega

theorem swap_parity (S : Set (ℤ × ℤ × ℤ)) (hs : S.Finite)
    (hm : ∀ q ∈ S, (q.2.2,q.2.1,q.1) ∈ S) (hn : ∀ q ∈ S, |q.1| ≠ |q.2.2|)
    (he : 2 * {q | q ∈ S ∧ Even q.2.2}.ncard = S.ncard) :
    {q | q ∈ S ∧ |q.1| < |q.2.2| ∧ Even q.1 ∧ Even q.2.2}.ncard =
      {q | q ∈ S ∧ |q.1| < |q.2.2| ∧ Odd q.1 ∧ Odd q.2.2}.ncard := by
  have h := swap_balance S hs hm hn
  omega

end TunnellPrime

#print axioms TunnellPrime.swap_balance
