import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossReduction
import Conjectures.MathEncyclopedia.TunnellConverseOdd.ThreeSquares

/-!
The Tunnell test separates two different phenomena. For residues 5, 6, 7
both sets are empty. For residues 1, 2, 3 the low-coefficient set is always
nonempty. The test then requires two nonempty parts of exactly equal size.
The proof uses three squares, signs, and a bijection on the last coordinate.
-/

namespace TunnellPositive
open Conjectures.MathEncyclopedia.TunnellConverseOdd

abbrev Triple := ℤ × ℤ × ℤ

def low (n : ℕ) : Set Triple :=
  if Odd n then tunnellOddSet n 8 else tunnellEvenSet n 16

def high (n : ℕ) : Set Triple :=
  if Odd n then tunnellOddSet n 32 else tunnellEvenSet n 64

def evenZ (n : ℕ) : Set Triple := {q | q ∈ low n ∧ Even q.2.2}

def oddZ (n : ℕ) : Set Triple := {q | q ∈ low n ∧ Odd q.2.2}

private theorem sq_res (a : ℤ) :
    (a^2 % 8 = 0 ∧ a % 4 = 0) ∨ (a^2 % 8 = 1 ∧ a % 2 = 1) ∨
      (a^2 % 8 = 4 ∧ a % 4 = 2) := by
  have h4 : a % 4 = (a % 8) % 4 := by omega
  have h2 : a % 2 = (a % 8) % 2 := by omega
  rw [sq, Int.mul_emod, h4, h2]
  have h0 := Int.emod_nonneg a (show (8 : ℤ) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 8 by decide)
  interval_cases a % 8 <;> decide

private theorem residues (a : ℤ) :
    a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  rcases sq_res a with h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr h.1)

private theorem orient_pair {n : ℕ} {x y z : ℤ}
    (h : x^2 + y^2 + z^2 = (n : ℤ)) (he : x^2 % 8 = y^2 % 8) :
    ∃ b c d : ℤ, b^2 + c^2 + d^2 = (n : ℤ) ∧ (b-c) % 4 = 0 ∧
      (n % 8 = 2 → d % 4 = 0) := by
  have hd : n % 8 = 2 → z % 4 = 0 := by
    have hx := residues x
    have hz := sq_res z
    omega
  by_cases hxy : (x-y) % 4 = 0
  · exact ⟨x, y, z, h, hxy, hd⟩
  · have hs : (x+y) % 4 = 0 := by
      have hx := sq_res x
      have hy := sq_res y
      omega
    exact ⟨x, -y, z, by rw [neg_sq]; exact h, by rw [sub_neg_eq_add]; exact hs, hd⟩

private theorem oriented {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    ∃ b c d : ℤ, b^2 + c^2 + d^2 = (n : ℤ) ∧ (b-c) % 4 = 0 ∧
      (n % 8 = 2 → d % 4 = 0) := by
  obtain ⟨x, y, z, h⟩ := exists_sq_add_sq_add_sq_of_mod_eight hn
  have pair : x^2 % 8 = y^2 % 8 ∨ y^2 % 8 = z^2 % 8 ∨ z^2 % 8 = x^2 % 8 := by
    have hx := residues x
    have hy := residues y
    have hz := residues z
    omega
  rcases pair with hxy | hyz | hzx
  · exact orient_pair h hxy
  · exact orient_pair (n := n) (x := y) (y := z) (z := x) (by linarith) hyz
  · exact orient_pair (n := n) (x := z) (y := x) (z := y) (by linarith) hzx

theorem low_nonempty {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    (low n).Nonempty := by
  obtain ⟨b, c, d, h, h4, hd⟩ := oriented hn
  let x := (b-c) / 4
  let y := (b+c) / 2
  have hb : b = y + 2*x := by dsimp only [x, y]; omega
  have hc : c = y - 2*x := by dsimp only [x, y]; omega
  have hxy : b^2 + c^2 = 2*y^2 + 8*x^2 := by rw [hb, hc]; ring
  by_cases ho : Odd n
  · rw [low, ite_eq_left ho]
    refine ⟨(y, d, x), ?_⟩
    change (n : ℤ) = 2*y^2 + 1*d^2 + 8*x^2
    linarith
  · have h2 : n % 8 = 2 := by rw [Nat.odd_iff] at ho; omega
    have hd4 := hd h2
    have he : d = 4*(d/4) := by omega
    rw [low, ite_eq_right ho]
    refine ⟨(x, y, d/4), ?_⟩
    change (n : ℤ) = 8*x^2 + 2*y^2 + 16*(d/4)^2
    rw [he] at h
    linarith

theorem low_finite (n : ℕ) : (low n).Finite := by
  let I := Set.Icc (-(n:ℤ)) (n:ℤ)
  have hI : I.Finite := Set.finite_Icc _ _
  have hbound (a : ℤ) (ha : a^2 ≤ (n:ℤ)) : a ∈ I := by
    change -(n:ℤ) ≤ a ∧ a ≤ n
    rcases lt_trichotomy a 0 with h | h | h
    · have : a ≤ -1 := by omega
      constructor <;> nlinarith
    · subst a
      omega
    · have : 1 ≤ a := by omega
      constructor <;> nlinarith
  refine (hI.prod (hI.prod hI)).subset ?_
  rintro ⟨x, y, z⟩ h
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  by_cases ho : Odd n
  · rw [low, ite_eq_left ho] at h
    change (n:ℤ) = 2*x^2 + 1*y^2 + 8*z^2 at h
    exact ⟨hbound x (by linarith), hbound y (by linarith), hbound z (by linarith)⟩
  · rw [low, ite_eq_right ho] at h
    change (n:ℤ) = 8*x^2 + 2*y^2 + 16*z^2 at h
    exact ⟨hbound x (by linarith), hbound y (by linarith), hbound z (by linarith)⟩

theorem low_pos {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    0 < (low n).ncard :=
  (Set.ncard_pos (low_finite n)).mpr (low_nonempty hn)

theorem odd_pos {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 3) :
    0 < (tunnellOddSet n 8).ncard := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  simpa only [low, ite_eq_left ho] using
    (low_pos (n := n) (by omega : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3))

theorem even_pos {n : ℕ} (hn : n % 8 = 2) :
    0 < (tunnellEvenSet n 16).ncard := by
  have ho : ¬ Odd n := by rw [Nat.odd_iff]; omega
  simpa only [low, ite_eq_right ho] using (low_pos (n := n) (.inr (.inl hn)))

private def dbl (q : Triple) : Triple := (q.1, q.2.1, 2*q.2.2)

private theorem mem_high_iff (n : ℕ) (q : Triple) : q ∈ high n ↔ dbl q ∈ low n := by
  obtain ⟨x, y, z⟩ := q
  by_cases ho : Odd n
  · simp only [high, low, ite_eq_left ho]
    change ((n:ℤ) = 2*x^2 + 1*y^2 + 32*z^2) ↔
      ((n:ℤ) = 2*x^2 + 1*y^2 + 8*(2*z)^2)
    rw [show (8:ℤ)*(2*z)^2 = 32*z^2 by ring]
  · simp only [high, low, ite_eq_right ho]
    change ((n:ℤ) = 8*x^2 + 2*y^2 + 64*z^2) ↔
      ((n:ℤ) = 8*x^2 + 2*y^2 + 16*(2*z)^2)
    rw [show (16:ℤ)*(2*z)^2 = 64*z^2 by ring]

theorem high_card (n : ℕ) : (high n).ncard = (evenZ n).ncard := by
  refine Set.ncard_congr (fun q _ => dbl q) ?_ ?_ ?_
  · intro q h
    exact ⟨(mem_high_iff n q).mp h, even_iff_two_dvd.mpr ⟨q.2.2, rfl⟩⟩
  · rintro ⟨x, y, z⟩ ⟨a, b, c⟩ _ _ h
    simp only [dbl, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, by omega⟩
  · rintro ⟨x, y, z⟩ ⟨hl, he⟩
    change Even z at he
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp he
    have e : dbl (x, y, k) = (x, y, z) := by simp only [dbl, hk]
    exact ⟨(x, y, k), (mem_high_iff n _).mpr (by rw [e]; exact hl), e⟩

theorem evenZ_finite (n : ℕ) : (evenZ n).Finite :=
  (low_finite n).subset fun _ h => h.1

theorem oddZ_finite (n : ℕ) : (oddZ n).Finite :=
  (low_finite n).subset fun _ h => h.1

theorem low_card (n : ℕ) : (low n).ncard = (evenZ n).ncard + (oddZ n).ncard := by
  have hd : Disjoint (evenZ n) (oddZ n) :=
    Set.disjoint_left.mpr fun _ he ho => (Int.not_even_iff_odd.mpr ho.2) he.2
  have hu : evenZ n ∪ oddZ n = low n := by
    ext q
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases Int.even_or_odd q.2.2 with he | ho
      · exact .inl ⟨h, he⟩
      · exact .inr ⟨h, ho⟩
  rw [← hu, Set.ncard_union_eq hd (evenZ_finite n) (oddZ_finite n)]

theorem counts_iff_balance (n : ℕ) :
    TunnellCounts n ↔ (evenZ n).ncard = (oddZ n).ncard := by
  have h : TunnellCounts n ↔ 2 * (high n).ncard = (low n).ncard := by
    by_cases ho : Odd n
    · simpa only [high, low, ite_eq_left ho] using tunnellCounts_odd ho
    · simpa only [high, low, ite_eq_right ho] using tunnellCounts_even (Nat.not_odd_iff_even.mp ho)
  rw [h, high_card, low_card]
  omega

theorem positive_counts {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3)
    (hc : TunnellCounts n) :
    0 < (high n).ncard ∧ 0 < (low n).ncard ∧
      (evenZ n).Nonempty ∧ (oddZ n).Nonempty := by
  have hp := low_pos hn
  have hs := low_card n
  have hb := (counts_iff_balance n).mp hc
  refine ⟨?_, hp, (Set.ncard_pos (evenZ_finite n)).mp ?_, (Set.ncard_pos (oddZ_finite n)).mp ?_⟩
  · rw [high_card]
    omega
  · omega
  · omega

theorem empty_counts {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) :
    high n = ∅ ∧ low n = ∅ := by
  by_cases h6 : n % 8 = 6
  · have ho : ¬ Odd n := by rw [Nat.odd_iff]; omega
    simp only [high, low, ite_eq_right ho]
    exact ⟨evenSet_empty_of_mod_eight h6 (by decide), evenSet_empty_of_mod_eight h6 (by decide)⟩
  · have h57 : n % 8 = 5 ∨ n % 8 = 7 := by omega
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    simp only [high, low, ite_eq_left ho]
    exact ⟨oddSet_empty_of_mod_eight h57 (by decide), oddSet_empty_of_mod_eight h57 (by decide)⟩

/-- Equality on squarefree inputs is either vacuous or a positive balance. -/
theorem split_counts {n : ℕ} (hs : Squarefree n) :
    TunnellCounts n ↔
      ((n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) ∧ high n = ∅ ∧ low n = ∅) ∨
      ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) ∧ (evenZ n).Nonempty ∧
        (oddZ n).Nonempty ∧ (evenZ n).ncard = (oddZ n).ncard) := by
  constructor
  · intro hc
    rcases squarefree_mod_eight hs with h | h
    · obtain ⟨_, _, he, ho⟩ := positive_counts h.2 hc
      exact .inr ⟨h.2, he, ho, (counts_iff_balance n).mp hc⟩
    · exact .inl ⟨h, empty_counts h⟩
  · rintro (⟨h, _⟩ | ⟨_, _, _, h⟩)
    · exact tunnellCounts_automatic h
    · exact (counts_iff_balance n).mpr h

end TunnellPositive

#print axioms TunnellPositive.odd_pos
#print axioms TunnellPositive.even_pos
#print axioms TunnellPositive.counts_iff_balance
#print axioms TunnellPositive.positive_counts
#print axioms TunnellPositive.empty_counts
#print axioms TunnellPositive.split_counts
