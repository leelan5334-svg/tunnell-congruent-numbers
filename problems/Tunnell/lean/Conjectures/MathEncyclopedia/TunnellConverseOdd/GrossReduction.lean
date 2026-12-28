import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossIdentity

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Translate the two frozen representation equalities to the same trace
equality, without assuming a statement about L-functions or ranks.
-/

def TunnellCounts (n : ℕ) : Prop :=
  if Odd n then tunnellOddDiff n = 0 else tunnellEvenDiff n = 0

def GrossZero (k : OrderKind) (n : ℕ) [Fact (IsTunnellN n)] : Prop :=
  6 * grossTrace k n 1 = grossTrace k n 5

lemma tunnellCounts_odd {n : ℕ} (ho : Odd n) :
    TunnellCounts n ↔ 2 * (tunnellOddSet n 32).ncard = (tunnellOddSet n 8).ncard := by
  rw [TunnellCounts,ite_eq_left ho,tunnellOddDiff,sub_eq_zero]
  exact_mod_cast Iff.rfl

lemma tunnellCounts_even {n : ℕ} (he : Even n) :
    TunnellCounts n ↔ 2 * (tunnellEvenSet n 64).ncard = (tunnellEvenSet n 16).ncard := by
  have hno : ¬ Odd n := fun ho => Nat.not_even_iff_odd.mpr ho he
  rw [TunnellCounts,ite_eq_right hno,tunnellEvenDiff,sub_eq_zero]
  exact_mod_cast Iff.rfl

lemma gross_order_exists {n : ℕ} (hn : IsTunnellN n) : ∃ k, OrderMatches k n := by
  rcases hn.2 with h|h|h
  · exact ⟨.Ri,h⟩
  · by_cases h' : n % 16 = 2
    · exact ⟨.Rs2,h'⟩
    · exact ⟨.Rs10,show n % 16 = 10 by omega⟩
  · exact ⟨.Rw,h⟩

theorem grossZero_iff_counts {n : ℕ} [Fact (IsTunnellN n)] {k : OrderKind}
    (h : OrderMatches k n) : GrossZero k n ↔ TunnellCounts n := by
  rw [GrossZero,← sub_eq_zero]
  cases k with
  | Rw =>
    change n % 8 = 3 at h
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    rw [grossTrace_Rw_diff h,TunnellCounts,ite_eq_left ho]
    simp
  | Ri =>
    change n % 8 = 1 at h
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    rw [grossTrace_Ri_diff h,TunnellCounts,ite_eq_left ho]
    simp
  | Rs2 =>
    change n % 16 = 2 at h
    have ho : ¬ Odd n := by rw [Nat.odd_iff]; omega
    rw [grossTrace_Rs2_diff h,TunnellCounts,ite_eq_right ho]
    simp
  | Rs10 =>
    change n % 16 = 10 at h
    have ho : ¬ Odd n := by rw [Nat.odd_iff]; omega
    rw [grossTrace_Rs10_diff h,TunnellCounts,ite_eq_right ho]
    simp

lemma squarefree_even_factor {n : ℕ} (hn : Squarefree n) (he : Even n) :
    ∃ m : ℕ, n = 2 * m ∧ Squarefree m ∧ Odd m := by
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
  exact ⟨m,rfl,hn.squarefree_of_dvd (dvd_mul_left _ _),
    (Nat.coprime_of_squarefree_mul hn).odd_of_left⟩

lemma squarefree_mod_eight {n : ℕ} (hn : Squarefree n) :
    IsTunnellN n ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
  have h4 : ¬ 2 * 2 ∣ n := Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two
  by_cases h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7
  · exact Or.inr h
  · exact Or.inl ⟨hn,by omega⟩

lemma oddSet_empty_of_mod_eight {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7)
    {t : ℤ} (ht : 8 ∣ t) : tunnellOddSet n t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y,z⟩ h
  change (n : ℤ) = 2 * x ^ 2 + 1 * y ^ 2 + t * z ^ 2 at h
  have hsq : ∀ a : ℤ, a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
    intro a
    rw [sq,Int.mul_emod]
    have h0 := Int.emod_nonneg a (show (8 : ℤ) ≠ 0 by decide)
    have h1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 8 by decide)
    interval_cases a % 8 <;> decide
  have hz := dvd_mul_of_dvd_left ht (z ^ 2)
  have hx := hsq x
  have hy := hsq y
  omega

lemma evenSet_empty_of_mod_eight {n : ℕ} (hn : n % 8 = 6)
    {t : ℤ} (ht : 8 ∣ t) : tunnellEvenSet n t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y,z⟩ h
  change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + t * z ^ 2 at h
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rw [sq,Int.mul_emod]
    have h0 := Int.emod_nonneg y (show (4 : ℤ) ≠ 0 by decide)
    have h1 := Int.emod_lt_of_pos y (show (0 : ℤ) < 4 by decide)
    interval_cases y % 4 <;> decide
  have hz := dvd_mul_of_dvd_left ht (z ^ 2)
  omega

theorem tunnellCounts_automatic {n : ℕ} (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) :
    TunnellCounts n := by
  by_cases he : n % 8 = 6
  · rw [tunnellCounts_even (Nat.even_iff.mpr (by omega)),
      evenSet_empty_of_mod_eight he (by decide : (8 : ℤ) ∣ 64),
      evenSet_empty_of_mod_eight he (by decide : (8 : ℤ) ∣ 16)]
    simp
  · have ho : n % 8 = 5 ∨ n % 8 = 7 := by omega
    rw [tunnellCounts_odd (Nat.odd_iff.mpr (by omega)),
      oddSet_empty_of_mod_eight ho (by decide : (8 : ℤ) ∣ 32),
      oddSet_empty_of_mod_eight ho (by decide : (8 : ℤ) ∣ 8)]
    simp

end Conjectures.MathEncyclopedia.TunnellConverseOdd
