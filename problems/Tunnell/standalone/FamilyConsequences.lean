import standalone.UnboundedAreas
import standalone.InfiniteTriangles
import Conjectures.MathEncyclopedia.TunnellConverseOdd.ExactReduction

/- These theorems use no external rank result. The areas here are
   squarefree themselves, not just rescalings of a fixed example. -/

namespace TunnellFamily
open Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem triangle_iff_infinitely_many {n : ℕ} (hn : n ≠ 0) :
    IsTriangleArea n ↔ (hypotenuses n).Infinite := by
  refine ⟨fun h => infinite_hypotenuses hn ((triangle_iff_positive_rank hn).mp h),?_⟩
  intro h
  obtain ⟨c,_,a,b,_,_,ht,ha⟩ := h.nonempty
  exact ⟨a,b,c,ht,ha⟩

theorem unbounded_in_class (B d r : ℕ) (ho : Odd d) (hd : Squarefree d)
    (hr : r < 8) (h4 : r % 4 ≠ 0) :
    ∃ n : ℕ, B < n ∧ d ∣ n ∧ n % 8 = r ∧ Squarefree n ∧
      (hypotenuses n).Infinite := by
  obtain ⟨n,hb,hdiv,hres,hs,t,ht⟩ := unbounded_areas B d r ho hd hr h4
  refine ⟨n,hb,hdiv,hres,hs,(triangle_iff_infinitely_many hs.ne_zero).mp ?_⟩
  exact ⟨t.1,t.2.1,t.2.2,ht.2.2.2⟩

theorem unbounded_odd (B d r : ℕ) (ho : Odd d) (hd : Squarefree d)
    (hr : r = 5 ∨ r = 7) :
    ∃ n : ℕ, B < n ∧ d ∣ n ∧ n % 8 = r ∧ Squarefree n ∧ Odd n ∧
      2 * (tunnellOddSet n 32).ncard = (tunnellOddSet n 8).ncard ∧
      (hypotenuses n).Infinite := by
  obtain ⟨n,hb,hdiv,hres,hs,hi⟩ := unbounded_in_class B d r ho hd (by omega) (by omega)
  have hn : Odd n := Nat.odd_iff.mpr (by omega)
  exact ⟨n,hb,hdiv,hres,hs,hn,(tunnellCounts_odd hn).mp
    (tunnellCounts_automatic (by omega)),hi⟩

theorem unbounded_even (B d : ℕ) (ho : Odd d) (hd : Squarefree d) :
    ∃ n : ℕ, B < n ∧ d ∣ n ∧ n % 8 = 6 ∧ Squarefree n ∧ Even n ∧
      2 * (tunnellEvenSet n 64).ncard = (tunnellEvenSet n 16).ncard ∧
      (hypotenuses n).Infinite := by
  obtain ⟨n,hb,hdiv,hres,hs,hi⟩ := unbounded_in_class B d 6 ho hd (by decide) (by decide)
  have hn : Even n := Nat.even_iff.mpr (by omega)
  exact ⟨n,hb,hdiv,hres,hs,hn,(tunnellCounts_even hn).mp
    (tunnellCounts_automatic (.inr (.inl hres))),hi⟩

end TunnellFamily

#print axioms TunnellFamily.triangle_iff_infinitely_many
#print axioms TunnellFamily.unbounded_in_class
#print axioms TunnellFamily.unbounded_odd
#print axioms TunnellFamily.unbounded_even
