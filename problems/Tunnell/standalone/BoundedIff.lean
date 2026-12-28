import standalone.RankUpper
import standalone.Decision
import audit.TableTenThousand

/- The elementary forward proof is restricted to small squarefree parts.
   The reverse direction here uses the external upper bound only.
   The number of actual triangle areas is now a theorem, not a sample count. -/

namespace TunnellUpper
open Conjectures.MathEncyclopedia.TunnellConverseOdd
open TunnellDecision TunnellFinite TunnellTable

theorem core_iff {n : ℕ} (hs : Squarefree n) (hb : n ≤ 10000) :
    TunnellCounts n ↔ IsTriangleArea n := by
  refine ⟨fun hc => ?_,necessary hs⟩
  rcases Nat.even_or_odd n with he | ho
  · exact bounded_even n hb hs he ((tunnellCounts_even he).mp hc)
  · exact bounded_odd n hb hs ho ((tunnellCounts_odd ho).mp hc)

theorem decision_bounded {n : ℕ} (hb : kernel n ≤ 10000) :
    isCongruent n = true ↔ 0 < n ∧ IsTriangleArea n := by
  rw [isCongruent,Bool.and_eq_true,decide_eq_true_eq,test_iff]
  exact and_congr_right fun hn => (core_iff (kernel_squarefree hn) hb).trans (triangle_kernel n)

private theorem pass_of_counts {m : ℕ} (hp : 0 < m) (hb : m ≤ 10000)
    (hc : TunnellCounts m) : pass m = true := by
  rcases Nat.even_or_odd m with he | ho
  · simp only [pass,Nat.even_iff.mp he,show (0:ℕ) ≠ 1 by decide,↓reduceIte,beq_iff_eq]
    rw [digit_count 8 2 64 m (by decide) (by decide) (by decide) hp hb,
        digit_count 8 2 16 m (by decide) (by decide) (by decide) hp hb]
    exact (tunnellCounts_even he).mp hc
  · simp only [pass,Nat.odd_iff.mp ho,↓reduceIte,beq_iff_eq]
    rw [digit_count 2 1 32 m (by decide) (by decide) (by decide) hp hb,
        digit_count 2 1 8 m (by decide) (by decide) (by decide) hp hb]
    exact (tunnellCounts_odd ho).mp hc

private theorem divide_area {s m n : ℕ} (hs : 0 < s) (he : s*s*m=n)
    (ha : IsTriangleArea n) : IsTriangleArea m := by
  obtain ⟨a,b,c,htri,harea⟩ := ha
  have hn : (s:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have he' : (s:ℚ)*s*m = n := by exact_mod_cast he
  refine ⟨a/s,b/s,c/s,?_,?_⟩
  · field_simp
    exact htri
  · apply mul_left_cancel₀ (mul_ne_zero hn hn)
    rw [he',harea]
    field_simp

theorem lookup_iff_area {n : ℕ} (hp : 0 < n) (hb : n ≤ 10000) :
    (lookup n).isSome = true ↔ IsTriangleArea n := by
  obtain ⟨s,m,hs,hm,hsmall,he,hf,hpass,hcorrect⟩ := lookup_spec hp hb
  refine ⟨fun h => ?_,fun ha => hpass.mpr (pass_of_counts hm hsmall
    (necessary hf (divide_area hs he ha)))⟩
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
  exact ⟨t.1,t.2.1,t.2.2,(hcorrect t ht).2.2.2⟩

open scoped Classical in
theorem exact_population :
    ((Finset.Ico 1 10001).filter fun n : ℕ => IsTriangleArea n).card = 5742 := by
  calc
    _ = ∑ _n ∈ (Finset.Ico 1 10001).filter (fun n : ℕ => IsTriangleArea n), (1:ℕ) := by simp
    _ = ∑ n ∈ Finset.Ico 1 10001, (lookup n).isSome.toNat := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
      have h := lookup_iff_area (n := n) hl (by omega)
      by_cases ha : IsTriangleArea n
      · simp [ha,h.mpr ha]
      · have he : (lookup n).isSome = false := Bool.eq_false_iff.mpr (mt h.mp ha)
        simp [ha,he]
    _ = 5742 := lookup_total

end TunnellUpper

#print axioms TunnellUpper.core_iff
#print axioms TunnellUpper.decision_bounded
#print axioms TunnellUpper.lookup_iff_area
#print axioms TunnellUpper.exact_population
