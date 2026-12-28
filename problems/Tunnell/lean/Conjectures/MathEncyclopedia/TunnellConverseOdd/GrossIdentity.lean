import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossPullback

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Gross trace identity for the four definite orders. It holds at every odd
index. At indices one and five it gives the exact trace differences in
terms of the two Tunnell representation counts.
-/

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [hn : Fact (IsTunnellN n)] (F : GrossFrame k n)
  {m : ℕ}

noncomputable def homSum (m : ℕ) : ℤ :=
  ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
    (grossH k m (grossIndex F.hm F.hα A) (grossIndex F.hm F.hα B) : ℤ)

theorem totalSum_eq (C : GrossRep n) (hm : Odd m) : F.totalSum C m = F.homSum m := by
  classical
  let H := fun A B : ClassGroup (QuadRing n) =>
    (grossH k m (grossIndex F.hm F.hα A) (grossIndex F.hm F.hα B) : ℤ)
  calc
    _ = ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
          H (A * C.cls) (B * C.cls) := by
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [← F.hom_eq_totalPairs _ _ hm]
      simp only [idx,GrossRep.cls_mul,GrossRep.ofClass_cls,H]
    _ = ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n), H (A * C.cls) B :=
      Finset.sum_congr rfl fun A _ => Equiv.sum_comp (Equiv.mulRight C.cls) (H (A * C.cls))
    _ = _ := Equiv.sum_comp (Equiv.mulRight C.cls) (fun A => ∑ B, H A B)

theorem homSum_formula (hm : Odd m) :
    (cOrd k : ℤ) * F.homSum m =
      (cOrd k : ℤ) * (Nat.card (ClassGroup (QuadRing n)) : ℤ) * quadUnitsCard n *
        rDivisor (quadDisc n) 1 m + (quadUnitsCard n : ℤ)^2 * grossOffDiagonal k n m := by
  have hmp : 0 < m := by obtain ⟨i,hi⟩ := hm; omega
  have h := F.average_totalSum hmp
  simp_rw [F.totalSum_eq _ hm] at h
  have hp : 0 < (oddPart n).divisors.card := Finset.card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(oddPart_pos hn.out).ne'⟩⟩
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne') h

lemma orbit_formula (m : ℕ) :
    ∑ i, ∑ j, embVec k n i * embVec k n j * (grossH k m i j : ℚ) =
      (1 / (quadUnitsCard n : ℚ)^2) * (F.homSum m : ℚ) := by
  rw [gross_matrix_orbit_sum F.hm F.hα]
  simp only [homSum,Int.cast_sum,Int.cast_natCast]

include F in
theorem trace_formula (hm : Odd m) :
    (cOrd k : ℚ) * (∑ i, ∑ j, embVec k n i * embVec k n j * (grossH k m i j : ℚ)) =
      grossTrace k n m := by
  rw [F.orbit_formula,grossTrace,grossDiagonal]
  have hw : (quadUnitsCard n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (quadUnitsCard_pos n).ne'
  have h := congrArg (fun z : ℤ => (z : ℚ)) (F.homSum_formula hm)
  push_cast at h
  field_simp
  linear_combination h

end GrossFrame

section TraceApplications

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]

/-- The trace at every odd norm, including norms sharing factors with n. -/
theorem cOrd_mul_grossH_eq_grossTrace (h : OrderMatches k n) {m : ℕ} (hm : Odd m) :
    (cOrd k : ℚ) * (∑ i, ∑ j, embVec k n i * embVec k n j * (grossH k m i j : ℚ)) =
      grossTrace k n m := by
  obtain ⟨F⟩ := grossFrame_nonempty h
  exact F.trace_formula hm

theorem cOrd_mul_brandtQuad1_eq_grossTrace (h : OrderMatches k n) :
    (cOrd k : ℚ) * brandtQuad1 k n = grossTrace k n 1 := by
  have H := cOrd_mul_grossH_eq_grossTrace h (m := 1) (by decide)
  rw [grossH_one] at H
  exact H

theorem cOrd_mul_brandtQuad5_eq_grossTrace (h : OrderMatches k n) :
    (cOrd k : ℚ) * brandtQuad5 k n = grossTrace k n 5 := by
  have H := cOrd_mul_grossH_eq_grossTrace h (m := 5) (by decide)
  rw [grossH_five] at H
  exact H

theorem grossTrace_diff (h : OrderMatches k n) :
    6 * grossTrace k n 1 - grossTrace k n 5 =
      (cOrd k : ℚ) * (6 * brandtQuad1 k n - brandtQuad5 k n) := by
  rw [← cOrd_mul_brandtQuad1_eq_grossTrace h,← cOrd_mul_brandtQuad5_eq_grossTrace h]
  ring

theorem grossTrace_Rw_diff (h : n % 8 = 3) :
    6 * grossTrace .Rw n 1 - grossTrace .Rw n 5 = (tunnellOddDiff n : ℚ)^2 / 8 := by
  rw [grossTrace_diff (k := .Rw) h]
  norm_num [cOrd,brandtQuad_Rw_diff h]

theorem grossTrace_Ri_diff (h : n % 8 = 1) :
    6 * grossTrace .Ri n 1 - grossTrace .Ri n 5 = (tunnellOddDiff n : ℚ)^2 / 4 := by
  rw [grossTrace_diff (k := .Ri) h]
  norm_num [cOrd,brandtQuad_Ri_diff h]

theorem grossTrace_Rs2_diff (h : n % 16 = 2) :
    6 * grossTrace .Rs2 n 1 - grossTrace .Rs2 n 5 = (tunnellEvenDiff n : ℚ)^2 / 2 := by
  rw [grossTrace_diff (k := .Rs2) h]
  norm_num [cOrd,brandtQuad_Rs2_diff h]

theorem grossTrace_Rs10_diff (h : n % 16 = 10) :
    6 * grossTrace .Rs10 n 1 - grossTrace .Rs10 n 5 = (tunnellEvenDiff n : ℚ)^2 / 2 := by
  rw [grossTrace_diff (k := .Rs10) h]
  norm_num [cOrd,brandtQuad_Rs10_diff h]

end TraceApplications

end Conjectures.MathEncyclopedia.TunnellConverseOdd
