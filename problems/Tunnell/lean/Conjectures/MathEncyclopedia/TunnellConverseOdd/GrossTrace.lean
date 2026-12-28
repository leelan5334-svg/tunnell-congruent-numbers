import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossLattice

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Two finite expressions for the Gross trace. The sum on the quaternion side is
expressed in class group coordinates without choosing representatives for ideals.
The arithmetic side keeps the diagonal separate and uses only integral
Kronecker divisor sums in the remaining terms.
-/

section TraceDefinitions

/-- Positive indices with the other norm still positive. -/
def grossRange (k : OrderKind) (t : ℕ) : Finset ℕ :=
  (Finset.Ico 1 t).filter fun b => kScale k * b < t

lemma mem_grossRange {k : OrderKind} {t b : ℕ} :
    b ∈ grossRange k t ↔ 0 < b ∧ kScale k * b < t := by
  rw [grossRange, Finset.mem_filter, Finset.mem_Ico]
  have hle := Nat.le_mul_of_pos_left b (kScale_pos k)
  omega

noncomputable def grossDiagonal (k : OrderKind) (n m : ℕ) [Fact (IsTunnellN n)] : ℚ :=
  (cOrd k : ℚ) * (Nat.card (ClassGroup (QuadRing n)) : ℚ) / quadUnitsCard n *
    rDivisor (quadDisc n) 1 m

def grossConvolution (k : OrderKind) (n m e : ℕ) : ℤ :=
  let t := m * (oddPart n / e)
  grossSgn k e * ∑ b ∈ grossRange k t,
    rDivisor (quadDisc n) (signedOdd e) (t - kScale k * b) *
    rDivisor (quadDisc n) (signedOdd e) b

def grossOffDiagonal (k : OrderKind) (n m : ℕ) : ℤ :=
  ∑ e ∈ (oddPart n).divisors, grossConvolution k n m e

noncomputable def grossTrace (k : OrderKind) (n m : ℕ) [Fact (IsTunnellN n)] : ℚ :=
  grossDiagonal k n m + (grossOffDiagonal k n m : ℚ)

lemma quadUnitsCard_pos (n : ℕ) : 0 < quadUnitsCard n := by
  unfold quadUnitsCard
  split_ifs <;> decide

lemma grossOffDiagonal_eq_zero_of_le {k : OrderKind} {n m : ℕ}
    (hle : m * oddPart n ≤ kScale k) : grossOffDiagonal k n m = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  have hempty : grossRange k (m * (oddPart n / e)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb₁, hb₂⟩ := mem_grossRange.mp hb
    exact (not_lt_of_ge ((Nat.mul_le_mul_left m (Nat.div_le_self (oddPart n) e)).trans
      (hle.trans (Nat.le_mul_of_pos_right (kScale k) hb₁)))) hb₂
  simp [grossConvolution, hempty]

end TraceDefinitions

section OrbitSum

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
  {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)

/-- Index of the oriented order attached to a class, based at the given embedding. -/
noncomputable def grossIndex (A : ClassGroup (QuadRing n)) : Fin (OrderKind.classNum k) :=
  (alignedPointOfClass hm a₀ α₀ hα₀ A).1

/-- Any matrix on the oriented order classes can be evaluated by averaging over pairs
of ideal classes. In particular no invariance condition remains to prove for H₁ or H₅. -/
theorem gross_matrix_orbit_sum
    (H : Fin (OrderKind.classNum k) → Fin (OrderKind.classNum k) → ℕ) :
    ∑ a, ∑ b, embVec k n a * embVec k n b * (H a b : ℚ) =
      (1 / (quadUnitsCard n : ℚ) ^ 2) *
      ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
        (H (grossIndex hm hα₀ A) (grossIndex hm hα₀ B) : ℚ) := by
  classical
  have h := sum_embSet_pair_weighted_eq_sum_classGroup hm a₀ α₀ hα₀
    (fun a _ b _ => (H a b : ℚ)) (by intros; rfl) (by intros; rfl)
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_const, nsmul_eq_mul, embVec,
    Set.ncard_eq_toFinset_card _ (embSet_finite k n a),
    Set.ncard_eq_toFinset_card _ (embSet_finite k n b)]
  ring

theorem brandtQuad1_eq_class_sum :
    brandtQuad1 k n =
      (1 / (quadUnitsCard n : ℚ) ^ 2) *
      ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
        (OrderKind.H1 k (grossIndex hm hα₀ A) (grossIndex hm hα₀ B) : ℚ) :=
  gross_matrix_orbit_sum hm hα₀ (OrderKind.H1 k)

theorem brandtQuad5_eq_class_sum :
    brandtQuad5 k n =
      (1 / (quadUnitsCard n : ℚ) ^ 2) *
      ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
        (OrderKind.H5 k (grossIndex hm hα₀ A) (grossIndex hm hα₀ B) : ℚ) :=
  gross_matrix_orbit_sum hm hα₀ (OrderKind.H5 k)

end OrbitSum

end Conjectures.MathEncyclopedia.TunnellConverseOdd
