import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossTrace

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The class group change of variables for two positive norms. The square map may
have a kernel. Its multiplicity is kept explicitly until genus orthogonality
replaces the whole fibre by a sum of characters.
-/

section FiniteGroup

/-- Reindex two class variables by their quotient and their product.
The fibre over a pair is counted by the square roots of its twisted product. -/
theorem gross_reindex_pair {G : Type*} [CommGroup G] [Fintype G] (U J : G)
    (f : G → G → ℤ) :
    ∑ A : G, ∑ B : G, f (U * A / B) (U * A * B / J) =
    ∑ C : G, ∑ D : G, (Set.ncard {X : G | X ^ 2 = C * D * J} : ℤ) * f C D := by
  classical
  calc
    _ = ∑ X : G, ∑ C : G, f C (X * (X / C) / J) := by
      refine Fintype.sum_equiv (Equiv.mulLeft U) _ _ fun A => ?_
      refine Fintype.sum_equiv (Equiv.divLeft (U * A)) _ _ fun B => ?_
      change f (U * A / B) _ = f (U * A / B) (U * A * (U * A / (U * A / B)) / J)
      rw [div_div_cancel]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      let g : G → G := fun X => X * (X / C) / J
      rw [← Finset.sum_fiberwise Finset.univ g (fun X => f C (g X))]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hset : {X : G | X ^ 2 = C * D * J} =
          (↑(Finset.univ.filter fun X : G => g X = D) : Set G) := by
        ext X
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, g, div_eq_iff_eq_mul]
        have h : C * (X * (X / C)) = X ^ 2 := by
          rw [mul_left_comm, mul_div_cancel, sq]
        rw [← h, mul_assoc C D J, mul_right_inj]
      rw [hset, Set.ncard_coe_finset]
      calc
        _ = ∑ _X ∈ Finset.univ.filter (fun X : G => g X = D), f C D := by
          exact Finset.sum_congr rfl fun X hX => congrArg (f C) (Finset.mem_filter.mp hX).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end FiniteGroup

section ClassFourier

variable {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]

/-- The sign sum counts every square root with the order multiplicity. -/
theorem gross_square_fiber (hm : OrderMatches k n) (W : ClassGroup (QuadRing n)) :
    (cOrd k : ℤ) * (Set.ncard {X : ClassGroup (QuadRing n) | X ^ 2 = W} : ℤ) =
    ∑ e ∈ (oddPart n).divisors.attach,
      ((genusChar n e.1 (Nat.dvd_of_mem_divisors e.2) W : ℤˣ) : ℤ) := by
  classical
  rw [sum_genusChar_eq_ind_sq]
  split_ifs with h
  · rw [isSquare_class_card_sq_fibers h]
    exact_mod_cast twoTorsion_card_mul_cOrd_order hm
  · have hempty : {X : ClassGroup (QuadRing n) | X ^ 2 = W} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨X,hx⟩
    rw [hempty, Set.ncard_empty, Nat.cast_zero, mul_zero]

/-- Product of the two norm counts, before the congruences at ramified primes. -/
noncomputable def grossClassPairs (U J : ClassGroup (QuadRing n)) (u v : ℕ) : ℤ :=
  ∑ A : ClassGroup (QuadRing n), ∑ B : ClassGroup (QuadRing n),
    (idealCountInClass (U * A / B) u : ℤ) * (idealCountInClass (U * A * B / J) v : ℤ)

theorem gross_class_pairs_fourier (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (U : ClassGroup (QuadRing n)) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (cOrd k : ℤ) * grossClassPairs U (jClass hm hα₀) u v =
      ∑ e ∈ (oddPart n).divisors,
        grossSgn k e * rDivisor (quadDisc n) (signedOdd e) u *
          rDivisor (quadDisc n) (signedOdd e) v := by
  classical
  let J := jClass hm hα₀
  let f : ClassGroup (QuadRing n) → ClassGroup (QuadRing n) → ℤ := fun C D =>
    (idealCountInClass C u : ℤ) * (idealCountInClass D v : ℤ)
  change (cOrd k : ℤ) * (∑ A, ∑ B, f (U * A / B) (U * A * B / J)) = _
  rw [gross_reindex_pair]
  let χ := fun e : ↥(oddPart n).divisors =>
    genusChar n e.1 (Nat.dvd_of_mem_divisors e.2)
  calc
    _ = ∑ C, ∑ D, ∑ e ∈ (oddPart n).divisors.attach,
        ((χ e (C * D * J) : ℤˣ) : ℤ) * f C D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [← mul_assoc, gross_square_fiber hm, Finset.sum_mul]
    _ = ∑ e ∈ (oddPart n).divisors.attach, ∑ C, ∑ D,
        ((χ e (C * D * J) : ℤˣ) : ℤ) * f C D := by
      rw [Finset.sum_comm (s := (oddPart n).divisors.attach)]
      exact Finset.sum_congr rfl fun C _ => Finset.sum_comm
    _ = _ := by
      rw [← Finset.sum_attach (oddPart n).divisors (fun e =>
        grossSgn k e * rDivisor (quadDisc n) (signedOdd e) u *
          rDivisor (quadDisc n) (signedOdd e) v)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he := Nat.dvd_of_mem_divisors e.2
      rw [← sum_genusChar_ideals_eq_rDivisor he hu,
        ← sum_genusChar_ideals_eq_rDivisor he hv, mul_assoc (grossSgn k e.1),
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      simp only [χ, f, J, map_mul, Units.val_mul, genusChar_jClass_eq_grossSgn hm hα₀]
      ring

end ClassFourier

end Conjectures.MathEncyclopedia.TunnellConverseOdd
