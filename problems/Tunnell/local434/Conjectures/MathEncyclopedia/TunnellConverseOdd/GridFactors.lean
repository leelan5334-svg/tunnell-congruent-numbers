import Conjectures.MathEncyclopedia.TunnellConverseOdd.GridPrimitive

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Partition the entire off-diagonal sum by the common divisor. Zero-weight
terms may be dropped, so no artificial coprimality conditions remain on m.
-/

namespace Farey

noncomputable def primBlocks (k : OrderKind) (n m : ℕ) : Finset Block := by
  classical
  exact (blocks k n m).filter fun x => x.Primitive k n m

lemma mem_primBlocks {k : OrderKind} {n m : ℕ} [Fact (IsTunnellN n)] {x : Block} :
    x ∈ primBlocks k n m ↔ x.Primitive k n m := by
  classical
  rw [primBlocks,Finset.mem_filter,mem_blocks]
  exact ⟨And.right,fun h => ⟨h.toValid,h⟩⟩

noncomputable def scaledRange (k : OrderKind) (n m : ℕ) : Finset (Σ _g : ℕ, Block) :=
  m.divisors.sigma fun g => primBlocks k n (m/g)

lemma mem_scaled {k : OrderKind} {n m g : ℕ} [Fact (IsTunnellN n)] {x : Block} :
    ⟨g,x⟩ ∈ scaledRange k n m ↔ g ∈ m.divisors ∧ x.Primitive k n (m/g) := by
  rw [scaledRange,Finset.mem_sigma,mem_primBlocks]

lemma scaled_inj (k : OrderKind) (n m : ℕ) [Fact (IsTunnellN n)] :
    Set.InjOn (fun y : Σ _g : ℕ, Block => scaleBlock y.1 y.2) ↑(scaledRange k n m) := by
  rintro ⟨g,x⟩ hx ⟨d,y⟩ hy h
  obtain ⟨hg,hx⟩ := mem_scaled.mp hx
  obtain ⟨_,hy⟩ := mem_scaled.mp hy
  change scaleBlock g x = scaleBlock d y at h
  have he := congrArg (fun z : Block => z.b.gcd z.c) h
  rw [scaleBlock_gcd hx.bc,scaleBlock_gcd hy.bc] at he
  subst d
  rw [scaleBlock_inj (Nat.pos_of_mem_divisors hg) h]

theorem offDiagonal_primitive_sum (k : OrderKind) (n : ℕ) [Fact (IsTunnellN n)]
    {m : ℕ} (hm : Odd m) :
    grossOffDiagonal k n m = ∑ g ∈ m.divisors,
      discChar n g * ∑ x ∈ primBlocks k n (m/g), weight k n x := by
  rw [offDiagonal_blocks]
  symm
  have he : (∑ y ∈ scaledRange k n m, discChar n y.1 * weight k n y.2) =
      ∑ x ∈ blocks k n m, weight k n x := by
    refine Finset.sum_of_injOn (fun y => scaleBlock y.1 y.2) (scaled_inj k n m) ?_ ?_ ?_
    · rintro ⟨g,x⟩ hx
      obtain ⟨hg,hx⟩ := mem_scaled.mp hx
      exact mem_blocks.mpr (scaleBlock_valid hx.toValid hg)
    · intro x hx hn
      by_contra hw
      obtain ⟨g,hg,y,hy,h⟩ := (mem_blocks.mp hx).factor hm hw
      exact hn ⟨⟨g,y⟩,mem_scaled.mpr ⟨hg,hy⟩,h⟩
    · rintro ⟨g,x⟩ hx
      exact (scaleBlock_weight (k := k) (mem_scaled.mp hx).2.divisor g).symm
  rw [scaledRange,Finset.sum_sigma] at he
  simp only [Finset.mul_sum]
  exact he

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
