import Conjectures.MathEncyclopedia.TunnellConverseOdd.GridCharacter
import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyBoundary

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The complete finite comparison. In particular the off-diagonal grid
identity is valid for all odd indices, with no coprimality condition.
The final symbol theorem needs only its stated transformation law.
-/

namespace Farey

variable {k : OrderKind} {n m : ℕ} [hn : Fact (IsTunnellN n)]

theorem primitive_sum_grid (hm : OrderMatches k n) (m : ℕ) :
    ((∑ x ∈ primBlocks k n m, weight k n x : ℤ) : ℚ) =
      average n (m*quadDisc n) W := by
  rw [← sites_average,Int.cast_sum]
  symm
  let N := m*quadDisc n
  refine Finset.sum_bij (fun s _ => decode n (datum N s)) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_primBlocks.mpr (decode_primitive hm (datum_good hs))
  · intro s hs t ht h
    have H := congrArg (encode n) h
    change encode n (decode n (datum (m*quadDisc n) s)) =
      encode n (decode n (datum (m*quadDisc n) t)) at H
    rw [encode_decode (datum_good hs),encode_decode (datum_good ht)] at H
    exact datum_inj N hs ht H
  · intro x hx
    have h := mem_primBlocks.mp hx
    obtain ⟨s,hs,he⟩ := datum_surj (encode_good hm h)
    exact ⟨s,hs,(congrArg (decode n) he).trans (decode_encode h)⟩
  · intro s hs
    have hd := datum_good hs
    exact congrArg Int.cast (grid_weight hm (decode_primitive hm hd) hs (encode_decode hd).symm).symm

theorem offDiagonal_grid (hm : OrderMatches k n) (ho : Odd m) :
    (grossOffDiagonal k n m : ℚ) = ∑ g ∈ m.divisors,
      (discChar n g : ℚ) * average n (m/g*quadDisc n) W := by
  rw [offDiagonal_primitive_sum k n ho,Int.cast_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Int.cast_mul,primitive_sum_grid hm]

theorem grid_one (hm : OrderMatches k n) : GridOne k n := by
  unfold GridOne
  rw [offDiagonal_grid hm (m := 1) (by decide)]
  simp [discChar_one]

theorem grid_prime (hm : OrderMatches k n) {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    GridPrime k n p := by
  unfold GridPrime
  rw [offDiagonal_grid hm ho,hp.divisors,Finset.sum_pair hp.ne_one.symm,
    Nat.div_one,Nat.div_self hp.pos,one_mul,Nat.cast_one,discChar_one,Int.cast_one,one_mul]

theorem period_eq_trace (hm : OrderMatches k n) :
    average n (quadDisc n) (periodCandidate 5) =
      2*(6*grossTrace k n 1 - grossTrace k n 5) :=
  weighted_period hm (grid_one hm) (grid_prime hm (by decide) (by decide))
    (grid_prime hm (by decide) (by decide))

/-- Unconditional identity for the weighted period of every odd symbol.
    The boundary average vanishes for all n other than 1. -/
theorem Symbol32.trace_formula (hm : OrderMatches k n) (h : n ≠ 1)
    {J : ℚ → ℂ} (hj : Symbol32 J) :
    average n (quadDisc n) J =
      ((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) * μ J 3 := by
  have H := hj.average_eq h
  rw [period_eq_trace hm,Rat.cast_mul,Rat.cast_ofNat] at H
  linear_combination H / 2

theorem Symbol32.zero_of_counts (h : TunnellCounts n) {J : ℚ → ℂ} (hj : Symbol32 J) :
    average n (quadDisc n) J = 0 := by
  obtain ⟨k,hm⟩ := gross_order_exists hn.out
  have hz := (grossZero_iff_counts hm).mpr h
  rw [hj.trace_formula hm (counts_ne_one h),hz,sub_self,Rat.cast_zero,zero_mul]

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
