import Conjectures.MathEncyclopedia.TunnellConverseOdd.ExactReduction

/- An executable form of both tests. The bounds, signs, zero coordinates
   and reduction by a square are proved without a rank theorem. -/

open Conjectures.MathEncyclopedia.TunnellConverseOdd

namespace TunnellDecision

def axis (n d : ℕ) : Finset ℤ :=
  let bound : ℤ := (n / d).sqrt
  Finset.Icc (-bound) bound

def roots (b : ℕ) (r : ℤ) : Finset ℤ :=
  let y : ℤ := (r / b).toNat.sqrt
  ({y,-y} : Finset ℤ).filter fun j => (b:ℤ) * j^2 = r

def middle (n a b c : ℕ) (p : ℤ × ℤ) : Finset ℤ :=
  roots b ((n:ℤ) - a*p.1^2 - c*p.2^2)

/-- Enumerate the two outer coordinates and solve for the middle one. -/
def count (n a b c : ℕ) : ℕ :=
  ∑ p ∈ axis n a ×ˢ axis n c, (middle n a b c p).card

lemma mem_axis {n d : ℕ} (hd : 0 < d) {x : ℤ} (hx : (d:ℤ)*x^2 ≤ n) :
    x ∈ axis n d := by
  have he : x.natAbs ≤ (n/d).sqrt := by
    rw [Nat.le_sqrt,Nat.le_div_iff_mul_le hd,← pow_two,mul_comm]
    have h : (d:ℤ) * (x.natAbs:ℤ)^2 ≤ n := by rwa [Int.natAbs_sq]
    exact_mod_cast h
  rw [axis,Finset.mem_Icc]
  omega

lemma mem_roots {b : ℕ} (hb : 0 < b) (r y : ℤ) : y ∈ roots b r ↔ (b:ℤ)*y^2 = r := by
  simp only [roots,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  have hn : (b:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [← he,Int.mul_ediv_cancel_left _ hn,← Int.natAbs_sq,← Nat.cast_pow,Int.toNat_natCast,
    pow_two,Nat.sqrt_eq]
  exact Int.natAbs_eq y

private def fiber (n a b c : ℕ) (p : ℤ × ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (middle n a b c p).image (fun y => (p.1,y,p.2))

private lemma fiber_mem (n a b c : ℕ) (hb : 0 < b) (p : ℤ × ℤ) (x y z : ℤ) :
    (x,y,z) ∈ fiber n a b c p ↔
      p = (x,z) ∧ (n:ℤ) = a*x^2 + b*y^2 + c*z^2 := by
  rw [fiber,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rw [middle,mem_roots hb] at hj
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,h⟩
    refine ⟨y,?_,rfl⟩
    rw [middle,mem_roots hb]
    dsimp
    linarith

theorem count_eq (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    count n a b c =
      Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n:ℤ) = a*x^2 + b*y^2 + c*z^2} := by
  let box := axis n a ×ˢ axis n c
  have he : {(x,y,z) : ℤ × ℤ × ℤ | (n:ℤ) = a*x^2 + b*y^2 + c*z^2} =
      (↑(box.biUnion (fiber n a b c)) : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x,y,z⟩
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_biUnion,fiber_mem n a b c hb]
    constructor
    · intro h
      refine ⟨(x,z),Finset.mem_product.mpr ⟨mem_axis ha ?_,mem_axis hc ?_⟩,rfl,h⟩
      · rw [h]
        have h₁ : 0 ≤ (b:ℤ)*y^2 := by positivity
        have h₂ : 0 ≤ (c:ℤ)*z^2 := by positivity
        linarith
      · rw [h]
        have h₁ : 0 ≤ (a:ℤ)*x^2 := by positivity
        have h₂ : 0 ≤ (b:ℤ)*y^2 := by positivity
        linarith
    · rintro ⟨_,_,_,h⟩
      exact h
  have hd : (↑box : Set (ℤ × ℤ)).PairwiseDisjoint (fiber n a b c) := by
    intro p _ q _ hp
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y,z⟩ h₁ h₂
    exact hp (((fiber_mem _ _ _ _ hb _ _ _ _).mp h₁).1.trans
      ((fiber_mem _ _ _ _ hb _ _ _ _).mp h₂).1.symm)
  rw [he,Set.ncard_coe_finset,Finset.card_biUnion hd]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (Finset.card_image_of_injective _ (f := fun y : ℤ => (p.1,y,p.2))
    (fun _ _ h => congrArg (fun q => q.2.1) h)).symm

def test (n : ℕ) : Bool :=
  if n % 2 = 1 then 2 * count n 2 1 32 == count n 2 1 8
  else 2 * count n 8 2 64 == count n 8 2 16

theorem test_iff (n : ℕ) : test n = true ↔ TunnellCounts n := by
  unfold test
  split
  · rename_i h
    rw [beq_iff_eq,tunnellCounts_odd (Nat.odd_iff.mpr h),
      count_eq _ _ _ _ (by decide) (by decide) (by decide),
      count_eq _ _ _ _ (by decide) (by decide) (by decide)]
    rfl
  · rename_i h
    rw [beq_iff_eq,tunnellCounts_even (Nat.even_iff.mpr (by omega)),
      count_eq _ _ _ _ (by decide) (by decide) (by decide),
      count_eq _ _ _ _ (by decide) (by decide) (by decide)]
    rfl

/-- The largest s with s² dividing n. The inserted 1 also handles n = 0. -/
def candidates (n : ℕ) : Finset ℕ :=
  insert 1 ((Finset.range (n.sqrt+1)).filter (fun s => s*s ∣ n))

def scale (n : ℕ) := (candidates n).max' ⟨1,Finset.mem_insert_self _ _⟩

def kernel (n : ℕ) := n / (scale n * scale n)

theorem scale_pos (n : ℕ) : 0 < scale n :=
  Finset.le_max' (candidates n) 1 (Finset.mem_insert_self _ _)

theorem scale_dvd (n : ℕ) : scale n * scale n ∣ n := by
  have h : scale n ∈ candidates n := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with h|h
  · rw [h,one_mul]
    exact one_dvd _
  · exact (Finset.mem_filter.mp h).2

theorem factorization (n : ℕ) : scale n * scale n * kernel n = n :=
  Nat.mul_div_cancel' (scale_dvd n)

theorem kernel_squarefree {n : ℕ} (hn : 0 < n) : Squarefree (kernel n) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hd' : (scale n*p)*(scale n*p) ∣ n := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨k,?_⟩
    calc
      n = scale n*scale n*kernel n := (factorization n).symm
      _ = _ := by rw [hk]; ring
  have hle := Nat.le_sqrt.mpr (Nat.le_of_dvd hn hd')
  have hmem : scale n*p ∈ candidates n := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd'⟩)
  have hmax : scale n*p ≤ scale n := Finset.le_max' _ _ hmem
  have hlt := Nat.mul_lt_mul_of_pos_left hp.one_lt (scale_pos n)
  rw [mul_one] at hlt
  exact hlt.not_ge hmax

theorem triangle_kernel (n : ℕ) : IsTriangleArea (kernel n) ↔ IsTriangleArea n := by
  have hc : (scale n:ℚ) * (scale n:ℚ) * (kernel n:ℚ) = n := by
    exact_mod_cast factorization n
  have hs : (scale n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (scale_pos n).ne'
  constructor
  · rintro ⟨a,b,c,ht,ha⟩
    refine ⟨a*scale n,b*scale n,c*scale n,?_,?_⟩
    · linear_combination (scale n:ℚ)^2 * ht
    · linear_combination -hc + (scale n:ℚ)^2 * ha
  · rintro ⟨a,b,c,ht,ha⟩
    refine ⟨a/scale n,b/scale n,c/scale n,?_,?_⟩
    · field_simp
      exact ht
    · apply mul_left_cancel₀ (mul_ne_zero hs hs)
      rw [hc,ha]
      field_simp

/-- A conventional congruent number is required to be positive. -/
def isCongruent (n : ℕ) : Bool := decide (0 < n) && test (kernel n)

theorem decision_of_criterion
    (criterion : ∀ m : ℕ, Squarefree m → (TunnellCounts m ↔ IsTriangleArea m))
    (n : ℕ) : isCongruent n = true ↔ 0 < n ∧ IsTriangleArea n := by
  rw [isCongruent,Bool.and_eq_true,decide_eq_true_eq,test_iff]
  exact and_congr_right fun hn => (criterion _ (kernel_squarefree hn)).trans (triangle_kernel n)

theorem test_central {n : ℕ} (hs : Squarefree n) :
    test n = true ↔ HasCentralZero n :=
  (test_iff n).trans (counts_iff_centralZero hs)

end TunnellDecision

#print axioms TunnellDecision.count_eq
#print axioms TunnellDecision.test_central
#print axioms TunnellDecision.decision_of_criterion
