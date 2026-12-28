import standalone.SignCount
import standalone.SwapParity
import standalone.AxisThirtyTwo
import standalone.ScaleThree

/- The odd class n = 3p, p > 3 prime and p = 3 mod 8. The two equal
   coefficients after normalization make it possible to exchange x and z.
   A single positive axis solution distinguishes the two parity sectors. -/

namespace TunnellPrime

private def sector (n : ℕ) (P : ℤ → Prop) : Set (ℤ × ℤ × ℤ) :=
  {q | q ∈ reps n 8 8 ∧ |q.1| < |q.2.2| ∧ P q.1 ∧ P q.2.2}

private def axis (n : ℕ) (P : ℤ → Prop) : Set (ℤ × ℤ × ℤ) :=
  {q | ((q ∈ sector n P ∧ 0 < q.2.1) ∧ 0 < q.2.2) ∧ q.1 = 0}

private theorem sector_count {n : ℕ} (P : ℤ → Prop) (neg : ∀ a, P (-a) ↔ P a)
    (hnz : ∀ q ∈ reps n 8 8, q.2.1 ≠ 0) :
    (sector n P).ncard % 8 = 4 * (axis n P).ncard % 8 := by
  let Y := {q | q ∈ sector n P ∧ 0 < q.2.1}
  let Z := {q : ℤ × ℤ × ℤ | q ∈ Y ∧ 0 < q.2.2}
  have hs : (sector n P).Finite :=
    (reps_finite n (d := 8) (t := 8) (by decide) (by decide)).subset fun _ h => h.1
  have hy : Y.Finite := hs.subset fun _ h => h.1
  have hz : Z.Finite := hy.subset fun _ h => h.1
  have ey : (sector n P).ncard = 2 * Y.ncard := by
    refine double_sign hs (fun q => q.2.1) (fun q => (q.1,-q.2.1,q.2.2)) ?_ ?_
      (fun _ => rfl) (fun q h => hnz q h.1)
    · intro q; simp
    · intro q h; simpa only [sector,reps,Set.mem_ofPred_eq,neg_sq] using h
  have ez : Y.ncard = 2 * Z.ncard := by
    refine double_sign hy (fun q => q.2.2) (fun q => (q.1,q.2.1,-q.2.2)) ?_ ?_
      (fun _ => rfl) ?_
    · intro q; simp
    · intro q h; simpa only [Y,sector,reps,Set.mem_ofPred_eq,neg_sq,abs_neg,neg] using h
    · intro q h
      exact abs_pos.mp ((abs_nonneg _).trans_lt h.1.2.1)
  have ex := split_sign hz Prod.fst (fun q => (-q.1,q.2)) (by intro q; simp)
    (by intro q h; simpa only [Y,Z,sector,reps,Set.mem_ofPred_eq,neg_sq,abs_neg,neg] using h)
    (fun _ => rfl)
  change (sector n P).ncard % 8 = 4 * {q | q ∈ Z ∧ q.1 = 0}.ncard % 8
  rw [ey,ez,ex]
  omega

private theorem axis_odd (n : ℕ) : axis n Odd = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y,z⟩ ⟨⟨⟨⟨_,_,h,_⟩,_⟩,_⟩,hx⟩
  change Odd x at h
  change x = 0 at hx
  simp [hx] at h

private theorem axis_even {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hr : p % 8 = 3) :
    (axis (3*p) Even).ncard = 1 := by
  obtain ⟨⟨y,z⟩,⟨hy,hz,he⟩,hu⟩ := unique_axis hp h3 hr
  change 0 < y at hy
  change 0 < z at hz
  change ((3*p:ℕ):ℤ) = y^2 + 32*z^2 at he
  apply Set.ncard_eq_one.mpr
  refine ⟨(0,y,z+z),?_⟩
  ext ⟨x,u,v⟩
  simp only [axis,sector,reps,Set.mem_ofPred_eq,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨⟨he',_,_,⟨w,rfl⟩⟩,hu'⟩,hv'⟩,rfl⟩
    have hpair : (u,w) = (y,z) := hu (u,w)
      ⟨hu',by change 0 < w; omega,by change ((3*p:ℕ):ℤ) = u^2 + 32*w^2; push_cast at he' ⊢; linarith⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
    rfl
  · rintro h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    have hpos : 0 < z + z := by omega
    refine ⟨⟨⟨⟨?_,?_,Even.zero,⟨z,rfl⟩⟩,hy⟩,hpos⟩,rfl⟩
    · push_cast at he ⊢
      linarith
    · simpa only [abs_zero] using abs_pos.mpr hpos.ne'

theorem three_prime_residue {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hr : p % 8 = 3) :
    (2 * ((reps (3*p) 2 32).ncard : ℤ) - (reps (3*p) 2 8).ncard) % 16 = 8 := by
  obtain ⟨h,h8,h32⟩ := compress_three hp h3 hr
  rw [h8,h32]
  have hs := reps_finite (3*p) (d := 8) (t := 8) (by decide) (by decide)
  have hm : ∀ q ∈ reps (3*p) 8 8, (q.2.2,q.2.1,q.1) ∈ reps (3*p) 8 8 := by
    rintro ⟨x,y,z⟩ hq
    simp only [reps,Set.mem_ofPred_eq] at hq ⊢
    linarith
  have eq : 2 * {q | q ∈ reps (3*p) 8 8 ∧ Even q.2.2}.ncard +
      2 * (sector (3*p) Odd).ncard =
      (reps (3*p) 8 8).ncard + 2 * (sector (3*p) Even).ncard :=
    swap_balance _ hs hm (fun q hq => (h q hq).1)
  have hnz := fun q hq => (h q hq).2
  have a := sector_count Even (by intro x; simp) hnz
  have b := sector_count Odd (by intro x; simp) hnz
  rw [axis_even hp h3 hr] at a
  rw [axis_odd,Set.ncard_empty] at b
  omega

theorem three_prime_mismatch {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hr : p % 8 = 3) :
    2 * (reps (3*p) 2 32).ncard ≠ (reps (3*p) 2 8).ncard := by
  have := three_prime_residue hp h3 hr
  omega

end TunnellPrime

#print axioms TunnellPrime.three_prime_residue
#print axioms TunnellPrime.three_prime_mismatch
