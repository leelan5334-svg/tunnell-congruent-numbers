import standalone.SignCount

namespace TunnellPrime

/- Modulo four the first square must be even. Doubling its coordinate
   identifies the two forms without using division on negative integers. -/
private theorem scale_first {n t : ℕ} (hn : n % 8 = 1) (ht : 4 ∣ t) :
    (reps n 2 t).ncard = (reps n 8 t).ncard := by
  symm
  refine Set.ncard_congr (fun q _ => (2*q.1,q.2)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ h
    norm_num [reps] at h ⊢
    rw [h]
    ring
  · rintro ⟨x,y,z⟩ ⟨u,v,w⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x,y,z⟩ h
    norm_num [reps] at h
    have hx : x^2 % 2 = x % 2 := by
      rw [sq, Int.mul_emod]
      have h₀ := Int.emod_nonneg x (show (2 : ℤ) ≠ 0 by decide)
      have h₁ := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 by decide)
      interval_cases x % 2 <;> decide
    have hy : y^2 % 4 = 0 ∨ y^2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      have h₀ := Int.emod_nonneg y (show (4 : ℤ) ≠ 0 by decide)
      have h₁ := Int.emod_lt_of_pos y (show (0 : ℤ) < 4 by decide)
      interval_cases y % 4 <;> decide
    have hz := dvd_mul_of_dvd_left (show (4 : ℤ) ∣ t by exact_mod_cast ht) (z^2)
    obtain ⟨k,rfl⟩ : (2 : ℤ) ∣ x := by omega
    refine ⟨(k,y,z), ?_, rfl⟩
    norm_num [reps]
    rw [h]
    ring

private theorem scale_last (n : ℕ) :
    (reps n 8 32).ncard = {q | q ∈ reps n 8 8 ∧ Even q.2.2}.ncard := by
  refine Set.ncard_congr (fun q _ => (q.1,q.2.1,2*q.2.2)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ h
    refine ⟨?_, z, two_mul z⟩
    norm_num [reps] at h ⊢
    rw [h]
    ring
  · rintro ⟨x,y,z⟩ ⟨u,v,w⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x,y,z⟩ ⟨h,k,hk⟩
    change z = k+k at hk
    subst z
    refine ⟨(x,y,k), ?_, by simp only [two_mul]⟩
    norm_num [reps] at h ⊢
    rw [h]
    ring

private theorem sq_mod_three (u : ℤ) :
    (u % 3 = 0 ∧ u^2 % 3 = 0) ∨ u^2 % 3 = 1 := by
  rw [sq, Int.mul_emod]
  have h₀ := Int.emod_nonneg u (show (3 : ℤ) ≠ 0 by decide)
  have h₁ := Int.emod_lt_of_pos u (show (0 : ℤ) < 3 by decide)
  interval_cases u % 3 <;> decide

/-- For these products of primes, both counts reduce to the symmetric form.
    The diagonal would force both remaining variables to be multiples of
    three and hence force nine to divide the area. -/
theorem compress_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hr : p % 8 = 3) :
    (∀ q ∈ reps (3*p) 8 8, |q.1| ≠ |q.2.2| ∧ q.2.1 ≠ 0) ∧
    (reps (3*p) 2 8).ncard = (reps (3*p) 8 8).ncard ∧
    (reps (3*p) 2 32).ncard = {q | q ∈ reps (3*p) 8 8 ∧ Even q.2.2}.ncard := by
  have hn : (3*p) % 8 = 1 := by omega
  refine ⟨?_, scale_first hn (by decide), (scale_first hn (t := 32) (by decide)).trans
    (scale_last (3*p))⟩
  rintro ⟨x,y,z⟩ he
  norm_num [reps] at he
  change |x| ≠ |z| ∧ y ≠ 0
  constructor
  · intro h
    have hs : x^2 = z^2 := by
      calc
        x^2 = |x|^2 := (sq_abs x).symm
        _ = |z|^2 := by rw [h]
        _ = z^2 := sq_abs z
    rw [hs] at he
    have hy := sq_mod_three y
    have hz := sq_mod_three z
    obtain ⟨a,ha⟩ : (3 : ℤ) ∣ y := by omega
    obtain ⟨b,hb⟩ : (3 : ℤ) ∣ z := by omega
    rw [ha,hb] at he
    ring_nf at he
    have hd : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · rintro rfl
    norm_num at he
    omega

end TunnellPrime

#print axioms TunnellPrime.compress_three
