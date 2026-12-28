import standalone.BinaryExist

/-! The positive representations of `3p` by `x² + 32y²` for primes `p ≡ 3 (mod 8)`. -/

namespace TunnellPrime

private theorem axis_exists {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hr : p % 8 = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ 3 * (p : ℤ) = x ^ 2 + 32 * y ^ 2 := by
  obtain ⟨X, Y, hXY⟩ := binary_exists (d := 2) hp (Or.inl ⟨rfl, hr⟩)
  norm_num at hXY
  -- Both coordinates are odd. Choose a sign so their sum is a multiple of four.
  have hmod : (4 : ℤ) ∣ X + Y ∨ (4 : ℤ) ∣ X - Y := by
    have := Int.sq_emod_four X
    have := Int.sq_emod_four Y
    omega
  have hex : ∃ z t : ℤ, 3 * (p : ℤ) = z ^ 2 + 32 * t ^ 2 := by
    rcases hmod with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨Y - 2 * X, t, ?_⟩
      linarith only [hXY, congrArg (fun q : ℤ => q ^ 2) ht]
    · refine ⟨Y + 2 * X, t, ?_⟩
      linarith only [hXY, congrArg (fun q : ℤ => q ^ 2) ht]
  obtain ⟨z, t, he⟩ := hex
  have hz : z ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
    omega
  have ht : t ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
    have hd : (3 : ℤ) ∣ z ^ 2 := ⟨p, he.symm⟩
    obtain ⟨k, hk⟩ := (show Prime (3 : ℤ) by norm_num).dvd_of_dvd_pow hd
    rw [hk] at he
    have hdp : (3 : ℤ) ∣ (p : ℤ) := ⟨k ^ 2, by linarith only [he]⟩
    have := hp.eq_one_or_self_of_dvd 3 (by exact_mod_cast hdp)
    omega
  refine ⟨|z|, |t|, abs_pos.mpr hz, abs_pos.mpr ht, ?_⟩
  rwa [sq_abs, sq_abs]

private theorem axis_unique {p : ℕ} (hp : p.Prime) {x y u v : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : 3 * (p : ℤ) = x ^ 2 + 32 * y ^ 2)
    (huv : 3 * (p : ℤ) = u ^ 2 + 32 * v ^ 2) : x = u ∧ y = v := by
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have h₁ := mul_pos hx hv
  have h₂ := mul_pos hu hy
  have hprod : (x * v - u * y) * (x * v + u * y) =
      3 * (p : ℤ) * (v ^ 2 - y ^ 2) := by
    linear_combination y ^ 2 * huv - v ^ 2 * hxy
  -- The coefficient 32 makes even the sum of the cross-products smaller than p.
  have hbound : 32 * (x * v + u * y) ^ 2 ≤ (3 * (p : ℤ)) ^ 2 := by
    calc
      _ ≤ 32 * (x * v + u * y) ^ 2 + (x * u - 32 * y * v) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (x ^ 2 + 32 * y ^ 2) * (u ^ 2 + 32 * v ^ 2) := by ring
      _ = (3 * (p : ℤ)) ^ 2 := by rw [← hxy, ← huv, pow_two]
  have hsmall : x * v + u * y < (p : ℤ) := by
    apply (sq_lt_sq₀ (add_pos h₁ h₂).le hpz.le).mp
    linarith only [hbound, sq_pos_of_ne_zero hpz.ne']
  have hdet : x * v - u * y = 0 := by
    have hd : (p : ℤ) ∣ (x * v - u * y) * (x * v + u * y) :=
      ⟨3 * (v ^ 2 - y ^ 2), by rw [hprod]; ring⟩
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
    · exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    · exact (hsmall.not_ge (Int.le_of_dvd (add_pos h₁ h₂) h)).elim
  rw [hdet, zero_mul] at hprod
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod.symm).resolve_left (by positivity))
  have hvy : v = y := (sq_eq_sq₀ hv.le hy.le).mp heq
  rw [hvy] at hdet
  exact ⟨mul_right_cancel₀ hy.ne' (sub_eq_zero.mp hdet), hvy.symm⟩

theorem unique_axis {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hr : p % 8 = 3) :
    ∃! r : ℤ × ℤ, 0 < r.1 ∧ 0 < r.2 ∧ ((3*p : ℕ) : ℤ) = r.1^2 + 32*r.2^2 := by
  obtain ⟨u, v, hu, hv, huv⟩ := axis_exists hp h3 hr
  push_cast
  refine ⟨(u, v), ⟨hu, hv, huv⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  obtain ⟨hxu, hyv⟩ := axis_unique hp hx hy hu hv hxy huv
  exact Prod.ext hxu hyv

end TunnellPrime

#print axioms TunnellPrime.unique_axis
