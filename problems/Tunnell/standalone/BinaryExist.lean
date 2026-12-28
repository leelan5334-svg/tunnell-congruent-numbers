import Mathlib

/-! Binary representations for the prime classes 3 and 5 modulo 8. -/

namespace TunnellPrime

private theorem diff_sq_lt {p : ℕ} (hp : p.Prime) (a b : Fin (p.sqrt + 1)) :
    ((a.val : ℤ) - b.val) ^ 2 < (p : ℤ) := by
  have hlt : p.sqrt ^ 2 < p := (Nat.sqrt_le' p).lt_of_ne (by
    intro h
    exact Nat.Prime.not_prime_pow (x := p.sqrt) (n := 2) le_rfl (by rwa [h]))
  have hcast : (p.sqrt : ℤ) ^ 2 < p := by exact_mod_cast hlt
  have hl : 0 ≤ (p.sqrt : ℤ) - ((a.val : ℤ) - b.val) := by omega
  have hr : 0 ≤ (p.sqrt : ℤ) + ((a.val : ℤ) - b.val) := by omega
  nlinarith only [hcast, mul_nonneg hl hr]

/-- A collision in the square grid supplies a positive multiple of `p` below `3p`. -/
private theorem small_multiple {p : ℕ} (hp : p.Prime) (h : p % 8 = 3) :
    ∃ X Y : ℤ, (p : ℤ) ∣ X ^ 2 + 2 * Y ^ 2 ∧
      0 < X ^ 2 + 2 * Y ^ 2 ∧ X ^ 2 + 2 * Y ^ 2 < 3 * (p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr (Or.inr h)
  let f : Fin (p.sqrt + 1) × Fin (p.sqrt + 1) → ZMod p :=
    fun z => (z.1.val : ZMod p) - t * z.2.val
  have hc : Fintype.card (ZMod p) <
      Fintype.card (Fin (p.sqrt + 1) × Fin (p.sqrt + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let X : ℤ := (a.val : ℤ) - c.val
  let Y : ℤ := (b.val : ℤ) - d.val
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · have heq : (X : ZMod p) = t * (Y : ZMod p) := by
      change (a.val : ZMod p) - t * b.val = (c.val : ZMod p) - t * d.val at he
      dsimp [X, Y]
      push_cast
      linear_combination he
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [heq, mul_pow, show t ^ 2 = -2 by simpa only [pow_two] using ht.symm]
    ring
  · have hn : X ≠ 0 ∨ Y ≠ 0 := by
      by_contra! hz
      dsimp [X, Y] at hz
      have hac : a.val = c.val := by exact_mod_cast sub_eq_zero.mp hz.1
      have hbd : b.val = d.val := by exact_mod_cast sub_eq_zero.mp hz.2
      exact hne (Prod.ext (Fin.ext hac) (Fin.ext hbd))
    rcases hn with hx | hy
    · linarith only [sq_pos_of_ne_zero hx, sq_nonneg Y]
    · linarith only [sq_pos_of_ne_zero hy, sq_nonneg X]
  · dsimp [X, Y]
    linarith only [diff_sq_lt hp a c, diff_sq_lt hp b d]

private theorem two_rep {p : ℕ} (hp : p.Prime) (h : p % 8 = 3) :
    ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2 := by
  obtain ⟨X, Y, ⟨k, hk⟩, hlo, hhi⟩ := small_multiple hp h
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hk₀ : 0 < k := by
    apply (mul_lt_mul_iff_right₀ hp').mp
    rwa [mul_zero, ← hk]
  have hk₃ : k < 3 := by
    apply (mul_lt_mul_iff_right₀ hp').mp
    rwa [← hk, mul_comm (p : ℤ)]
  interval_cases k
  · exact ⟨Y, X, by linarith only [hk]⟩
  · have hd : (2 : ℤ) ∣ X ^ 2 := ⟨(p : ℤ) - Y ^ 2, by linarith only [hk]⟩
    obtain ⟨z, hz⟩ := Int.prime_two.dvd_of_dvd_pow hd
    rw [hz] at hk
    exact ⟨z, Y, by linarith only [hk]⟩

private theorem four_rep {p : ℕ} (hp : p.Prime) (h : p % 8 = 5) :
    ∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + y ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hodd : ¬Even (a ^ 2 + b ^ 2) := by rw [hab, Nat.even_iff]; omega
  rw [Nat.even_add, Nat.even_pow' (by decide : 2 ≠ 0), Nat.even_pow' (by decide : 2 ≠ 0)] at hodd
  have he : Even a ∨ Even b := by tauto
  have hab' : (p : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hab.symm
  rcases he with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, b, ?_⟩
    rw [hab', hk]
    push_cast
    ring
  · refine ⟨k, a, ?_⟩
    rw [hab', hk]
    push_cast
    ring

theorem binary_exists {p d : ℕ} (hp : p.Prime)
    (hr : (d = 2 ∧ p % 8 = 3) ∨ (d = 4 ∧ p % 8 = 5)) :
    ∃ x y : ℤ, (p : ℤ) = (d : ℤ) * x ^ 2 + y ^ 2 := by
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact two_rep hp h
  · exact four_rep hp h

end TunnellPrime

#print axioms TunnellPrime.binary_exists
