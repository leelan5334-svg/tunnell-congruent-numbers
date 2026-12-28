import Mathlib.Tactic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Integral representatives of rational cusps. A positive edge is oriented
from its larger endpoint to its smaller one. The determinant is exactly one.
-/

namespace Farey

def fr (a c : ℤ) : ℚ := (a : ℚ) / c

@[simp] lemma fr_zero (c : ℤ) : fr 0 c = 0 := by simp [fr]
@[simp] lemma fr_one (a : ℤ) : fr a 1 = a := by simp [fr]
@[simp] lemma fr_neg (a c : ℤ) : fr (-a) c = -fr a c := by simp [fr,neg_div]
@[simp] lemma fr_neg_den (a c : ℤ) : fr a (-c) = -fr a c := by simp [fr,div_neg]
@[simp] lemma fr_self (x : ℚ) : fr x.num x.den = x := by simpa [fr] using x.num_div_den

lemma fr_mul {p : ℤ} (hp : p ≠ 0) (a c : ℤ) : fr (p*a) (p*c) = fr a c := by
  simp only [fr,Int.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast hp)

lemma fr_add {c : ℤ} (hc : c ≠ 0) (a z : ℤ) : fr (a+z*c) c = fr a c + z := by
  unfold fr
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ (by exact_mod_cast hc)]

lemma fr_num_den {a c : ℤ} (hc : 0 < c) (h : IsCoprime a c) :
    (fr a c).num = a ∧ ((fr a c).den : ℤ) = c := by
  have ha : Nat.Coprime a.natAbs c.natAbs := Int.isCoprime_iff_gcd_eq_one.mp h
  exact ⟨Rat.num_div_eq_of_coprime hc ha,Rat.den_div_eq_of_coprime hc ha⟩

structure Edge (a c r b : ℤ) : Prop where
  pos : 0 < c
  pos' : 0 < b
  det : a*b-r*c = 1

namespace Edge
variable {a c r b : ℤ} (h : Edge a c r b)

include h

lemma flip : Edge (-r) b (-a) c :=
  ⟨h.pos',h.pos,by linear_combination h.det⟩

lemma left : IsCoprime a c := ⟨b,-r,by linear_combination h.det⟩

lemma right : IsCoprime r b := ⟨-c,a,by linear_combination h.det⟩

lemma coprime : IsCoprime c b := ⟨-r,a,by linear_combination h.det⟩

lemma parity : b % 2 = 1 ∨ c % 2 = 1 := by
  by_contra! H
  have hb : b % 2 = 0 := by omega
  have hc : c % 2 = 0 := by omega
  have hd : (a*b-r*c) % 2 = 0 := by rw [Int.sub_emod,Int.mul_emod,Int.mul_emod r,hb,hc]; norm_num
  rw [h.det] at hd
  contradiction

lemma width : fr a c - fr r b = 1 / ((c : ℚ)*b) := by
  have hc : (c : ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast h.pos'.ne'
  unfold fr
  field_simp
  have hd : (a : ℚ)*b-(r : ℚ)*c = 1 := by exact_mod_cast h.det
  linear_combination hd

lemma lt : fr r b < fr a c := by
  rw [← sub_pos,h.width]
  have hc := h.pos
  have hb := h.pos'
  positivity

lemma mediant_left : Edge a c (a+r) (c+b) :=
  ⟨h.pos,add_pos h.pos h.pos',by linear_combination h.det⟩

lemma mediant_right : Edge (a+r) (c+b) r b :=
  ⟨add_pos h.pos h.pos',h.pos',by linear_combination h.det⟩

end Edge

lemma smaller_edge {a c : ℤ} (hc : 1 < c) (ha : IsCoprime a c) :
    ∃ r b : ℤ, Edge a c r b ∧ b < c := by
  obtain ⟨s,t,h⟩ := ha
  let b := s % c
  let r := -t - a * (s / c)
  have H : a*b-r*c = 1 := by
    unfold r b
    linear_combination h + a * (Int.emod_add_mul_ediv s c)
  have hb : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have hn : b ≠ 0 := by
    intro hz
    have hd : c ∣ 1 := ⟨-r, by rw [hz] at H; linear_combination -H⟩
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hd
    omega
  exact ⟨r,b,⟨by omega,by omega,H⟩,Int.emod_lt_of_pos _ (by omega)⟩

/-- Integer values and differences across neighboring cusps determine a function. -/
theorem induction (P : ℚ → Prop) (base : ∀ a : ℤ, P (a : ℚ))
    (step : ∀ {a c r b : ℤ}, Edge a c r b → P (fr r b) → P (fr a c))
    (x : ℚ) : P x := by
  suffices H : ∀ n : ℕ, ∀ y : ℚ, y.den = n → P y from H _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    have hp := y.den_pos
    by_cases hd : y.den = 1
    · rw [← fr_self y,hd]
      simpa using base y.num
    have H : IsCoprime y.num (y.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using y.reduced
    obtain ⟨r,b,he,hb⟩ := smaller_edge (by omega) H
    rw [← fr_self y]
    apply step he
    have hden := (fr_num_den he.pos' he.right).2
    exact ih (fr r b).den (by omega) _ rfl

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
