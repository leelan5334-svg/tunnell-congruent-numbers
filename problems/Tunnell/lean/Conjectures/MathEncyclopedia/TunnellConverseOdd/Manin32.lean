import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyBasic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Odd modular symbols of level 32. Only the difference law on a matrix
of determinant one is needed. The three free entries have indices 3, 4, 8.
We derive the table by the triangles with vertices 0, 1/t, 1/(t+1).
-/

namespace Farey

structure Symbol32 (J : ℚ → ℂ) : Prop where
  odd : ∀ x : ℚ, J (-x) = -J x
  per : ∀ z : ℤ, J z = J 0
  rep : ∀ {a c r b t : ℤ}, c ≠ 0 → b ≠ 0 → a*b-r*c = 1 →
    t ≠ 0 → 32 ∣ c-t*b → J (fr a c) - J (fr r b) = J (fr 1 t)

def μ (J : ℚ → ℂ) (t : ℤ) := J (fr 1 t)

def cusp4 (t : ℤ) : ℤ := if t % 16 = 4 then 1 else if t % 16 = 12 then -1 else 0
def cusp8 (t : ℤ) : ℤ := if t % 32 = 8 then 1 else if t % 32 = 24 then -1 else 0

def core32 (t : ℤ) : ℤ :=
  if t % 32 ∈ ([3,5,6,10,11,12,13] : List ℤ) then 1
  else if t % 32 ∈ ([19,20,21,22,26,27,29] : List ℤ) then -1 else 0

def period32 (t : ℤ) : ℤ := 2 * core32 t + cusp4 t + cusp8 t

namespace Symbol32

variable {J : ℚ → ℂ} (h : Symbol32 J)
include h

lemma zero : J 0 = 0 := by
  have hz := h.odd 0
  rw [neg_zero] at hz
  linear_combination hz / 2

lemma mu_zero : μ J 0 = 0 := by simp [μ,fr,h.zero]

lemma mu_one : μ J 1 = 0 := by rw [μ,fr_one,h.per,h.zero]

lemma mu_neg (t : ℤ) : μ J (-t) = -μ J t := by rw [μ,fr_neg_den,h.odd]; rfl

lemma mu_aux {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hd : 32 ∣ u-v) : μ J u = μ J v := by
  have hh := h.rep (a := 1) (r := 0) (b := 1) (t := v) hu (by decide)
    (by ring) hv (by simpa using hd)
  rw [fr_zero,h.zero,sub_zero] at hh
  exact hh

lemma mu_thirty_two : μ J 32 = 0 := by
  have he := h.mu_aux (u := 32) (v := -32) (by decide) (by decide) (by decide)
  rw [h.mu_neg] at he
  linear_combination he / 2

lemma edge {a c r b t : ℤ} (hc : c ≠ 0) (hb : b ≠ 0) (hd : a*b-r*c = 1)
    (ht : 32 ∣ c-t*b) : J (fr a c) - J (fr r b) = μ J t := by
  by_cases hn : t = 0
  · subst t
    rw [h.mu_zero,← h.mu_thirty_two]
    apply h.rep hc hb hd (by decide)
    simpa only [zero_mul,sub_zero] using dvd_sub ht (dvd_mul_right 32 b)
  exact h.rep hc hb hd hn ht

lemma mu_congr {u v : ℤ} (hd : 32 ∣ u-v) : μ J u = μ J v := by
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · rw [hv]
    rw [h.mu_zero,← h.mu_thirty_two]
    exact h.mu_aux (by decide) hv (by omega)
  have hh := h.edge (a := 1) (r := 0) (b := 1) (t := v) hu (by decide)
    (by ring) (by simpa using hd)
  rw [fr_zero,h.zero,sub_zero] at hh
  exact hh

lemma triangle {i t : ℤ} (hi : 0 < i)
    (ht : 32 ∣ i - t*(i+1) ∨ 32 ∣ i+1 - t*i) :
    μ J i = μ J (i+1) + μ J t := by
  have he : Edge 1 i 1 (i+1) := ⟨hi,by omega,by ring⟩
  rcases ht with ht|ht
  · have H := h.edge he.pos.ne' he.pos'.ne' he.det ht
    exact (sub_eq_iff_eq_add'.mp H)
  · have H := h.edge he.flip.pos.ne' he.flip.pos'.ne' he.flip.det ht
    rw [fr_neg,fr_neg,h.odd,h.odd,neg_sub_neg] at H
    exact sub_eq_iff_eq_add'.mp H

lemma mu_sixteen : μ J 16 = 0 := by
  have he := h.mu_congr (u := 16) (v := -16) (by decide)
  rw [h.mu_neg] at he
  linear_combination he / 2

set_option maxHeartbeats 3200000 in
lemma table_small {t : ℤ} (hl : -15 ≤ t) (hu : t ≤ 16) :
    μ J t = (core32 t : ℂ) * μ J 3 + (cusp4 t : ℂ) * μ J 4 + (cusp8 t : ℂ) * μ J 8 := by
  have t1 := h.triangle (i := 1) (t := 2) (by decide) (by decide)
  have t2 := h.triangle (i := 2) (t := -10) (by decide) (by decide)
  have t3 := h.triangle (i := 3) (t := 12) (by decide) (by decide)
  have t4 := h.triangle (i := 4) (t := -12) (by decide) (by decide)
  have t7 := h.triangle (i := 7) (t := -8) (by decide) (by decide)
  have t8 := h.triangle (i := 8) (t := 8) (by decide) (by decide)
  have t9 := h.triangle (i := 9) (t := -6) (by decide) (by decide)
  have t10 := h.triangle (i := 10) (t := -2) (by decide) (by decide)
  have t12 := h.triangle (i := 12) (t := -4) (by decide) (by decide)
  have t14 := h.triangle (i := 14) (t := -14) (by decide) (by decide)
  have t15 := h.triangle (i := 15) (t := 16) (by decide) (by decide)
  norm_num only [h.mu_neg] at t1 t2 t3 t4 t7 t8 t9 t10 t12 t14 t15
  have e2 : μ J 2 = 0 := by linear_combination (h.mu_one - t1) / 2
  have e10 : μ J 10 = μ J 3 := by linear_combination t2 - e2
  have e12 : μ J 12 = μ J 3 - μ J 4 := by linear_combination -t3
  have e5 : μ J 5 = μ J 3 := by linear_combination -t4 + e12
  have e7 : μ J 7 = 0 := by linear_combination t7
  have e9 : μ J 9 = 0 := by linear_combination -t8
  have e6 : μ J 6 = μ J 3 := by linear_combination t9 - e9 + e10
  have e11 : μ J 11 = μ J 3 := by linear_combination -t10 + e10 + e2
  have e13 : μ J 13 = μ J 3 := by linear_combination -t12 + e12
  have e15 : μ J 15 = 0 := by linear_combination t15 + 2 * h.mu_sixteen
  have e14 : μ J 14 = 0 := by linear_combination (t14 + e15) / 2
  interval_cases t <;>
    norm_num [h.mu_neg,h.mu_zero,h.mu_one,h.mu_sixteen,core32,cusp4,cusp8,
      e2,e5,e6,e7,e9,e10,e11,e12,e13,e14,e15] <;> ring

lemma table (t : ℤ) :
    μ J t = (core32 t : ℂ) * μ J 3 + (cusp4 t : ℂ) * μ J 4 + (cusp8 t : ℂ) * μ J 8 := by
  let s := (t+15) % 32 - 15
  have hs : 32 ∣ t-s := by unfold s; omega
  have h32 : s % 32 = t % 32 := by omega
  have h16 : s % 16 = t % 16 := by omega
  have hl : -15 ≤ s := by unfold s; omega
  have hu : s ≤ 16 := by unfold s; omega
  rw [h.mu_congr hs,h.table_small hl hu]
  unfold core32 cusp4 cusp8
  rw [h32,h16]

end Symbol32

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
