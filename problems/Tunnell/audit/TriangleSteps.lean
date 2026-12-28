import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
An explicit sequence of positive rational right triangles of one fixed area.
The 2-adic norm of the hypotenuse doubles at each step. Given a positive
rational right triangle, its area need not be integral. Only Mathlib is used.
-/

namespace TriangleSteps

abbrev Sides := ℚ × ℚ × ℚ

def Good (S : ℚ) (t : Sides) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2 ∧
  t.1 * t.2.1 = 2 * S

def advance (t : Sides) : Sides :=
  let (a, b, c) := t
  let d := |a ^ 2 - b ^ 2|
  (d / (2*c), 2*a*b*c / d, (c ^ 4 + (2*a*b) ^ 2) / (2*c*d))

def orbit (t : Sides) : ℕ → Sides
  | 0 => t
  | i + 1 => advance (orbit t i)

noncomputable def size (c : ℚ) : ℝ := ‖(c : ℚ_[2])‖

private lemma norm_two : ‖(2 : ℚ_[2])‖ = 1/2 := by
  simpa using Padic.norm_p (p := 2)

/- Over the 2-adics two legs of the same norm cannot give a nonzero
   hypotenuse. A unit square plus one has norm 1/2, never a square norm. -/
private lemma unit_sum {u : ℚ_[2]} (hu : ‖u‖ = 1) : ‖u^2 + 1‖ = 1/2 := by
  let z : ℤ_[2] := ⟨u,hu.le⟩
  have hz : ‖z‖ = 1 := hu
  have hr : PadicInt.toZMod z = 1 :=
    (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _
      ((PadicInt.isUnit_iff.mpr hz).map PadicInt.toZMod).ne_zero
  have hm : ‖u - 1‖ < 1 := by
    change ‖z - 1‖ < 1
    rw [← PadicInt.not_isUnit_iff]
    intro h
    exact (h.map PadicInt.toZMod).ne_zero (by rw [map_sub,hr,map_one,sub_self])
  have hp : ‖u + 1‖ < 1 := by
    change ‖z + 1‖ < 1
    rw [← PadicInt.not_isUnit_iff]
    intro h
    exact (h.map PadicInt.toZMod).ne_zero (by rw [map_add,hr,map_one]; decide)
  have hpow := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (u-1) 0
  norm_num at hpow
  have hs : ‖u^2 - 1‖ < ‖(2 : ℚ_[2])‖ := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring,norm_mul,norm_two]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hpow.mp hm) (norm_nonneg _)) (by linarith)
  rw [show u^2 + 1 = (u^2 - 1) + 2 by ring,Padic.add_eq_max_of_ne hs.ne,
    max_eq_right hs.le,norm_two]

private lemma leg_norms {x y z : ℚ_[2]} (hy : y ≠ 0) (ht : x^2 + y^2 = z^2) :
    ‖x^2-y^2‖ = ‖z‖^2 ∧ ‖x*y‖ ≤ ‖z‖^2 := by
  have hd : ‖x‖ ≠ ‖y‖ := by
    intro he
    have hu : ‖x/y‖ = 1 := by rw [norm_div,he,div_self (norm_ne_zero_iff.mpr hy)]
    have hs := unit_sum hu
    have hq : (x/y)^2 + 1 = (z/y)^2 := by field_simp; linear_combination ht
    rw [hq,norm_pow] at hs
    have hlt : ‖z/y‖ < 1 := by nlinarith
    have hle := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (z/y) 0
    norm_num at hle
    rw [← norm_div] at hle
    nlinarith [hle.mp hlt,norm_nonneg (z/y)]
  have hsq : ‖x^2‖ ≠ ‖y^2‖ := by
    rw [norm_pow,norm_pow]
    exact fun he => hd (by nlinarith [norm_nonneg x,norm_nonneg y])
  have hneg : ‖x^2‖ ≠ ‖-(y^2)‖ := by rwa [norm_neg]
  rw [← norm_pow,← ht,Padic.add_eq_max_of_ne hsq,sub_eq_add_neg,
    Padic.add_eq_max_of_ne hneg,norm_neg,norm_mul,norm_pow,norm_pow]
  exact ⟨rfl,by nlinarith [sq_nonneg (‖x‖-‖y‖),le_max_left (‖x‖^2) (‖y‖^2),
    le_max_right (‖x‖^2) (‖y‖^2)]⟩

private lemma new_norm {x y z d : ℚ_[2]} (hz : z ≠ 0)
    (hd : ‖d‖ = ‖z‖^2) (hp : ‖x*y‖ ≤ ‖z‖^2) :
    ‖(z^4+(2*x*y)^2)/(2*z*d)‖ = 2*‖z‖ := by
  have hpos := norm_pos_iff.mpr hz
  have hsmall : ‖2*x*y‖ < ‖z‖^2 := by
    rw [mul_assoc,norm_mul,norm_two]
    nlinarith
  have hlt : ‖(2*x*y)^2‖ < ‖z^4‖ := by
    rw [norm_pow,norm_pow,show ‖z‖^4 = (‖z‖^2)^2 by ring]
    exact pow_lt_pow_left₀ hsmall (norm_nonneg _) (by decide)
  rw [norm_div,Padic.add_eq_max_of_ne hlt.ne',max_eq_left hlt.le,norm_pow,
    norm_mul,norm_mul,norm_two,hd]
  field_simp

theorem advance_spec {S : ℚ} {t : Sides} (ht : Good S t) :
    Good S (advance t) ∧ size (advance t).2.2 = 2 * size t.2.2 := by
  rcases t with ⟨a,b,c⟩
  change 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2=c^2 ∧ a*b=2*S at ht
  obtain ⟨ha,hb,hc,htri,har⟩ := ht
  let d := |a^2-b^2|
  have hcz : (c : ℚ_[2]) ≠ 0 := by exact_mod_cast hc.ne'
  obtain ⟨hd0,hp⟩ := leg_norms (x := (a:ℚ_[2])) (z := (c:ℚ_[2]))
    (y := (b:ℚ_[2])) (by exact_mod_cast hb.ne') (by exact_mod_cast htri)
  have hd : ‖(d:ℚ_[2])‖ = ‖(c:ℚ_[2])‖^2 := by
    unfold d
    rcases le_total 0 (a^2-b^2) with h|h
    · rw [abs_of_nonneg h,Rat.cast_sub,Rat.cast_pow,Rat.cast_pow,hd0]
    · rw [abs_of_nonpos h,Rat.cast_neg,norm_neg,Rat.cast_sub,Rat.cast_pow,Rat.cast_pow,hd0]
  have hpos : 0 < d := by
    refine lt_of_le_of_ne (abs_nonneg _) ?_
    intro h
    have h0 : d = 0 := h.symm
    rw [h0,Rat.cast_zero,norm_zero] at hd
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcz)).ne hd
  have hsq : d^2 = c^4 - (2*a*b)^2 := by
    unfold d
    rw [sq_abs,show c^4 = (c^2)^2 by ring,← htri]
    ring
  change Good S (d/(2*c),2*a*b*c/d,(c^4+(2*a*b)^2)/(2*c*d)) ∧
    size ((c^4+(2*a*b)^2)/(2*c*d)) = 2 * size c
  constructor
  · refine ⟨by dsimp; positivity,by dsimp; positivity,by dsimp; positivity,?_,?_⟩
    · dsimp
      field_simp
      linear_combination (d^2 + c^4 - (2*a*b)^2) * hsq
    · dsimp
      rw [← har]
      field_simp
  · unfold size
    push_cast
    exact new_norm hcz hd hp

theorem orbit_spec {S : ℚ} {t : Sides} (ht : Good S t) (i : ℕ) :
    Good S (orbit t i) ∧ size (orbit t i).2.2 = 2^i * size t.2.2 := by
  induction i with
  | zero => simpa [orbit] using ht
  | succ i ih =>
    obtain ⟨hg,he⟩ := advance_spec ih.1
    rw [orbit,he,ih.2,pow_succ]
    exact ⟨hg,by ring⟩

theorem distinct_hypotenuses {S : ℚ} {t : Sides} (ht : Good S t) :
    Function.Injective (fun i => (orbit t i).2.2) := by
  have hmono : StrictMono (fun i => size (orbit t i).2.2) := by
    apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨hg,_⟩ := orbit_spec ht i
    have hpos : 0 < size (orbit t i).2.2 :=
      norm_pos_iff.mpr (by exact_mod_cast hg.2.2.1.ne')
    change size (orbit t i).2.2 < size (advance (orbit t i)).2.2
    rw [(advance_spec hg).2]
    linarith
  exact fun _ _ he => hmono.injective (congrArg size he)

theorem infinitely_many {S : ℚ} {t : Sides} (ht : Good S t) :
    Set.Infinite {c : ℚ | ∃ a b : ℚ, Good S (a,b,c)} := by
  apply (Set.infinite_range_of_injective (distinct_hypotenuses ht)).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨_,_,(orbit_spec ht i).1⟩

end TriangleSteps

#print axioms TriangleSteps.advance_spec
#print axioms TriangleSteps.orbit_spec
#print axioms TriangleSteps.distinct_hypotenuses
#print axioms TriangleSteps.infinitely_many
