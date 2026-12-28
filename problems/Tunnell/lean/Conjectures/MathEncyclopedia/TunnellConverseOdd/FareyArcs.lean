import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyBasic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Open determinant-one intervals. Numerators are allowed to be negative.
The two positive integral coordinates of a rational in an interval
control finiteness, and make it possible to compare neighboring rationals.
-/

namespace Farey

lemma fr_lt {a c r b : ℤ} (hc : 0 < c) (hb : 0 < b) :
    fr a c < fr r b ↔ a*b < r*c := by
  unfold fr
  rw [div_lt_div_iff₀ (by exact_mod_cast hc) (by exact_mod_cast hb)]
  norm_cast

lemma fr_eq {a c r b : ℤ} (hc : 0 < c) (hb : 0 < b) :
    fr a c = fr r b ↔ a*b = r*c := by
  unfold fr
  rw [div_eq_div_iff (by exact_mod_cast hc.ne') (by exact_mod_cast hb.ne')]
  norm_cast

structure Arc where
  a : ℤ
  c : ℤ
  r : ℤ
  b : ℤ

namespace Arc

lemma ext {s t : Arc} (ha : s.a = t.a) (hc : s.c = t.c) (hr : s.r = t.r) (hb : s.b = t.b) :
    s = t := by cases s; cases t; simp_all

def Inside (s : Arc) (x : ℚ) : Prop :=
  Edge s.a s.c s.r s.b ∧ fr s.r s.b < x ∧ x < fr s.a s.c

def U (s : Arc) (j N : ℤ) := s.b*j - s.r*N
def V (s : Arc) (j N : ℤ) := s.a*N - s.c*j

theorem inside_fr (s : Arc) (j : ℤ) {N : ℤ} (hN : 0 < N) :
    s.Inside (fr j N) ↔ Edge s.a s.c s.r s.b ∧ 0 < s.U j N ∧ 0 < s.V j N := by
  unfold Inside U V
  refine and_congr_right fun he => ?_
  rw [fr_lt he.pos' hN,fr_lt hN he.pos,sub_pos,sub_pos,mul_comm s.b,mul_comm s.c]

lemma uv_c {s : Arc} (he : Edge s.a s.c s.r s.b) (j N : ℤ) :
    s.c * s.U j N + s.b * s.V j N = N := by
  unfold U V
  linear_combination N*he.det

lemma uv_a {s : Arc} (he : Edge s.a s.c s.r s.b) (j N : ℤ) :
    s.a * s.U j N + s.r * s.V j N = j := by
  unfold U V
  linear_combination j*he.det

lemma bounds {s : Arc} {j N : ℤ} (hN : 0 < N) (h : s.Inside (fr j N)) :
    s.c + s.b ≤ N ∧ s.U j N ≤ N ∧ s.V j N ≤ N := by
  obtain ⟨he,hu,hv⟩ := (s.inside_fr j hN).mp h
  have hu' : 1 ≤ s.U j N := by omega
  have hv' : 1 ≤ s.V j N := by omega
  have hc := he.pos
  have hb := he.pos'
  have hh := uv_c he j N
  constructor
  · nlinarith
  constructor <;> nlinarith [show 1 ≤ s.c by omega,show 1 ≤ s.b by omega]

def packed (j N : ℤ) (s : Arc) := (s.c,s.b,s.U j N,s.V j N)

lemma packed_injective (j : ℤ) {N : ℤ} (hN : 0 < N) : Function.Injective (packed j N) := by
  intro s t h
  simp only [packed,U,V,Prod.mk.injEq] at h
  obtain ⟨hc,hb,hu,hv⟩ := h
  rw [hc] at hv
  rw [hb] at hu
  exact ext (mul_right_cancel₀ hN.ne' (by omega)) hc (mul_right_cancel₀ hN.ne' (by omega)) hb

lemma finite_inside_fr (j : ℤ) {N : ℤ} (hN : 0 < N) :
    {s : Arc | s.Inside (fr j N)}.Finite := by
  let t := Set.Icc (1:ℤ) N
  have h : t.Finite := Set.finite_Icc _ _
  refine Set.Finite.of_injOn (f := packed j N) ?_ (packed_injective j hN).injOn
    (h.prod (h.prod (h.prod h)))
  intro s hs
  have H := bounds hN hs
  obtain ⟨he,hu,hv⟩ := (s.inside_fr j hN).mp hs
  have hc := he.pos
  have hb := he.pos'
  change (1 ≤ s.c ∧ s.c ≤ N) ∧ (1 ≤ s.b ∧ s.b ≤ N) ∧
    (1 ≤ s.U j N ∧ s.U j N ≤ N) ∧ (1 ≤ s.V j N ∧ s.V j N ≤ N)
  omega

lemma finite_inside (x : ℚ) : {s : Arc | s.Inside x}.Finite := by
  rw [← fr_self x]
  exact finite_inside_fr _ (by exact_mod_cast x.den_pos)

def flip (s : Arc) : Arc := ⟨-s.r,s.b,-s.a,s.c⟩

@[simp] lemma flip_flip (s : Arc) : s.flip.flip = s := by cases s; simp [flip]

@[simp] lemma flip_inside (s : Arc) (x : ℚ) : s.flip.Inside (-x) ↔ s.Inside x := by
  have H : Edge s.flip.a s.flip.c s.flip.r s.flip.b ↔ Edge s.a s.c s.r s.b := by
    exact ⟨fun h => by simpa only [flip_flip] using
      (show Edge s.flip.flip.a s.flip.flip.c s.flip.flip.r s.flip.flip.b from h.flip),
      fun h => h.flip⟩
  rw [Inside,Inside,H]
  simp only [flip,fr_neg,neg_lt_neg_iff]
  tauto

def shift (z : ℤ) (s : Arc) : Arc := ⟨s.a+z*s.c,s.c,s.r+z*s.b,s.b⟩

@[simp] lemma shift_back (z : ℤ) (s : Arc) : shift (-z) (shift z s) = s := by
  cases s
  simp [shift]

lemma shift_inside (z : ℤ) {x : ℚ} {s : Arc} (h : s.Inside x) :
    (shift z s).Inside (x+z) := by
  obtain ⟨he,h₁,h₂⟩ := h
  unfold Inside
  simp only [shift,fr_add he.pos.ne',fr_add he.pos'.ne',add_lt_add_iff_right]
  exact ⟨⟨he.pos,he.pos',by linear_combination he.det⟩,h₁,h₂⟩

end Arc
end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
