import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyArcs

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The jump of the Farey interval count across an edge. The interval that
starts contributing must have the other vertex as its left endpoint.
-/

namespace Farey

def stepArc (a c r b j : ℤ) : Arc := ⟨a-j*r,c-j*b,r,b⟩

lemma stepArc_inj {a c r b : ℤ} (hb : 0 < b) :
    Function.Injective (stepArc a c r b) := by
  intro i j hij
  have he : c-i*b = c-j*b := congrArg Arc.c hij
  exact mul_right_cancel₀ hb.ne' (by omega)

namespace Edge
variable {a c r b : ℤ} (he : Edge a c r b)
include he

lemma enter {s : Arc} (hx : s.Inside (fr a c)) (hy : ¬ s.Inside (fr r b)) :
    ∃ j : ℤ, 0 < j ∧ j*b < c ∧ stepArc a c r b j = s := by
  have hs := hx.1
  have ht : fr r b ≤ fr s.r s.b := by
    by_contra! h
    exact hy ⟨hs,h,he.lt.trans hx.2.2⟩
  have hb : fr r b = fr s.r s.b := by
    refine ht.eq_or_lt.resolve_right fun h => ?_
    have hi := (fr_lt he.pos' hs.pos').mp h
    have hi' : 1 ≤ s.r*b - r*s.b := by omega
    have H : s.b = b*s.U a c + c*(s.r*b - r*s.b) := by
      unfold Arc.U
      linear_combination -s.b*he.det
    have hu := ((s.inside_fr a he.pos).mp hx).2.1
    have hn := (Arc.bounds he.pos hx).1
    have hc := he.pos
    nlinarith [hs.pos,mul_pos he.pos' hu]
  obtain ⟨hr,hb'⟩ := fr_num_den he.pos' he.right
  obtain ⟨hsr,hsb⟩ := fr_num_den hs.pos' hs.right
  rw [hb] at hr hb'
  have hr' := hsr.symm.trans hr
  have hb'' := hsb.symm.trans hb'
  have hi : s.U a c = 1 := by unfold Arc.U; rw [hr',hb'',mul_comm b,he.det]
  have hv := ((s.inside_fr a he.pos).mp hx).2.2
  have h1 := Arc.uv_a hs a c
  have h2 := Arc.uv_c hs a c
  rw [hi,mul_one,hr',mul_comm r] at h1
  rw [hi,mul_one,hb'',mul_comm b] at h2
  refine ⟨_,hv,by have := hs.pos; omega,Arc.ext ?_ ?_ hr'.symm hb''.symm⟩
  · change a - s.V a c * r = s.a
    omega
  · change c - s.V a c * b = s.c
    omega

lemma step {j : ℤ} (hj : 0 < j) (hj' : j*b < c) :
    (stepArc a c r b j).Inside (fr a c) ∧ ¬ (stepArc a c r b j).Inside (fr r b) := by
  constructor
  · rw [Arc.inside_fr _ _ he.pos]
    simp only [stepArc,Arc.U,Arc.V]
    refine ⟨⟨by omega,he.pos',by linear_combination he.det⟩,?_,?_⟩
    · rw [mul_comm b,he.det]
      decide
    · have hh : (a-j*r)*c-(c-j*b)*a = j := by linear_combination j*he.det
      rwa [hh]
  · exact fun h => (lt_irrefl (fr r b)) h.2.1

end Edge

def cover (x : ℚ) := {s : Arc | s.Inside x ∧ 32 ∣ s.c}

noncomputable def W (x : ℚ) : ℚ := (cover x).ncard
noncomputable def Wminus (x : ℚ) : ℚ := W x - W (-x)

lemma cover_finite (x : ℚ) : (cover x).Finite := (Arc.finite_inside x).subset (fun _ h => h.1)

lemma W_periodic (x : ℚ) (z : ℤ) : W (x+z) = W x := by
  unfold W
  congr 1
  symm
  refine Set.ncard_congr (fun s _ => Arc.shift z s)
    (fun _ hs => ⟨Arc.shift_inside z hs.1,hs.2⟩) ?_ ?_
  · intro s t _ _ h
    simpa only [Arc.shift_back] using congrArg (Arc.shift (-z)) h
  · intro t ht
    have HH := Arc.shift_inside (-z) ht.1
    rw [Int.cast_neg,add_neg_cancel_right] at HH
    exact ⟨_,⟨HH,ht.2⟩,by simpa using Arc.shift_back (-z) t⟩

lemma Wzero : W 0 = 0 := by
  have H : cover 0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro s hs
    have hi : s.Inside (fr 0 1) := by rw [fr_zero]; exact hs.1
    have hh := (Arc.bounds (by decide : (0:ℤ) < 1) hi).1
    have := hi.1.pos
    have := hi.1.pos'
    omega
  simp [W,H]

lemma Wminus_odd (x : ℚ) : Wminus (-x) = -Wminus x := by simp [Wminus]

lemma Wminus_periodic (x : ℚ) (z : ℤ) : Wminus (x+z) = Wminus x := by
  unfold Wminus
  rw [W_periodic,neg_add,← Int.cast_neg,W_periodic]

noncomputable def progN (c b : ℤ) : ℚ :=
  Set.ncard {j : ℤ | 0 < j ∧ j*b < c ∧ 32 ∣ c-j*b}

noncomputable def progA (c b : ℤ) : ℚ :=
  Set.ncard {j : ℤ | 0 < j ∧ j*b < c ∧ 32 ∣ b}

noncomputable def progH (c b : ℤ) : ℚ := progN c b - progA c b

lemma entry_ncard {a c r b : ℤ} (h : Edge a c r b) :
    ((cover (fr a c) \ cover (fr r b)).ncard : ℚ) = progN c b := by
  unfold progN
  congr 1
  symm
  refine Set.ncard_congr (fun j _ => stepArc a c r b j) ?_
    (fun _ _ _ _ hij => stepArc_inj h.pos' hij) ?_
  · intro j hj
    have H := h.step hj.1 hj.2.1
    exact ⟨⟨H.1,hj.2.2⟩,fun hy => H.2 hy.1⟩
  · rintro s ⟨⟨hx,hc⟩,hy⟩
    obtain ⟨j,hj,hj',rfl⟩ := h.enter hx (fun h' => hy ⟨h',hc⟩)
    exact ⟨j,⟨hj,hj',hc⟩,rfl⟩

lemma exit_ncard {a c r b : ℤ} (h : Edge a c r b) :
    ((cover (fr r b) \ cover (fr a c)).ncard : ℚ) = progA b c := by
  unfold progA
  congr 1
  symm
  refine Set.ncard_congr (fun j _ => (stepArc (-r) b (-a) c j).flip) ?_ ?_ ?_
  · intro j hj
    have H := h.flip.step hj.1 hj.2.1
    rw [fr_neg,fr_neg] at H
    let s := stepArc (-r) b (-a) c j
    have hx : s.flip.Inside (fr r b) := by
      rw [← Arc.flip_inside s.flip,Arc.flip_flip]
      exact H.1
    refine ⟨⟨hx,hj.2.2⟩,fun hy => H.2 ?_⟩
    have hh := (s.flip.flip_inside (fr a c)).mpr hy.1
    rwa [Arc.flip_flip] at hh
  · intro i j _ _ hij
    apply stepArc_inj (a := -r) (c := b) (r := -a) h.pos
    simpa only [Arc.flip_flip] using congrArg Arc.flip hij
  · rintro s ⟨⟨hx,hc⟩,hy⟩
    have h1 : s.flip.Inside (fr (-r) b) := by rwa [fr_neg,Arc.flip_inside]
    have h2 : ¬ s.flip.Inside (fr (-a) c) := by
      rw [fr_neg,Arc.flip_inside]
      exact fun H => hy ⟨H,hc⟩
    obtain ⟨j,hj,hj',he⟩ := h.flip.enter h1 h2
    refine ⟨j,⟨hj,hj',?_⟩,by rw [he,Arc.flip_flip]⟩
    change 32 ∣ (stepArc (-r) b (-a) c j).b
    rw [he]
    exact hc

lemma W_diff {a c r b : ℤ} (h : Edge a c r b) :
    W (fr a c) - W (fr r b) = progN c b - progA b c := by
  have h₁ := Set.ncard_sdiff_add_ncard _ _ (cover_finite (fr a c)) (cover_finite (fr r b))
  have h₂ := Set.ncard_sdiff_add_ncard _ _ (cover_finite (fr r b)) (cover_finite (fr a c))
  rw [Set.union_comm] at h₂
  rw [← entry_ncard h,← exit_ncard h,W,W,sub_eq_sub_iff_add_eq_add]
  exact_mod_cast (by omega : (cover (fr a c)).ncard + (cover (fr r b) \ cover (fr a c)).ncard =
    (cover (fr a c) \ cover (fr r b)).ncard + (cover (fr r b)).ncard)

theorem Wminus_diff {a c r b : ℤ} (h : Edge a c r b) :
    Wminus (fr a c) - Wminus (fr r b) = progH c b + progH b c := by
  have hf := W_diff h.flip
  rw [fr_neg,fr_neg] at hf
  unfold Wminus progH
  linear_combination W_diff h + hf

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
