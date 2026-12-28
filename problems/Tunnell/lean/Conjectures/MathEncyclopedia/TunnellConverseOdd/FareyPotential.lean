import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyProgression

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A corrected odd interval count. Adding the identity function removes the
width term and leaves a homogeneous expression on adjacent denominators.
-/

namespace Farey

lemma mark_coprime {a q : ℤ} (h : IsCoprime a q) : mark q a = mark q 1 := by
  have H : q ∣ a ↔ q ∣ 1 := by
    obtain ⟨s,t,he⟩ := h
    refine ⟨fun ha => ?_,fun h' => dvd_trans h' (one_dvd _)⟩
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_left q _)
  simp only [mark,H]

namespace Edge
variable {a c r b : ℤ} (he : Edge a c r b)
include he

lemma progH_formula :
    progH c b = side32 c b + correction (fr r b) +
      (mark 32 b - mark 32 c - mark b 1) / 2 := by
  by_cases ho : b % 2 = 1
  · rw [he.progH_odd ho,show mark 32 b = 0 by rw [mark,ite_eq_right (by omega)]]
    ring
  have hc := he.parity.resolve_left ho
  have hb : ¬b ∣ 1 := by
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) h
    have := he.pos'
    omega
  have hbc : ¬b ∣ c := fun h => hb (he.dvd_one_of_dvd (dvd_refl _) h)
  have hd : ¬32 ∣ c := by omega
  rw [progH,progN_zero ho hc,side32,alpha32,beta32,ite_eq_right ho,ite_eq_right ho]
  by_cases h : 32 ∣ b
  · rw [progA_count he.pos he.pos' h,upper_eq he.pos',he.correction_full h,
      ite_eq_left (Int.emod_eq_zero_of_dvd h)]
    norm_num [mark,hd,hb,hbc,h]
    ring
  rw [progA_zero h,ite_eq_right (by omega),correction_fr he.pos' he.right,
    ite_eq_right ho,ite_eq_right h]
  norm_num [mark,hd,hb,h]

lemma floor_diff :
    ((a/c : ℤ) : ℚ) - ((r/b : ℤ) : ℚ) = mark c 1 := by
  let z := r/b
  let u := a-z*c
  have hc := he.pos
  have hb := he.pos'
  have hu : u*b = (r % b)*c + 1 := by
    unfold u z
    linear_combination he.det - c*(Int.emod_add_ediv_mul r b)
  have hr : 0 ≤ r % b := Int.emod_nonneg _ hb.ne'
  have hr' : r % b ≤ b-1 := by have := Int.emod_lt_of_pos r hb; omega
  have hp : 0 < u := pos_of_mul_pos_left (by nlinarith) hb.le
  have huc : u ≤ c := (mul_le_mul_iff_left₀ hb).mp (by nlinarith)
  have hau : u + c*z = a := by unfold u; ring
  by_cases h : c ∣ 1
  · have hx : c = 1 := by have := Int.le_of_dvd (by decide : (0:ℤ) < 1) h; omega
    have hy : a = z+1 := by rw [hx,one_mul] at hau; omega
    rw [hx,Int.ediv_one,hy,mark,ite_eq_left (dvd_refl _)]
    unfold z
    push_cast
    ring
  have hlt : u < c := by
    by_contra! hh
    have hea : u = c := by omega
    have hd : c ∣ a := ⟨1+z,by rw [← hau,hea]; ring⟩
    apply h
    rw [← he.det]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_left _ _)
  have hf : a/c = z := ((Int.ediv_emod_unique hc).mpr ⟨hau,hp.le,hlt⟩).1
  rw [hf,mark,ite_eq_right h]
  exact sub_self _

lemma bern_diff :
    bern (fr a c) - bern (fr r b) =
      fr a c - fr r b - (mark c 1 + mark b 1)/2 := by
  rw [bern_fr _ he.pos,bern_fr _ he.pos',saw_div he.pos,saw_div he.pos',
    mark_coprime he.left,mark_coprime he.right]
  linear_combination -he.floor_diff

end Edge

noncomputable def potential (x : ℚ) : ℚ := Wminus x - bern x + correction x

lemma potential_odd (x : ℚ) : potential (-x) = -potential x := by
  rw [potential,potential,Wminus_odd,bern_neg,correction_neg]
  ring

lemma potential_periodic (x : ℚ) (z : ℤ) : potential (x+z) = potential x := by
  rw [potential,potential,Wminus_periodic,bern_periodic,correction_periodic]

theorem potential_edge {a c r b : ℤ} (he : Edge a c r b) :
    (potential (fr a c) + fr a c) - (potential (fr r b) + fr r b) = edge32 c b := by
  have hh := Wminus_diff he
  rw [he.progH_formula,he.flip.progH_formula,fr_neg,correction_neg] at hh
  unfold potential edge32
  linear_combination hh - he.bern_diff

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
