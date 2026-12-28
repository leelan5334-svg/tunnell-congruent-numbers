import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyPotential

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The p+1 upper triangular correspondences on rational arguments. Periodicity
and reflection are proved with the full range of translates, including zero.
-/

namespace Farey

abbrev Line (p : ℕ) := Option (Fin p)

def branch {p : ℕ} (s : Line p) (x : ℚ) : ℚ :=
  match s with
  | none => p*x
  | some i => (x+i.val)/p

def translates (p : ℕ) (F : ℚ → ℚ) (x : ℚ) :=
  ∑ i ∈ Finset.range p, F ((x+i)/p)

def project (p : ℕ) (F : ℚ → ℚ) (x : ℚ) :=
  (p+1 : ℚ)*F x - ∑ s : Line p, F (branch s x)

lemma project_apply (p : ℕ) (F : ℚ → ℚ) (x : ℚ) :
    project p F x = (p+1 : ℚ)*F x - (F (p*x) + translates p F x) := by
  rw [project,Fintype.sum_option,translates,← Fin.sum_univ_eq_sum_range]
  rfl

lemma project_add (p : ℕ) (F G : ℚ → ℚ) (x : ℚ) :
    project p (fun y => F y + G y) x = project p F x + project p G x := by
  simp only [project,Finset.sum_add_distrib]
  ring

lemma project_sub (p : ℕ) (F G : ℚ → ℚ) (x : ℚ) :
    project p (fun y => F y - G y) x = project p F x - project p G x := by
  simp only [project,Finset.sum_sub_distrib]
  ring

lemma translates_periodic {p : ℕ} (hp : 0 < p) {F : ℚ → ℚ} (hf : Function.Periodic F 1) :
    Function.Periodic (translates p F) 1 := by
  intro x
  let g := fun i : ℕ => F ((x+i)/p)
  have hz : g p = g 0 := by
    have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [g,Nat.cast_zero,add_zero,add_div,zero_div,div_self h,hf _]
  have hh := (Finset.sum_range_succ g p).symm.trans (Finset.sum_range_succ' g p)
  rw [hz] at hh
  have he : (∑ i ∈ Finset.range p, g (i+1)) = ∑ i ∈ Finset.range p, g i :=
    (add_right_cancel hh).symm
  unfold translates
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  simp only [g,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℚ) (i:ℚ)]

lemma translates_odd {p : ℕ} (hp : 0 < p) {F : ℚ → ℚ} (hf : Function.Periodic F 1)
    (ho : ∀ x, F (-x) = -F x) (x : ℚ) :
    translates p F (-x) = -translates p F x := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← translates_periodic hp hf (-x),translates,translates,
    ← Finset.sum_range_reflect (fun i : ℕ => F ((-x+1+i)/p)),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : (-x+1+((p-1-i:ℕ):ℚ))/p = -((x+i)/p)+1 := by
    rw [Nat.cast_sub (by omega : i ≤ p-1),Nat.cast_sub hp,Nat.cast_one]
    field_simp
    ring
  rw [he,hf _,ho]

lemma project_periodic {p : ℕ} (hp : 0 < p) {F : ℚ → ℚ} (hf : Function.Periodic F 1) :
    Function.Periodic (project p F) 1 := by
  intro x
  have hm := hf.int_mul p ((p:ℚ)*x)
  rw [Int.cast_natCast,mul_one] at hm
  rw [project_apply,project_apply,hf _,translates_periodic hp hf _,mul_add,mul_one,hm]

lemma project_odd {p : ℕ} (hp : 0 < p) {F : ℚ → ℚ} (hf : Function.Periodic F 1)
    (ho : ∀ x, F (-x) = -F x) (x : ℚ) :
    project p F (-x) = -project p F x := by
  rw [project_apply,project_apply,ho,mul_neg (p:ℚ),ho,translates_odd hp hf ho]
  ring

lemma potential_per : Function.Periodic potential 1 := by
  intro x
  simpa using potential_periodic x 1

noncomputable def gap (x : ℚ) := potential x + x
noncomputable def periodCandidate (p : ℕ) := project p potential

lemma periodCandidate_odd {p : ℕ} (hp : 0 < p) (x : ℚ) :
    periodCandidate p (-x) = -periodCandidate p x :=
  project_odd hp potential_per potential_odd x

lemma periodCandidate_integer {p : ℕ} (hp : 0 < p) (z : ℤ) :
    periodCandidate p z = 0 := by
  have H : Function.Periodic (periodCandidate p) 1 := project_periodic hp potential_per
  have hz := periodCandidate_odd hp 0
  rw [neg_zero] at hz
  have he := H.int_mul z 0
  rw [mul_one,zero_add] at he
  rw [he]
  linarith

lemma project_id_const {p : ℕ} (hp : 0 < p) (x y : ℚ) :
    project p id x = project p id y := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have H : translates p id x - translates p id y = x-y := by
    unfold translates
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ _i ∈ Finset.range p, (x-y)/p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [id,← sub_div,add_sub_add_right_eq_sub]
      _ = x-y := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hn]
  rw [project_apply,project_apply,id,id,id,id]
  linear_combination -H

lemma periodCandidate_jump {p : ℕ} (hp : 0 < p) (x y : ℚ) :
    periodCandidate p x - periodCandidate p y =
      (p+1 : ℚ)*(gap x-gap y) -
        ∑ s : Line p, (gap (branch s x) - gap (branch s y)) := by
  have he (z : ℚ) : project p gap z = periodCandidate p z + project p id z :=
    project_add p potential id z
  have ht := he x
  rw [project_id_const hp x y] at ht
  rw [Finset.sum_sub_distrib]
  unfold project at ht
  have hu := he y
  unfold project at hu
  linear_combination hu - ht

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
