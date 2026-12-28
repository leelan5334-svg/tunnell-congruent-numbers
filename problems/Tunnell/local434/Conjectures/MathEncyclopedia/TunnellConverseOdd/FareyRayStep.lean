import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyLines

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Two successive integral rays in the same kernel lattice have determinant p.
After applying the correspondence and dividing both columns by p, they
give a positive edge. Its contribution is independent of the branch.
-/

namespace Farey

abbrev Usable {p : ℕ} (j : Line p) (v : Ray) :=
  0 ≤ v.1 ∧ 0 ≤ v.2 ∧ 0 < v.1+v.2 ∧ (p:ℤ) ∣ wedge v (along j)

lemma wt_pos {p : ℕ} {j : Line p} {v : Ray} (hv : Usable j v) {c b : ℤ}
    (hc : 0 < c) (hb : 0 < b) : 0 < wt c b v := by
  obtain ⟨hx,hy,hxy,_⟩ := hv
  unfold wt
  nlinarith [show 1 ≤ c by omega,show 1 ≤ b by omega]

def top {p : ℕ} (s : Line p) (x y : ℤ) :=
  match s with
  | none => (p:ℤ)*x
  | some i => x+i.val*y

def bot {p : ℕ} (s : Line p) (y : ℤ) :=
  match s with
  | none => y
  | some _ => (p:ℤ)*y

lemma branch_fr {p : ℕ} (hp : 0 < p) (s : Line p) (x : ℤ) {y : ℤ} (hy : 0 < y) :
    branch s (fr x y) = fr (top s x y) (bot s y) := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm : (y:ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  cases s <;> simp only [branch,fr,top,bot] <;> push_cast <;> field_simp

lemma bot_pos {p : ℕ} (hp : 0 < p) (s : Line p) {y : ℤ} (hy : 0 < y) : 0 < bot s y := by
  cases s <;> simp only [bot] <;> positivity

lemma both_dvd {p : ℕ} {s : Line p} {x y : ℤ} (h : (p:ℤ) ∣ divisorRow s x y) :
    (p:ℤ) ∣ top s x y ∧ (p:ℤ) ∣ bot s y := by
  cases s with
  | none => exact ⟨dvd_mul_right _ _,h⟩
  | some i => exact ⟨h,dvd_mul_right _ _⟩

lemma bot_edge {p : ℕ} (ho : (p:ℤ) % 2 = 1) (s : Line p) (d e : ℤ) :
    edge32 (bot s d) (bot s e) = edge32 d e := by
  cases s with
  | none => rfl
  | some i => exact edge32_scale ho _ _

lemma branch_det {p : ℕ} (s : Line p) {x y z w : ℤ} (h : x*w-z*y = (p:ℤ)) :
    top s x y * bot s w - top s z w * bot s y = (p:ℤ)*p := by
  cases s <;> simp only [top,bot] <;> linear_combination (p:ℤ)*h

lemma unscale_edge {p a c r b : ℤ} (hp : 0 < p) (ho : p % 2 = 1)
    (hc : 0 < c) (hb : 0 < b) (hu : p ∣ a ∧ p ∣ c) (hv : p ∣ r ∧ p ∣ b)
    (hd : a*b-r*c = p*p) : gap (fr a c) - gap (fr r b) = edge32 c b := by
  rcases hu with ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  rcases hv with ⟨⟨z,rfl⟩,⟨w,rfl⟩⟩
  have he : Edge x y z w := by
    refine ⟨pos_of_mul_pos_right hc hp.le,pos_of_mul_pos_right hb hp.le,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero hp.ne' hp.ne')
    linear_combination hd
  rw [fr_mul hp.ne',fr_mul hp.ne',edge32_scale ho]
  exact potential_edge he

def slope (a c r b : ℤ) (u : Ray) := fr (wt a r u) (wt c b u)

theorem ray_step {p : ℕ} (hp : 0 < p) (ho : (p:ℤ) % 2 = 1)
    {a c r b : ℤ} (he : Edge a c r b) {s j : Line p} (hs : Hits a c r b s j)
    {u v : Ray} (hu : Usable j u) (hv : Usable j v) (hw : wedge u v = (p:ℤ)) :
    gap (branch s (slope a c r b u)) - gap (branch s (slope a c r b v)) =
      edge32 (wt c b u) (wt c b v) := by
  have hc := wt_pos hu he.pos he.pos'
  have hb := wt_pos hv he.pos he.pos'
  have hdet := branch_det s ((he.wedge_eq u v).trans hw)
  rw [slope,slope,branch_fr hp _ _ hc,branch_fr hp _ _ hb,← bot_edge ho s]
  exact unscale_edge (by exact_mod_cast hp) ho (bot_pos hp _ hc) (bot_pos hp _ hb)
    (both_dvd (row_dvd hs hu.2.2.2)) (both_dvd (row_dvd hs hv.2.2.2)) hdet

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
