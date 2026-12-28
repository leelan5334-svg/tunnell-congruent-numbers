import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyHecke

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Each Hecke branch has one kernel line modulo a prime. For an edge g,
the lines of A*g, as A ranges over the branches, form a permutation.
We check incidence and injectivity using integral determinants.
-/

namespace Farey

abbrev Ray := ℤ × ℤ
def wt (c b : ℤ) (v : Ray) := c*v.1 + b*v.2
def wedge (u v : Ray) := u.1*v.2-u.2*v.1
def along {p : ℕ} (j : Line p) : Ray :=
  match j with
  | none => (1,0)
  | some i => (i.val,1)

def divisorRow {p : ℕ} (s : Line p) (x y : ℤ) : ℤ :=
  match s with
  | none => y
  | some i => x + i.val*y

def Hits {p : ℕ} (a c r b : ℤ) (s j : Line p) :=
  (p:ℤ) ∣ divisorRow s (wt a r (along j)) (wt c b (along j))

lemma Edge.wedge_eq {a c r b : ℤ} (h : Edge a c r b) (u v : Ray) :
    wt a r u * wt c b v - wt a r v * wt c b u = wedge u v := by
  unfold wt wedge
  linear_combination (u.1*v.2-u.2*v.1)*h.det

lemma along_injective_mod {p : ℕ} (hp : 1 < p) {j k : Line p}
    (h : (p:ℤ) ∣ wedge (along j) (along k)) : j = k := by
  cases j with
  | none =>
    cases k with
    | none => rfl
    | some l =>
      simp only [wedge,along,one_mul,zero_mul,sub_zero] at h
      have := Int.le_of_dvd (by decide : (0:ℤ) < 1) h
      omega
  | some i =>
    cases k with
    | none =>
      simp only [wedge,along,mul_zero,mul_one,zero_sub,dvd_neg] at h
      have := Int.le_of_dvd (by decide : (0:ℤ) < 1) h
      omega
    | some l =>
      simp only [wedge,along,mul_one,one_mul] at h
      have he := Int.modEq_iff_dvd.mpr h
      unfold Int.ModEq at he
      rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at he
      congr 1
      exact Fin.ext (by omega)

lemma row_exists {p : ℕ} (hp : p.Prime) (x y : ℤ) :
    ∃ s : Line p, (p:ℤ) ∣ divisorRow s x y := by
  by_cases h : (p:ℤ) ∣ y
  · exact ⟨none,h⟩
  let : Fact p.Prime := ⟨hp⟩
  have hy : (y : ZMod p) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  let z : ZMod p := -x / (y : ZMod p)
  refine ⟨some ⟨z.val,z.val_lt⟩,?_⟩
  change (p:ℤ) ∣ x + (z.val:ℤ)*y
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold z
  rw [div_mul_cancel₀ _ hy,add_neg_cancel]

lemma row_wedge {p : ℕ} {x y z w : ℤ} (s : Line p)
    (h : (p:ℤ) ∣ divisorRow s x y) (h' : (p:ℤ) ∣ divisorRow s z w) :
    (p:ℤ) ∣ x*w-z*y := by
  cases s with
  | none => exact dvd_sub (dvd_mul_of_dvd_right h' x) (dvd_mul_of_dvd_right h z)
  | some i =>
    change (p:ℤ) ∣ x+(i.val:ℤ)*y at h
    change (p:ℤ) ∣ z+(i.val:ℤ)*w at h'
    rw [show x*w-z*y = (x+(i.val:ℤ)*y)*w-(z+(i.val:ℤ)*w)*y by ring]
    exact dvd_sub (dvd_mul_of_dvd_left h w) (dvd_mul_of_dvd_left h' y)

theorem Edge.line_perm {p : ℕ} (hp : p.Prime) {a c r b : ℤ} (h : Edge a c r b) :
    ∃ e : Line p ≃ Line p, ∀ j, Hits a c r b (e j) j := by
  have hex (j : Line p) : ∃ s : Line p, Hits a c r b s j :=
    row_exists hp _ _
  choose f hf using hex
  have hi : Function.Injective f := by
    intro j k hjk
    have hj := hf j
    rw [hjk] at hj
    have hw := row_wedge _ hj (hf k)
    rw [h.wedge_eq] at hw
    exact along_injective_mod hp.one_lt hw
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

lemma row_dvd {p : ℕ} {a c r b : ℤ} {s j : Line p} (h : Hits a c r b s j)
    {v : Ray} (hv : (p:ℤ) ∣ wedge v (along j)) :
    (p:ℤ) ∣ divisorRow s (wt a r v) (wt c b v) := by
  cases j with
  | none =>
    simp only [Hits,along,wt,mul_one,mul_zero,add_zero] at h
    simp only [wedge,along,mul_zero,mul_one,zero_sub,dvd_neg] at hv
    rw [show divisorRow s (wt a r v) (wt c b v) =
        v.1 * divisorRow s a c + v.2 * divisorRow s r b by
          cases s <;> simp only [wt,divisorRow] <;> ring]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hv _)
  | some i =>
    change (p:ℤ) ∣ v.1*1-v.2*i.val at hv
    rw [show divisorRow s (wt a r v) (wt c b v) =
        v.2 * divisorRow s (wt a r (along (some i))) (wt c b (along (some i))) +
        (v.1*1-v.2*i.val) * divisorRow s a c by
          cases s <;> simp only [wt,divisorRow,along] <;> ring]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hv _)

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
