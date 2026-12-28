import Conjectures.MathEncyclopedia.TunnellConverseOdd.Manin32

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Two cusp functions and one period suffice for every odd symbol of level 32.
The genuine period can be supplied by any function with the indicated
finite table of differences. The proof also gives uniqueness of that function.
-/

namespace Farey

def boundary4 (x : ℚ) : ℤ :=
  if 4 ∣ (x.den : ℤ) then cusp4 (x.num * (x.den : ℤ)) else 0

def boundary8 (x : ℚ) : ℤ :=
  if 8 ∣ (x.den : ℤ) then cusp8 (x.num * (x.den : ℤ)) else 0

@[simp] lemma boundary4_int (a : ℤ) : boundary4 a = 0 := by norm_num [boundary4]
@[simp] lemma boundary8_int (a : ℤ) : boundary8 a = 0 := by norm_num [boundary8]

lemma boundary4_neg (x : ℚ) : boundary4 (-x) = -boundary4 x := by
  simp only [boundary4,Rat.den_neg_eq_den,Rat.num_neg_eq_neg_num,neg_mul,cusp4]
  split_ifs <;> omega

lemma boundary8_neg (x : ℚ) : boundary8 (-x) = -boundary8 x := by
  simp only [boundary8,Rat.den_neg_eq_den,Rat.num_neg_eq_neg_num,neg_mul,cusp8]
  split_ifs <;> omega

lemma odd32_coprime {b : ℤ} (hb : b % 2 = 1) : IsCoprime b 32 := by
  have ht : IsCoprime b 2 := ⟨1,-(b/2),by omega⟩
  rw [← show (2:ℤ)^5 = 32 by decide]
  exact ht.pow_right

lemma odd32_ratio (c : ℤ) {b : ℤ} (hb : b % 2 = 1) : ∃ t : ℤ, 32 ∣ c-t*b := by
  obtain ⟨u,v,h⟩ := odd32_coprime hb
  exact ⟨c*u,c*v,by linear_combination -c*h⟩

lemma boundary_edge {a c r b t : ℤ} (he : Edge a c r b)
    (hb : b % 2 = 1) (ht : 32 ∣ c-t*b) :
    boundary4 (fr a c) - boundary4 (fr r b) = cusp4 t ∧
    boundary8 (fr a c) - boundary8 (fr r b) = cusp8 t := by
  obtain ⟨ha,hc⟩ := fr_num_den he.pos he.left
  obtain ⟨hr,hb'⟩ := fr_num_den he.pos' he.right
  have h4 : 4 ∣ c ↔ 4 ∣ t := by
    have htb : 4 ∣ c - t*b := by omega
    have htb' := (odd32_coprime hb).of_isCoprime_of_dvd_right (by decide : (4:ℤ) ∣ 32)
    exact ⟨fun H => htb'.symm.dvd_of_dvd_mul_right (by omega),
      fun H => (dvd_sub_left (dvd_mul_of_dvd_left H b)).mp htb⟩
  have h8 : 8 ∣ c ↔ 8 ∣ t := by
    have htb : 8 ∣ c - t*b := by omega
    have htb' := (odd32_coprime hb).of_isCoprime_of_dvd_right (by decide : (8:ℤ) ∣ 32)
    exact ⟨fun H => htb'.symm.dvd_of_dvd_mul_right (by omega),
      fun H => (dvd_sub_left (dvd_mul_of_dvd_left H b)).mp htb⟩
  have heq : a*c-t = a*(c-t*b) + r*c*t := by linear_combination t*he.det
  simp only [boundary4,boundary8,ha,hc,hr,hb',ite_eq_right (show ¬ 4 ∣ b by omega),
    ite_eq_right (show ¬ 8 ∣ b by omega),sub_zero]
  constructor
  · by_cases h : 4 ∣ c
    · have hd : 16 ∣ a*c-t := by
        rw [heq,mul_assoc r]
        exact dvd_add (dvd_mul_of_dvd_right (by omega : (16:ℤ) ∣ c-t*b) a)
          (dvd_mul_of_dvd_right (mul_dvd_mul h (h4.mp h)) r)
      rw [ite_eq_left h]
      unfold cusp4
      rw [show (a*c) % 16 = t % 16 by omega]
    · rw [ite_eq_right h]
      unfold cusp4
      split_ifs <;> omega
  · by_cases h : 8 ∣ c
    · have hd : 32 ∣ a*c-t := by
        rw [heq,mul_assoc r]
        exact dvd_add (dvd_mul_of_dvd_right ht a)
          (dvd_mul_of_dvd_right (mul_dvd_mul h (by omega : (4:ℤ) ∣ t)) r)
      rw [ite_eq_left h]
      unfold cusp8
      rw [show (a*c) % 32 = t % 32 by omega]
    · rw [ite_eq_right h]
      unfold cusp8
      split_ifs <;> omega

/-- Main arithmetic input for the comparison with complex modular symbols. -/
structure Models32 (P : ℚ → ℚ) : Prop where
  odd : ∀ x : ℚ, P (-x) = -P x
  integer : ∀ z : ℤ, P z = 0
  edge : ∀ {a c r b t : ℤ}, Edge a c r b → b % 2 = 1 →
    32 ∣ c-t*b → P (fr a c) - P (fr r b) = (period32 t : ℚ)

lemma ext_by_edges {R : Type*} [AddCommGroup R] {F G : ℚ → R}
    (hi : ∀ z : ℤ, F z = G z)
    (hf : ∀ x : ℚ, F (-x) = -F x) (hg : ∀ x : ℚ, G (-x) = -G x)
    (hd : ∀ {a c r b t : ℤ}, Edge a c r b → b % 2 = 1 → 32 ∣ c-t*b →
      F (fr a c) - F (fr r b) = G (fr a c) - G (fr r b)) : F = G := by
  funext x
  refine Farey.induction (fun y => F y = G y) hi ?_ x
  intro a c r b he hy
  have H : F (fr a c) - F (fr r b) = G (fr a c) - G (fr r b) := by
    rcases he.parity with hb|hc
    · obtain ⟨t,ht⟩ := odd32_ratio c hb
      exact hd he hb ht
    · obtain ⟨t,ht⟩ := odd32_ratio b hc
      have hh := hd he.flip hc ht
      rw [fr_neg,fr_neg,hf,hf,hg,hg,neg_sub_neg,neg_sub_neg] at hh
      exact hh
  rw [hy] at H
  exact sub_left_injective H

theorem Models32.unique {P Q : ℚ → ℚ} (hp : Models32 P) (hq : Models32 Q) : P = Q := by
  apply ext_by_edges (fun z => by rw [hp.integer,hq.integer]) hp.odd hq.odd
  intro a c r b t he hb ht
  rw [hp.edge he hb ht,hq.edge he hb ht]

/-- The two remaining terms depend only on the cusp classes. No choice of
    normalization of the analytic primitive enters this identity. -/
theorem Symbol32.decompose {P : ℚ → ℚ} {J : ℚ → ℂ} (h : Symbol32 J)
    (hp : Models32 P) (x : ℚ) :
    2 * J x = (P x : ℂ) * μ J 3 +
      (boundary4 x : ℂ) * (2 * μ J 4 - μ J 3) +
      (boundary8 x : ℂ) * (2 * μ J 8 - μ J 3) := by
  let F := fun y => 2 * J y
  let G := fun y : ℚ => (P y : ℂ) * μ J 3 +
      (boundary4 y : ℂ) * (2 * μ J 4 - μ J 3) +
      (boundary8 y : ℂ) * (2 * μ J 8 - μ J 3)
  suffices F = G from congrFun this x
  apply ext_by_edges
  · intro z
    simp only [F,G,h.per,h.zero,hp.integer,boundary4_int,boundary8_int]
    simp
  · intro y
    simp only [F,h.odd,mul_neg]
  · intro y
    simp only [G,hp.odd,boundary4_neg,boundary8_neg]
    push_cast
    ring
  · intro a c r b t he hb ht
    obtain ⟨h4,h8⟩ := boundary_edge he hb ht
    have h4' : (boundary4 (fr a c) : ℂ) - boundary4 (fr r b) = cusp4 t := by exact_mod_cast h4
    have h8' : (boundary8 (fr a c) : ℂ) - boundary8 (fr r b) = cusp8 t := by exact_mod_cast h8
    have hP : (P (fr a c) : ℂ) - P (fr r b) = period32 t := by
      exact_mod_cast hp.edge he hb ht
    have he' := h.edge he.pos.ne' he.pos'.ne' he.det ht
    rw [h.table t] at he'
    unfold period32 at hP
    push_cast at hP
    unfold F G
    linear_combination 2*he' - μ J 3*hP - (2*μ J 4-μ J 3)*h4' - (2*μ J 8-μ J 3)*h8'

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
