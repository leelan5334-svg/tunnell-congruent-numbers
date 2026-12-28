import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- A Mathlib-only reduction. The hard existence assertion is kept explicit.
   No elliptic curve, rank theorem, or table is used here. -/
namespace TunnellDescent

def Triangle (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b

def product (u v : ℕ) : ℕ := u*v*((v-u)*(v+u))

def Primitive (n : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ Odd (v+u) ∧ IsSquare (n * product u v)

/-- The four coefficients divide n and have product n. Only x,y,z,w
    have unbounded search ranges when n is positive and fixed. -/
def Split (n : ℕ) : Prop :=
  ∃ d₁ d₂ d₃ d₄ : ℕ, d₁*d₂*(d₃*d₄) = n ∧
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      Nat.Coprime (d₁*x^2) (d₂*y^2) ∧ Odd (d₂*y^2+d₁*x^2) ∧
      d₂*y^2 = d₁*x^2 + d₃*z^2 ∧ d₂*y^2 + d₁*x^2 = d₄*w^2

private theorem peel {n s m : ℕ} (hs : 0 < s)
    (h : IsSquare (n*(s^2*m))) : IsSquare (n*m) := by
  obtain ⟨r,hr⟩ := h
  have hq : (n:ℚ) * ((s:ℚ)^2 * m) = (r:ℚ)*r := by exact_mod_cast hr
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨(r:ℚ)/s,?_⟩
  rw [Nat.cast_mul,div_mul_div_comm,eq_div_iff (by positivity)]
  linear_combination hq

private theorem orient {n u v : ℕ} (hu : 0 < u) (hv : u < v) (hc : u.Coprime v)
    (hs : IsSquare (n * product u v)) : Primitive n := by
  by_cases ho : Odd (v+u)
  · exact ⟨u,v,hu,hv,hc,ho,hs⟩
  have hnot : ¬ (2 ∣ u ∧ 2 ∣ v) := fun h =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h.1 h.2 hc
  rw [Nat.odd_iff] at ho
  let i := (v-u)/2
  let j := (v+u)/2
  have h₁ : v-u = 2*i := by dsimp [i]; omega
  have h₂ : v+u = 2*j := by dsimp [j]; omega
  have h₃ : j-i = u := by omega
  have h₄ : j+i = v := by omega
  have cop : i.Coprime j := by
    have a := Nat.gcd_dvd_left i j
    have b := Nat.gcd_dvd_right i j
    have h : i.gcd j ∣ u.gcd v :=
      Nat.dvd_gcd (h₃ ▸ Nat.dvd_sub b a) (h₄ ▸ Nat.dvd_add b a)
    rw [show u.gcd v = 1 from hc] at h
    exact Nat.dvd_one.mp h
  refine ⟨i,j,by omega,by omega,cop,Nat.odd_iff.mpr (by omega),?_⟩
  have eq : product u v = 2^2 * product i j := by
    unfold product
    rw [h₁,h₂,h₃,h₄]
    ring
  rw [eq] at hs
  exact peel (by decide : 0 < 2) hs

private theorem cast_product {u v : ℕ} (huv : u < v) :
    (product u v : ℚ) = u*v*((v:ℚ)^2-u^2) := by
  rw [product,mul_comm (v-u),← Nat.sq_sub_sq]
  simp only [Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left huv.le 2),Nat.cast_pow]

private theorem parameter {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : a^2+b^2=c^2) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ 2*a*u*v=b*((v:ℚ)^2-u^2) := by
  let t := b/(a+c)
  have hac : 0 < a+c := by positivity
  have ht : 0 < t := div_pos hb hac
  have hbc : b ≤ c := by nlinarith [sq_nonneg a]
  have hlt : t < 1 := (div_lt_one hac).mpr (by linarith)
  let u := t.num.natAbs
  let v := t.den
  have hv : 0 < (v:ℚ) := Nat.cast_pos.mpr t.pos
  have hp : (u:ℚ)/v = t := by
    have he : (u:ℤ) = t.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr ht).le
    rw [← Int.cast_natCast,he]
    exact t.num_div_den
  have hu : 0 < (u:ℚ) := by rw [← hp] at ht; exact (div_pos_iff_of_pos_right hv).mp ht
  have huv : (u:ℚ) < v := (div_lt_one hv).mp (hp.trans_lt hlt)
  refine ⟨u,v,by exact_mod_cast hu,by exact_mod_cast huv,t.reduced,?_⟩
  have h₁ := (div_eq_div_iff hv.ne' hac.ne').mp hp
  have h₂ : (c-a)*v = b*u := by
    apply mul_left_cancel₀ hac.ne'
    linear_combination -(v:ℚ) * h - b * h₁
  linear_combination (v:ℚ)*h₁ - (u:ℚ)*h₂

theorem primitive_of_triangle {n : ℕ} (hn : 0 < n) (hex : Triangle n) : Primitive n := by
  obtain ⟨a,b,c,ht,he⟩ := hex
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  have hab : a*b = 2*(n:ℚ) := by rw [he]; ring
  have hpos : 0 < a*b := by rw [hab]; positivity
  have ha : 0 < |a| := abs_pos.mpr (left_ne_zero_of_mul hpos.ne')
  have hb : 0 < |b| := abs_pos.mpr (right_ne_zero_of_mul hpos.ne')
  have hq : |a| * |b| = 2*(n:ℚ) := by rw [← abs_mul,abs_of_pos hpos,hab]
  obtain ⟨u,v,hu,hv,hc,hr⟩ := parameter ha hb (abs_nonneg c) (by simpa only [sq_abs] using ht)
  apply orient hu hv hc
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨|a| * u*v,?_⟩
  rw [Nat.cast_mul,cast_product hv]
  linear_combination -((u:ℚ)*v*((v:ℚ)^2-u^2)/2)*hq - (|a| * (u:ℚ)*v/2)*hr

theorem triangle_of_square {n u v : ℕ} (hu : 0 < u) (hv : u < v)
    (h : IsSquare (n * product u v)) : Triangle n := by
  obtain ⟨r,hr⟩ := h
  have hpos : 0 < product u v :=
    Nat.mul_pos (Nat.mul_pos hu (hu.trans hv))
      (Nat.mul_pos (by omega) (by omega))
  let t := (r:ℚ)/product u v
  have he : (product u v:ℚ)*t^2 = n := by
    have eq : (r:ℚ)^2 = (n:ℚ) * product u v := by
      rw [pow_two]
      exact_mod_cast hr.symm
    unfold t
    rw [div_pow,eq]
    field_simp
  rw [cast_product hv] at he
  refine ⟨((v:ℚ)^2-u^2)*t,2*u*v*t,((v:ℚ)^2+u^2)*t,by ring,?_⟩
  linear_combination -he

theorem triangle_iff_primitive {n : ℕ} (hn : 0 < n) : Triangle n ↔ Primitive n := by
  refine ⟨primitive_of_triangle hn,?_⟩
  rintro ⟨_,_,hu,hv,_,_,h⟩
  exact triangle_of_square hu hv h

/-- Coprimality of the four primitive factors, including the prime two. -/
theorem pairwise_factors {u v : ℕ} (h : u < v) (hc : u.Coprime v) (ho : Odd (v+u)) :
    (u*v).Coprime ((v-u)*(v+u)) ∧ (v-u).Coprime (v+u) := by
  have hx : u.Coprime (v-u) := (Nat.coprime_sub_self_right h.le).mpr hc
  have hy : v.Coprime (v-u) := by
    have t : (u+(v-u)).Coprime (v-u) := Nat.coprime_add_self_left.mpr hx
    rwa [Nat.add_sub_of_le h.le] at t
  have hz : u.Coprime (v+u) := Nat.coprime_add_self_right.mpr hc
  have hw : v.Coprime (v+u) := by
    rw [add_comm]
    exact Nat.coprime_add_self_right.mpr hc.symm
  refine ⟨(hx.mul_right hz).mul_left (hy.mul_right hw),?_⟩
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  have h2 : p ∣ 2*u := by
    rw [show 2*u = v+u-(v-u) by omega]
    exact Nat.dvd_sub hb ha
  rcases hp.dvd_mul.mp h2 with htwo|hu
  · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hb htwo (Nat.coprime_two_right.mpr ho)
  · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hu ha hx

theorem split_of_primitive {n : ℕ} (hn : Squarefree n) (hp : Primitive n) : Split n := by
  obtain ⟨u,v,hu,hv,hc,ho,hs⟩ := hp
  obtain ⟨hpq,hm⟩ := pairwise_factors hv hc ho
  obtain ⟨a,x,_,hx,ha,sa⟩ := Nat.sq_mul_squarefree_of_pos hu
  obtain ⟨b,y,_,hy,hb,sb⟩ := Nat.sq_mul_squarefree_of_pos (hu.trans hv)
  obtain ⟨c,z,_,hz,hc',sc⟩ := Nat.sq_mul_squarefree_of_pos (Nat.sub_pos_of_lt hv)
  obtain ⟨d,w,_,hw,hd,sd⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < v+u by omega)
  rw [mul_comm] at ha hb hc' hd
  have au : a ∣ u := ⟨_,ha.symm⟩
  have bv : b ∣ v := ⟨_,hb.symm⟩
  have cu : c ∣ v-u := ⟨_,hc'.symm⟩
  have dv : d ∣ v+u := ⟨_,hd.symm⟩
  have sab := (Nat.squarefree_mul (hc.of_dvd au bv)).mpr ⟨sa,sb⟩
  have scd := (Nat.squarefree_mul (hm.of_dvd cu dv)).mpr ⟨sc,sd⟩
  have sf := (Nat.squarefree_mul (hpq.of_dvd (mul_dvd_mul au bv) (mul_dvd_mul cu dv))).mpr
    ⟨sab,scd⟩
  have eq : product u v = (x*y*z*w)^2 * (a*b*(c*d)) := by
    unfold product
    calc
      _ = (a*x^2)*(b*y^2)*((c*z^2)*(d*w^2)) := by rw [ha,hb,hc',hd]
      _ = _ := by ring
  rw [eq] at hs
  have he := peel (by positivity : 0 < x*y*z*w) hs
  have hn' : n = a*b*(c*d) := associated_iff_eq.mp (hn.associated_of_isSquare_mul sf he)
  refine ⟨a,b,c,d,hn'.symm,x,y,z,w,hx,hy,hz,hw,?_⟩
  rw [ha,hb,hc',hd]
  exact ⟨hc,ho,(Nat.add_sub_of_le hv.le).symm,rfl⟩

theorem primitive_of_split {n : ℕ} (hn : 0 < n) (h : Split n) : Primitive n := by
  obtain ⟨a,b,c,d,hprod,x,y,z,w,hx,_,hz,_,hc,ho,hsub,hadd⟩ := h
  have han : 0 < a := Nat.pos_of_ne_zero (by intro he; rw [he] at hprod; simp at hprod; omega)
  have hcn : 0 < c := Nat.pos_of_ne_zero (by intro he; rw [he] at hprod; simp at hprod; omega)
  have hcz : 0 < c*z^2 := by positivity
  refine ⟨a*x^2,b*y^2,by positivity,by omega,hc,ho,?_⟩
  have sub : b*y^2-a*x^2 = c*z^2 := by omega
  rw [product,sub,hadd,← hprod]
  exact ⟨a*b*(c*d)*(x*y*z*w),by ring⟩

theorem split_iff {n : ℕ} (hn : Squarefree n) : Triangle n ↔ Split n := by
  have hp := Nat.pos_of_ne_zero hn.ne_zero
  rw [triangle_iff_primitive hp]
  exact ⟨split_of_primitive hn,primitive_of_split hp⟩

/-- Each fixed n>0 gives only finitely many choices of coefficients. -/
theorem finite_coefficients {a b c d n : ℕ} (hn : 0 < n) (h : a*b*(c*d) = n) :
    a ∣ n ∧ b ∣ n ∧ c ∣ n ∧ d ∣ n ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n := by
  have ha : a ∣ n := ⟨b*(c*d),by rw [← h]; ring⟩
  have hb : b ∣ n := ⟨a*(c*d),by rw [← h]; ring⟩
  have hc : c ∣ n := ⟨d*(a*b),by rw [← h]; ring⟩
  have hd : d ∣ n := ⟨c*(a*b),by rw [← h]; ring⟩
  exact ⟨ha,hb,hc,hd,Nat.le_of_dvd hn ha,Nat.le_of_dvd hn hb,Nat.le_of_dvd hn hc,Nat.le_of_dvd hn hd⟩

def OddStatement : Prop := (by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Odd n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 2*x^2+1*y^2+t*z^2}
     2 * T 32 = T 8 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b)

def EvenStatement : Prop := (by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Even n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 8*x^2+2*y^2+t*z^2}
     2 * T 64 = T 16 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b)

def OddSplit : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n →
    let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 2*x^2+1*y^2+t*z^2}
    2 * T 32 = T 8 → Split n

def EvenSplit : Prop :=
  ∀ n : ℕ, Squarefree n → Even n →
    let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 8*x^2+2*y^2+t*z^2}
    2 * T 64 = T 16 → Split n

theorem odd_iff : OddStatement ↔ OddSplit := by
  constructor
  · intro h n hn ho T ht
    exact (split_iff hn).mp (h n hn ho ht)
  · intro h n hn ho T ht
    exact (split_iff hn).mpr (h n hn ho ht)

theorem even_iff : EvenStatement ↔ EvenSplit := by
  constructor
  · intro h n hn he T ht
    exact (split_iff hn).mp (h n hn he ht)
  · intro h n hn he T ht
    exact (split_iff hn).mpr (h n hn he ht)

end TunnellDescent

#print axioms TunnellDescent.triangle_iff_primitive
#print axioms TunnellDescent.pairwise_factors
#print axioms TunnellDescent.split_iff
#print axioms TunnellDescent.finite_coefficients
#print axioms TunnellDescent.odd_iff
#print axioms TunnellDescent.even_iff
