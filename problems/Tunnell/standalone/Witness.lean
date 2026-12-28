import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/- A rational triangle can be found by an ordinary search over two natural
   numbers. This file needs no elliptic curves, L-functions or rank theorem. -/

namespace TunnellWitness

abbrev Sides := ℚ × ℚ × ℚ

def Correct (n : ℕ) (t : Sides) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
  t.1^2 + t.2.1^2 = t.2.2^2 ∧ (n:ℚ) = 2⁻¹ * t.1 * t.2.1

def HasArea (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n:ℚ) = 2⁻¹ * a * b

def area (u v : ℕ) := u*v*(v^2-u^2)

def valid (n u v : ℕ) : Bool :=
  let m := n * area u v
  decide (0 < u ∧ u < v ∧ m.sqrt * m.sqrt = m)

def sides (n u v : ℕ) : Sides :=
  let r : ℚ := ((n * area u v).sqrt:ℚ) / area u v
  (((v:ℚ)^2-u^2)*r,2*u*v*r,((v:ℚ)^2+u^2)*r)

theorem valid_iff (n u v : ℕ) :
    valid n u v = true ↔ 0 < u ∧ u < v ∧ IsSquare (n * area u v) := by
  simp only [valid,decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨_,h.symm⟩
  · rintro ⟨k,hk⟩
    rw [hk,Nat.sqrt_eq]

theorem sides_correct {n u v : ℕ} (hn : 0 < n) (h : valid n u v = true) :
    Correct n (sides n u v) := by
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hu,hv,hs⟩ := h
  have hp : 0 < v^2-u^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hv (by decide))
  have ha : 0 < area u v := Nat.mul_pos (Nat.mul_pos hu (hu.trans hv)) hp
  have hq : (area u v:ℚ) = u*v*((v:ℚ)^2-u^2) := by
    rw [area,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    rfl
  let r : ℚ := ((n*area u v).sqrt:ℚ) / area u v
  have hz : 0 < (n*area u v).sqrt := Nat.sqrt_pos.mpr (Nat.mul_pos hn ha)
  have hr : 0 < r := by unfold r; positivity
  have hs' : (((n*area u v).sqrt:ℚ))^2 = (n:ℚ) * area u v := by
    rw [pow_two]
    exact_mod_cast hs
  have he : (area u v:ℚ) * r^2 = n := by
    unfold r
    rw [div_pow,hs']
    field_simp
  rw [hq] at he
  have huv : (u:ℚ) < v := by exact_mod_cast hv
  have hv' : 0 < v := hu.trans hv
  have hpos : 0 < (v:ℚ)^2-u^2 := sub_pos.mpr (by nlinarith [(show (0:ℚ) < u by positivity)])
  change 0 < ((v:ℚ)^2-u^2)*r ∧ 0 < 2*(u:ℚ)*v*r ∧ 0 < ((v:ℚ)^2+u^2)*r ∧
    (((v:ℚ)^2-u^2)*r)^2 + (2*(u:ℚ)*v*r)^2 = (((v:ℚ)^2+u^2)*r)^2 ∧
    (n:ℚ) = 2⁻¹ * (((v:ℚ)^2-u^2)*r) * (2*(u:ℚ)*v*r)
  refine ⟨mul_pos hpos hr,by positivity,by positivity,by ring,?_⟩
  linear_combination -he

private theorem parameter {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : a^2+b^2=c^2) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ 2*a*u*v=b*((v:ℚ)^2-u^2) := by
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
  refine ⟨u,v,by exact_mod_cast hu,by exact_mod_cast huv,?_⟩
  have h₁ := (div_eq_div_iff hv.ne' hac.ne').mp hp
  have h₂ : (c-a)*v = b*u := by
    apply mul_left_cancel₀ hac.ne'
    linear_combination -(v:ℚ) * h - b * h₁
  linear_combination (v:ℚ)*h₁ - (u:ℚ)*h₂

theorem complete {n : ℕ} (hn : 0 < n) (hex : HasArea n) :
    ∃ u v : ℕ, valid n u v = true := by
  obtain ⟨a,b,c,ht,hn'⟩ := hex
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  have hab : a*b = 2*(n:ℚ) := by rw [hn']; ring
  have hpos : 0 < a*b := by rw [hab]; positivity
  have ha : 0 < |a| := abs_pos.mpr (left_ne_zero_of_mul hpos.ne')
  have hb : 0 < |b| := abs_pos.mpr (right_ne_zero_of_mul hpos.ne')
  have hq : |a| * |b| = 2*(n:ℚ) := by rw [← abs_mul,abs_of_pos hpos,hab]
  obtain ⟨u,v,hu,hv,he⟩ := parameter ha hb (abs_nonneg c) (by simpa only [sq_abs] using ht)
  refine ⟨u,v,(valid_iff ..).mpr ⟨hu,hv,?_⟩⟩
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨|a| * u*v,?_⟩
  have hlt : u^2 ≤ v^2 := Nat.pow_le_pow_left hv.le _
  rw [area,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlt]
  push_cast
  linear_combination -((u:ℚ)*v*((v:ℚ)^2-u^2)/2)*hq - (|a| * (u:ℚ)*v/2)*he

def hit (n k : ℕ) : Bool :=
  valid n (Nat.unpair k).1 (Nat.unpair k).2

def decode (n k : ℕ) : Sides :=
  sides n (Nat.unpair k).1 (Nat.unpair k).2

theorem hit_iff {n : ℕ} (hn : 0 < n) : (∃ k : ℕ, hit n k = true) ↔ HasArea n := by
  constructor
  · rintro ⟨k,h⟩
    have hq : Correct n (decode n k) := sides_correct hn h
    exact ⟨_,_,_,hq.2.2.2⟩
  · intro h
    obtain ⟨u,v,hv⟩ := complete hn h
    exact ⟨Nat.pair u v,by simpa only [hit,Nat.unpair_pair] using hv⟩

/-- Search only with a proof that a successful pair exists. -/
def findSides (n : ℕ) (hn : 0 < n) (h : HasArea n) : Sides :=
  decode n (Nat.find ((hit_iff hn).mpr h))

theorem findSides_correct (n : ℕ) (hn : 0 < n) (h : HasArea n) :
    Correct n (findSides n hn h) :=
  sides_correct hn (Nat.find_spec ((hit_iff hn).mpr h))

private theorem stops (n limit : ℕ) :
    ∃ k : ℕ, k = (limit+1)^2 ∨ hit n k = true :=
  ⟨_,Or.inl rfl⟩

/-- Stop at a sentinel. No list of all pairs has to be allocated. -/
def firstIndex (n limit : ℕ) := Nat.find (stops n limit)

theorem firstIndex_spec {n limit : ℕ} (h : firstIndex n limit < (limit+1)^2) :
    hit n (firstIndex n limit) = true :=
  (Nat.find_spec (stops n limit)).resolve_left h.ne

/-- A finite search. A missing result only excludes the specified range. -/
def bounded (n limit : ℕ) : Option Sides :=
  if 0 < n ∧ firstIndex n limit < (limit+1)^2 then some (decode n (firstIndex n limit))
  else none

theorem bounded_correct {n limit : ℕ} {t : Sides} (h : bounded n limit = some t) :
    Correct n t := by
  unfold bounded at h
  split at h
  · rename_i he
    cases h
    exact sides_correct he.1 (firstIndex_spec he.2)
  · contradiction

theorem bounded_iff (n limit : ℕ) :
    (bounded n limit).isSome = true ↔
      0 < n ∧ ∃ u v : ℕ, v ≤ limit ∧ valid n u v = true := by
  have hm : (bounded n limit).isSome = true ↔
      0 < n ∧ firstIndex n limit < (limit+1)^2 := by
    unfold bounded
    split <;> simp_all
  rw [hm]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have he := firstIndex_spec h
    let k := firstIndex n limit
    let u := (Nat.unpair k).1
    let v := (Nat.unpair k).2
    have hv : valid n u v = true := he
    have hu := ((valid_iff ..).mp hv).2.1
    have hpair : Nat.pair u v = k := Nat.pair_unpair k
    simp only [Nat.pair,hu,↓reduceIte] at hpair
    refine ⟨u,v,?_,hv⟩
    by_contra! hl
    have h' := Nat.mul_self_le_mul_self (show limit+1 ≤ v by omega)
    change k < _ at h
    rw [pow_two] at h
    omega
  · rintro ⟨u,v,hl,hv⟩
    have hu := ((valid_iff ..).mp hv).2.1
    have he : hit n (Nat.pair u v) = true := by simpa only [hit,Nat.unpair_pair] using hv
    apply lt_of_le_of_lt (Nat.find_min' (stops n limit) (Or.inr he))
    simp only [Nat.pair,hu,↓reduceIte]
    nlinarith

end TunnellWitness

#print axioms TunnellWitness.hit_iff
#print axioms TunnellWitness.findSides_correct
#print axioms TunnellWitness.bounded_correct
#print axioms TunnellWitness.bounded_iff
