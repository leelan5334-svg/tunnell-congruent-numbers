import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Kernel-computable simultaneous counts on [1,10000].
   A base-2^23 digit holds an entire coefficient. There are only 201^3
   points in the enclosing box, so different digits cannot interfere.
   Terms whose exponent exceeds 10000 are moved to exponent 10001. -/

namespace TunnellFinite
open Finset

def radix : ℕ := 8388608

def fastAxis (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => fastAxis a k + 2 * (1 <<< (23 * min (a*(k+1)*(k+1)) 10001))

def packed (a b c : ℕ) : ℕ :=
  fastAxis a 100 * fastAxis b 100 * fastAxis c 100

def digit (P n : ℕ) : ℕ := (P >>> (23*n)) % radix

def pass (n : ℕ) : Bool :=
  if n % 2 = 1 then 2 * digit (packed 2 1 32) n == digit (packed 2 1 8) n
  else 2 * digit (packed 8 2 64) n == digit (packed 8 2 16) n


/-- Extract one coefficient, with an explicit bound ruling out carries. -/
theorem extract_digit {α : Type} (s : Finset α) (f : α → ℕ) (B n : ℕ)
    (hb : 0 < B) (hs : s.card < B) (hn : 0 < n) :
    ((∑ i ∈ s, B ^ f i) / B ^ n) % B = (s.filter fun i => f i = n).card := by
  let low i := if f i < n then B ^ f i else 0
  let mid i := if f i = n then 1 else 0
  let high i := if n < f i then B ^ (f i - n - 1) else 0
  have split (i : α) : B ^ f i = low i + B^n * (mid i + B * high i) := by
    rcases lt_trichotomy (f i) n with h|h|h
    · simp [low,mid,high,h,h.ne,h.not_gt]
    · simp [low,mid,high,h]
    · simp [low,mid,high,h,h.not_gt,h.ne']
      rw [← pow_succ',← pow_add]
      congr 1
      omega
  have loBound : ∑ i ∈ s, low i < B ^ n := by
    calc
      _ ≤ ∑ _ ∈ s, B ^ (n - 1) := by
        apply sum_le_sum
        intro i _
        unfold low
        split
        · exact Nat.pow_le_pow_right hb (by omega)
        · exact Nat.zero_le _
      _ = s.card * B ^ (n - 1) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ < B * B ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos hb)
      _ = B ^ n := by rw [← pow_succ',Nat.sub_add_cancel hn]
  have midEq : ∑ i ∈ s, mid i = (s.filter fun i => f i = n).card := by
    simp only [mid,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [sum_congr rfl (fun i _ => split i),sum_add_distrib,← mul_sum,sum_add_distrib,
    ← mul_sum,midEq,Nat.add_mul_div_left _ _ (Nat.pow_pos hb),Nat.div_eq_of_lt loBound,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le ..) hs)]

def weight (a : ℕ) (x : ℤ) : ℕ := min (a*x.natAbs*x.natAbs) 10001

lemma shiftWeight (n : ℕ) : (1:ℕ) <<< (23*n) = radix ^ n := by
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

lemma axis_sum (a k : ℕ) :
    fastAxis a k = ∑ x ∈ Icc (-(k:ℤ)) (k:ℤ), radix ^ weight a x := by
  induction k with
  | zero => simp [fastAxis,weight]
  | succ k ih =>
    have cut : Icc (-((k+1:ℕ):ℤ)) ((k+1:ℕ):ℤ) =
        insert (-((k+1:ℕ):ℤ)) (insert ((k+1:ℕ):ℤ) (Icc (-(k:ℤ)) (k:ℤ))) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have h₁ : (-((k+1:ℕ):ℤ)) ∉ insert ((k+1:ℕ):ℤ) (Icc (-(k:ℤ)) (k:ℤ)) := by
      simp only [mem_insert,mem_Icc]
      omega
    have h₂ : ((k+1:ℕ):ℤ) ∉ Icc (-(k:ℤ)) (k:ℤ) := by
      simp only [mem_Icc]
      omega
    rw [cut,sum_insert h₁,sum_insert h₂,fastAxis,ih,shiftWeight]
    simp only [weight,Int.natAbs_neg,Int.natAbs_natCast]
    omega

def axes : Finset ℤ := Icc (-100) 100
def box : Finset (ℤ × ℤ × ℤ) := axes ×ˢ axes ×ˢ axes
def total (a b c : ℕ) (p : ℤ × ℤ × ℤ) :=
  weight a p.1 + weight b p.2.1 + weight c p.2.2

lemma box_bound : box.card < radix := by
  rw [box,card_product,card_product,axes,Int.card_Icc]
  decide

lemma packed_sum (a b c : ℕ) : packed a b c = ∑ p ∈ box, radix ^ total a b c p := by
  rw [packed,axis_sum,axis_sum,axis_sum]
  simp only [box,axes,total,sum_product,pow_add,← sum_mul,← mul_sum,Nat.cast_ofNat]

lemma digit_sum (a b c n : ℕ) (hn : 0 < n) :
    digit (packed a b c) n = (box.filter fun p => total a b c p = n).card := by
  rw [digit,packed_sum,Nat.shiftRight_eq_div_pow,pow_mul]
  exact extract_digit box _ radix n (by decide) box_bound hn

lemma cast_weight (a : ℕ) (x : ℤ) :
    (weight a x : ℤ) = min ((a:ℤ) * x^2) 10001 := by
  rw [weight,mul_assoc,← pow_two,Nat.cast_min,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq]
  rfl

lemma total_iff (a b c n : ℕ) (x y z : ℤ) (hn : n ≤ 10000) :
    total a b c (x,y,z) = n ↔ (n:ℤ) = a*x^2 + b*y^2 + c*z^2 := by
  have hx : 0 ≤ (a:ℤ)*x^2 := by positivity
  have hy : 0 ≤ (b:ℤ)*y^2 := by positivity
  have hz : 0 ≤ (c:ℤ)*z^2 := by positivity
  rw [← Nat.cast_inj (R := ℤ)]
  simp only [total,Nat.cast_add,cast_weight]
  omega

lemma small_axis {a : ℕ} (ha : 0 < a) {x : ℤ} (h : (a:ℤ)*x^2 ≤ 10000) :
    x ∈ axes := by
  have ha' : (1:ℤ) ≤ a := by omega
  have h' : x^2 ≤ (10000:ℤ) := le_trans (le_mul_of_one_le_left (sq_nonneg x) ha') h
  rw [axes,mem_Icc]
  constructor <;> nlinarith [sq_nonneg (x-100),sq_nonneg (x+100)]

/-- The four fast tests use exactly the signed, ordered integer counts. -/
theorem digit_count (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₀ : 0 < n) (hn : n ≤ 10000) :
    digit (packed a b c) n =
      Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n:ℤ) = a*x^2 + b*y^2 + c*z^2} := by
  rw [digit_sum a b c n h₀,← Set.ncard_coe_finset]
  apply congrArg (fun s : Set (ℤ × ℤ × ℤ) => s.ncard)
  ext ⟨x,y,z⟩
  simp only [mem_coe,mem_filter,box,mem_product,Set.mem_ofPred_eq,total_iff a b c n x y z hn]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hx : 0 ≤ (a:ℤ)*x^2 := by positivity
  have hy : 0 ≤ (b:ℤ)*y^2 := by positivity
  have hz : 0 ≤ (c:ℤ)*z^2 := by positivity
  exact ⟨small_axis ha (by omega),small_axis hb (by omega),small_axis hc (by omega)⟩

end TunnellFinite

#print axioms TunnellFinite.extract_digit
#print axioms TunnellFinite.digit_count
