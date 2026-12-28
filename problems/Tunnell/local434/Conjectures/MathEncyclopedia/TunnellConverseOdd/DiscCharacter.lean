import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossWeights

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The primitive odd quadratic character of the negative discriminant.
The conductor is the product of its odd part and a factor in {1,4,8}.
We use integer arguments throughout, including at the cusp zero.
-/

def twoPart (n : ℕ) : ℕ := if n % 8 = 3 then 1 else if n % 8 = 1 then 4 else 8

def twoChar (n : ℕ) (a : ℤ) : ℤ :=
  if n % 8 = 3 then 1 else if n % 8 = 1 then ZMod.χ₄ a else ZMod.χ₈' a

def discChar (n : ℕ) (a : ℤ) : ℤ := twoChar n a * jacobiSym a (oddPart n)

lemma twoPart_cases (n : ℕ) : twoPart n = 1 ∨ twoPart n = 4 ∨ twoPart n = 8 := by
  unfold twoPart
  split_ifs <;> omega

lemma twoPart_pos (n : ℕ) : 0 < twoPart n := by rcases twoPart_cases n with h|h|h <;> omega

lemma twoPart_dvd_eight (n : ℕ) : twoPart n ∣ 8 := by
  rcases twoPart_cases n with h|h|h <;> rw [h] <;> decide

lemma scale_twoPart {k : OrderKind} {n : ℕ} (h : OrderMatches k n) :
    kScale k * twoPart n = 32 := by
  cases k <;> simp only [OrderMatches] at h <;> simp only [kScale,twoPart] <;> split_ifs <;> omega

lemma quadDisc_eq_twoPart_mul {n : ℕ} (hn : IsTunnellN n) :
    quadDisc n = twoPart n * oddPart n := by
  have H := hn.2
  unfold quadDisc twoPart oddPart
  split_ifs <;> omega

lemma twoPart_coprime {n : ℕ} (hn : IsTunnellN n) : Nat.Coprime (twoPart n) (oddPart n) :=
  Nat.Coprime.of_dvd_left (twoPart_dvd_eight _)
    ((Nat.coprime_two_left.mpr (oddPart_odd hn)).pow_left 3)

lemma twoChar_one (n : ℕ) : twoChar n 1 = 1 := by simp [twoChar]

lemma twoChar_mul (n : ℕ) (a b : ℤ) :
    twoChar n (a*b) = twoChar n a * twoChar n b := by
  unfold twoChar
  split_ifs <;> simp only [Int.cast_mul,map_mul,one_mul]

lemma twoChar_congr {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (twoPart n : ℤ)]) :
    twoChar n a = twoChar n b := by
  unfold twoChar
  unfold twoPart at h
  split_ifs at h ⊢
  · rfl
  · rw [show (a:ZMod 4) = b by rw [ZMod.intCast_eq_intCast_iff]; exact h]
  · rw [show (a:ZMod 8) = b by rw [ZMod.intCast_eq_intCast_iff]; exact h]

lemma twoChar_values (n : ℕ) (a : ℤ) : twoChar n a = 0 ∨ twoChar n a = 1 ∨ twoChar n a = -1 := by
  unfold twoChar
  rw [ZMod.χ₄_int_eq_if_mod_four,ZMod.χ₈'_int_eq_if_mod_eight]
  split_ifs <;> omega

lemma coprime_of_twoChar_ne_zero {n : ℕ} {a : ℤ} (h : twoChar n a ≠ 0) :
    IsCoprime a (twoPart n : ℤ) := by
  by_cases he : n % 8 = 3
  · rw [twoPart,ite_eq_left he,Nat.cast_one]
    exact ⟨0,1,by ring⟩
  have ho : a % 2 = 1 := by
    unfold twoChar at h
    rw [ite_eq_right he,ZMod.χ₄_int_eq_if_mod_four,ZMod.χ₈'_int_eq_if_mod_eight] at h
    split_ifs at h <;> omega
  have h₂ : IsCoprime a 2 := ⟨1,-(a/2),by omega⟩
  have h₈ : IsCoprime a 8 := by rw [← show (2:ℤ)^3 = 8 by decide]; exact h₂.pow_right
  exact h₈.of_isCoprime_of_dvd_right (by exact_mod_cast twoPart_dvd_eight n)

lemma discChar_one (n : ℕ) : discChar n 1 = 1 := by
  rw [discChar,twoChar_one,jacobiSym.one_left,one_mul]

lemma discChar_mul (n : ℕ) (a b : ℤ) : discChar n (a*b) = discChar n a * discChar n b := by
  rw [discChar,discChar,discChar,twoChar_mul,jacobiSym.mul_left]
  ring

lemma discChar_values (n : ℕ) (a : ℤ) :
    discChar n a = 0 ∨ discChar n a = 1 ∨ discChar n a = -1 := by
  rw [discChar]
  rcases twoChar_values n a with h|h|h <;>
    rcases jacobiSym.trichotomy a (oddPart n) with e|e|e <;> rw [h,e] <;> decide

section
variable {n : ℕ} [hn : Fact (IsTunnellN n)]

lemma discChar_congr {a b : ℤ} (h : a ≡ b [ZMOD (quadDisc n : ℤ)]) :
    discChar n a = discChar n b := by
  rw [quadDisc_eq_twoPart_mul hn.out,Nat.cast_mul] at h
  rw [discChar,discChar,twoChar_congr (h.of_dvd (dvd_mul_right _ _)),
    jacobiSym.mod_left' (h.of_dvd (dvd_mul_left _ _))]

lemma discChar_coprime {a : ℤ} (h : discChar n a ≠ 0) :
    IsCoprime a (quadDisc n : ℤ) := by
  rw [discChar,mul_ne_zero_iff] at h
  rw [quadDisc_eq_twoPart_mul hn.out,Nat.cast_mul]
  apply (coprime_of_twoChar_ne_zero h.1).mul_right
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hg
  exact h.2 (jacobiSym.eq_zero_iff.mpr ⟨(oddPart_pos hn.out).ne',hg⟩)

lemma discChar_ne_zero {a : ℤ} (h : IsCoprime a (quadDisc n : ℤ)) :
    discChar n a ≠ 0 := by
  obtain ⟨u,v,hu⟩ := h
  have ht : a*u ≡ 1 [ZMOD (quadDisc n : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨v,by linear_combination -hu⟩
  have hh := discChar_congr ht
  rw [discChar_mul,discChar_one] at hh
  exact left_ne_zero_of_mul (by rw [hh]; decide)

lemma discChar_neg_one (n : ℕ) [hn : Fact (IsTunnellN n)] : discChar n (-1) = -1 := by
  rw [discChar,jacobiSym.at_neg_one (oddPart_odd hn.out),ZMod.χ₄_nat_eq_if_mod_four]
  have hh := hn.out.2
  unfold twoChar oddPart
  rw [ZMod.χ₄_int_eq_if_mod_four,ZMod.χ₈'_int_eq_if_mod_eight]
  split_ifs <;> omega

lemma discChar_neg (n : ℕ) [Fact (IsTunnellN n)] (a : ℤ) : discChar n (-a) = -discChar n a := by
  rw [← neg_one_mul a,discChar_mul,discChar_neg_one,neg_one_mul]

lemma discChar_zero (n : ℕ) [Fact (IsTunnellN n)] : discChar n 0 = 0 := by
  have h := discChar_neg n 0
  rw [neg_zero] at h
  omega

end

end Conjectures.MathEncyclopedia.TunnellConverseOdd
