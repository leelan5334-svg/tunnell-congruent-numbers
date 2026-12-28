import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareySaw

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The two residue functions in the edge formula. We keep the factor of 32
in the integer table and divide only once, in the rational expression.
-/

namespace Farey

def alpha32 (b : ℤ) : ℤ :=
  if b % 2 = 1 then 1 else if b % 32 = 0 then -32 else 0

def ratio32 (c b : ℤ) := (c % 32 * (b % 32)^7) % 32

def beta32 (c b : ℤ) : ℤ :=
  if b % 2 = 1 then
    let t := ratio32 c b
    if t = 0 then 0 else t-16
  else 0

def pair32 (c b : ℤ) : ℤ := beta32 c b + beta32 b c

def side32 (c b : ℤ) : ℚ := ((alpha32 b : ℚ)*fr c b - beta32 c b) / 32

def edge32 (c b : ℤ) : ℚ := side32 c b + side32 b c

lemma ratio32_congr {c b t : ℤ} (hb : b % 2 = 1) (ht : 32 ∣ c-t*b) :
    ratio32 c b = t % 32 := by
  have hi : b*(b % 32)^7 ≡ 1 [ZMOD 32] := by
    unfold Int.ModEq
    rw [Int.mul_emod]
    have ho : (b % 32) % 2 = 1 := by omega
    have hl : 0 ≤ b % 32 := by omega
    have hu : b % 32 < 32 := by omega
    generalize b % 32 = s at *
    interval_cases s <;> first | contradiction | decide
  have hx : c ≡ t*b [ZMOD 32] := (Int.modEq_iff_dvd.mpr ht).symm
  have he : c*(b % 32)^7 ≡ t [ZMOD 32] := by
    refine (hx.mul_right _).trans ?_
    rw [mul_assoc]
    simpa only [mul_one] using hi.mul_left t
  unfold ratio32
  rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod]
  exact he

lemma ratio32_spec {b : ℤ} (c : ℤ) (hb : b % 2 = 1) :
    32 ∣ c - ratio32 c b*b := by
  obtain ⟨t,ht⟩ := odd32_ratio c hb
  rw [ratio32_congr hb ht]
  have ht' : 32 ∣ (t-t % 32)*b := dvd_mul_of_dvd_left (by omega : (32:ℤ) ∣ t-t % 32) b
  rw [sub_mul] at ht'
  omega

lemma alpha32_congr {b d : ℤ} (h : b ≡ d [ZMOD 32]) : alpha32 b = alpha32 d := by
  unfold Int.ModEq at h
  unfold alpha32
  split_ifs <;> omega

lemma beta32_congr {c b d e : ℤ} (h : c ≡ d [ZMOD 32]) (h' : b ≡ e [ZMOD 32]) :
    beta32 c b = beta32 d e := by
  unfold Int.ModEq at h h'
  unfold beta32 ratio32
  rw [h,h',show b % 2 = e % 2 by omega]

lemma odd_mul_mod {p : ℤ} (hp : p % 2 = 1) (b : ℤ) : (p*b) % 2 = b % 2 := by
  rw [Int.mul_emod,hp,one_mul,Int.emod_emod]

lemma alpha32_scale {p : ℤ} (hp : p % 2 = 1) (b : ℤ) : alpha32 (p*b) = alpha32 b := by
  have H : 32 ∣ p*b ↔ 32 ∣ b := by
    exact ⟨fun h => (odd32_coprime hp).symm.dvd_of_dvd_mul_left h,
      fun h => dvd_mul_of_dvd_right h p⟩
  unfold alpha32
  rw [odd_mul_mod hp]
  split_ifs <;> omega

lemma beta32_scale {p : ℤ} (hp : p % 2 = 1) (c b : ℤ) :
    beta32 (p*c) (p*b) = beta32 c b := by
  unfold beta32
  rw [odd_mul_mod hp]
  by_cases hb : b % 2 = 1
  · have H : 32 ∣ p*c - ratio32 c b*(p*b) := by
      rw [mul_left_comm (ratio32 c b),← mul_sub]
      exact dvd_mul_of_dvd_right (ratio32_spec c hb) p
    have ho : (p*b) % 2 = 1 := (odd_mul_mod hp _).trans hb
    rw [ratio32_congr ho H,show ratio32 c b % 32 = ratio32 c b by
      unfold ratio32; rw [Int.emod_emod]]
  rw [ite_eq_right hb,ite_eq_right hb]

lemma side32_scale {p : ℤ} (hp : p % 2 = 1) (c b : ℤ) :
    side32 (p*c) (p*b) = side32 c b := by
  rw [side32,side32,alpha32_scale hp,beta32_scale hp,fr_mul (by omega)]

lemma edge32_scale {p : ℤ} (hp : p % 2 = 1) (c b : ℤ) :
    edge32 (p*c) (p*b) = edge32 c b := by
  rw [edge32,edge32,side32_scale hp,side32_scale hp]

lemma beta32_saw {b c t : ℤ} (hb : b % 2 = 1) (ht : 32 ∣ c-t*b) :
    (beta32 c b : ℚ) / 32 = saw 32 t := by
  unfold beta32
  rw [ite_eq_left hb,ratio32_congr hb ht]
  dsimp only
  by_cases h : 32 ∣ t
  · rw [saw_of_dvd h,Int.emod_eq_zero_of_dvd h,ite_eq_left rfl]
    norm_num
  have hn : t % 32 ≠ 0 := by omega
  rw [ite_eq_right hn,saw,mark,ite_eq_right h,fr]
  push_cast
  ring

lemma edge32_formula (c b : ℤ) :
    32 * edge32 c b = (alpha32 b : ℚ)*fr c b + (alpha32 c : ℚ)*fr b c - pair32 c b := by
  unfold edge32 side32 pair32
  push_cast
  ring

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
