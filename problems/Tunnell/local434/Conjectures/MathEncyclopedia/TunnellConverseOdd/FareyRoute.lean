import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyPath

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The two axial rays at the ends of a path are positive odd multiples
of the standard basis. Normalize both endpoint terms to denominator p.
-/

namespace Farey

structure Route where
  start : ℤ
  stop : ℤ
  interior : Interiors

namespace Route

def first (q : Route) : Ray := (q.start,0)
def last (q : Route) : Ray := (0,q.stop)

def mulRay (n : ℤ) (u : Ray) : Ray := (n*u.1,n*u.2)
def L (p : ℕ) (q : Route) := mulRay (p / q.start) (nextRay q.last q.interior)
def R (p : ℕ) (q : Route) := mulRay (p / q.stop) (prevRay q.first q.interior)
def fee (c b : ℤ) (q : Route) := pathFee c b q.first q.last q.interior

def valid {p : ℕ} (j : Line p) (q : Route) : Bool :=
  decide (0 < q.start ∧ q.start % 2 = 1 ∧ q.start ∣ (p:ℤ) ∧
          0 < q.stop ∧ q.stop % 2 = 1 ∧ q.stop ∣ (p:ℤ)) &&
    validPart j q.first q.last q.interior

lemma wt_mul (c b n : ℤ) (u : Ray) : wt c b (mulRay n u) = n * wt c b u := by
  unfold wt mulRay
  dsimp
  ring

lemma normalize {p n : ℤ} (hp : 0 < p) (ho : n % 2 = 1) (hd : n ∣ p)
    (d e : ℤ) : (alpha32 (n*d) : ℚ)*fr e (n*d) =
      (alpha32 d : ℚ)*fr (p/n*e) (p*d) := by
  have hx : p/n ≠ 0 := by
    intro h
    have H := Int.ediv_mul_cancel hd
    rw [h,zero_mul] at H
    omega
  have he : p*d = p/n*(n*d) := by rw [← mul_assoc,Int.ediv_mul_cancel hd]
  rw [alpha32_scale ho,he,fr_mul hx]

lemma wt_first (q : Route) (a b : ℤ) : wt a b q.first = q.start*a := by
  simp [wt,first,mul_comm]
lemma wt_last (q : Route) (a b : ℤ) : wt a b q.last = q.stop*b := by
  simp [wt,last,mul_comm]

theorem formula {p : ℕ} (hp : 0 < p) (ho : (p:ℤ) % 2 = 1)
    {a c r b : ℤ} (he : Edge a c r b) {s j : Line p} (hs : Hits a c r b s j)
    {q : Route} (hq : valid j q = true) :
    32 * (gap (branch s (fr a c)) - gap (branch s (fr r b))) =
      (alpha32 c : ℚ) * fr (wt c b (L p q)) ((p:ℤ)*c) +
      (alpha32 b : ℚ) * fr (wt c b (R p q)) ((p:ℤ)*b) + fee c b q := by
  rw [valid,Bool.and_eq_true] at hq
  obtain ⟨hu,huo,hud,hv,hvo,hvd⟩ := of_decide_eq_true hq.1
  have h := path_formula hp ho he hs hq.2
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  simp only [slope,wt_first,wt_last,fr_mul hu.ne',fr_mul hv.ne',arm] at h
  rw [normalize hp' huo hud,normalize hp' hvo hvd] at h
  rw [L,R,wt_mul,wt_mul]
  exact h

end Route
end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
