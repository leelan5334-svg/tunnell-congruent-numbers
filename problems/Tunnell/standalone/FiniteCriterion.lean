import standalone.PackedCounts
import standalone.Witness
import Mathlib.Algebra.Squarefree.Basic

/- Three forms of independently checked evidence for the bounded converse.
   The zero-count branch uses only the packed integer sums, never a rank
   theorem. For each entry the argument n is supplied by its position. -/

namespace TunnellFinite
open TunnellWitness

inductive Entry where
  | triangle (u v z : ℕ)
  | squareFactor (d : ℕ)
  | mismatch

def check (n : ℕ) : Entry → Bool
  | .triangle u v z => decide (0 < n ∧ 0 < u ∧ u < v ∧ n * area u v = z * z)
  | .squareFactor d => decide (1 < d ∧ n % (d*d) = 0)
  | .mismatch => !(pass n)

def scan : ℕ → List Entry → Bool
  | _, [] => true
  | n, p :: ps => check n p && scan (n+1) ps

def certify (lo hi : ℕ) (ps : List Entry) : Bool :=
  (lo + ps.length == hi) && scan lo ps

def Safe (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n < hi → Squarefree n → pass n = true → ∃ t, Correct n t

theorem check_triangle {n u v z : ℕ} (h : check n (.triangle u v z) = true) :
    Correct n (sides n u v) := by
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨hn,hu,hv,he⟩ := h
  exact sides_correct hn ((valid_iff ..).mpr ⟨hu,hv,z,he⟩)

theorem check_sound {n : ℕ} {p : Entry} (h : check n p = true)
    (hs : Squarefree n) (hp : pass n = true) : ∃ t, Correct n t := by
  cases p with
  | triangle u v z => exact ⟨_,check_triangle h⟩
  | squareFactor d =>
    simp only [check,decide_eq_true_eq] at h
    have hd : d*d ∣ n := Nat.dvd_of_mod_eq_zero h.2
    have he : d = 1 := Nat.isUnit_iff.mp (hs d hd)
    exact False.elim (h.1.ne he.symm)
  | mismatch => simp [check,hp] at h

theorem scan_safe {lo : ℕ} {ps : List Entry} (h : scan lo ps = true) :
    Safe lo (lo + ps.length) := by
  induction ps generalizing lo with
  | nil =>
    intro n hl hu
    simp only [List.length_nil,add_zero] at hu
    omega
  | cons p ps ih =>
    rw [scan,Bool.and_eq_true] at h
    intro n hl hu hs hp
    rw [List.length_cons] at hu
    by_cases hn : n = lo
    · subst n
      exact check_sound h.1 hs hp
    exact ih h.2 n (by omega) (by omega) hs hp

theorem certified (lo hi : ℕ) (ps : List Entry) (h : certify lo hi ps = true) :
    Safe lo hi := by
  rw [certify,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.1]
  exact scan_safe h.2

theorem combine {lo mid hi : ℕ} (a : Safe lo mid) (b : Safe mid hi) : Safe lo hi := by
  intro n hl hu
  rcases lt_or_ge n mid with hm|hm
  · exact a n hl hm
  · exact b n hm hu

theorem scaled {n s : ℕ} {t : Sides} (hs : 0 < s) (ht : Correct n t) :
    Correct (s*s*n) (t.1*s,t.2.1*s,t.2.2*s) := by
  obtain ⟨ha,hb,hc,ht,he⟩ := ht
  have hs' : (0:ℚ) < s := by exact_mod_cast hs
  refine ⟨mul_pos ha hs',mul_pos hb hs',mul_pos hc hs',?_,?_⟩
  · dsimp
    linear_combination (s:ℚ)^2 * ht
  · dsimp
    push_cast
    linear_combination (s:ℚ)^2 * he

theorem scaled_of_safe (h : Safe 1 10001) {m s : ℕ} (hm : m ≤ 10000)
    (hf : Squarefree m) (hs : 0 < s) (hp : pass m = true) :
    ∃ t, Correct (s*s*m) t := by
  obtain ⟨t,ht⟩ := h m (Nat.pos_of_ne_zero hf.ne_zero) (by omega) hf hp
  exact ⟨_,scaled hs ht⟩

theorem odd_of_safe (h : Safe 1 10001) :
    ∀ n : ℕ, n ≤ 10000 → Squarefree n → Odd n →
      let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n:ℤ) = 2*x^2 + 1*y^2 + t*z^2}
      2 * T 32 = T 8 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n:ℚ) = (2⁻¹:ℚ)*a*b := by
  intro n hn hs ho T he
  have h₀ : 0 < n := Nat.pos_of_ne_zero hs.ne_zero
  have hp : pass n = true := by
    simp only [pass,Nat.odd_iff.mp ho,↓reduceIte,beq_iff_eq]
    rw [digit_count 2 1 32 n (by decide) (by decide) (by decide) h₀ hn,
        digit_count 2 1 8 n (by decide) (by decide) (by decide) h₀ hn]
    exact he
  obtain ⟨t,ht⟩ := h n h₀ (by omega) hs hp
  exact ⟨_,_,_,ht.2.2.2⟩

theorem even_of_safe (h : Safe 1 10001) :
    ∀ n : ℕ, n ≤ 10000 → Squarefree n → Even n →
      let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n:ℤ) = 8*x^2 + 2*y^2 + t*z^2}
      2 * T 64 = T 16 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n:ℚ) = (2⁻¹:ℚ)*a*b := by
  intro n hn hs ho T he
  have h₀ : 0 < n := Nat.pos_of_ne_zero hs.ne_zero
  have hp : pass n = true := by
    simp only [pass,Nat.even_iff.mp ho,show (0:ℕ) ≠ 1 by decide,↓reduceIte,beq_iff_eq]
    rw [digit_count 8 2 64 n (by decide) (by decide) (by decide) h₀ hn,
        digit_count 8 2 16 n (by decide) (by decide) (by decide) h₀ hn]
    exact he
  obtain ⟨t,ht⟩ := h n h₀ (by omega) hs hp
  exact ⟨_,_,_,ht.2.2.2⟩

end TunnellFinite

#print axioms TunnellFinite.certified
#print axioms TunnellFinite.odd_of_safe
#print axioms TunnellFinite.even_of_safe
