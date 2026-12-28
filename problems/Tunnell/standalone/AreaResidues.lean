import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.ModEq

namespace TunnellFamily

/-- Representatives for the six possible residues of a squarefree area. -/
def seed : ℕ → ℕ
  | 1 => 39
  | 2 => 6
  | 3 => 55
  | 5 => 7
  | 6 => 2
  | 7 => 23
  | _ => 0

private lemma seed_spec {r : ℕ} (hr : r < 8) (h4 : r % 4 ≠ 0) :
    0 < seed r % 128 ∧
      ((seed r * (seed r ^ 2 - 1) % 128 = 16*r ∧ r % 2 = 1) ∨
       (seed r * (seed r ^ 2 - 1) % 8 = r ∧ r % 4 = 2)) := by
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The four cases correspond to s odd, twice odd, four times odd, or divisible by 8. -/
private lemma square_classes (s : ℕ) :
    s*s % 8 = 1 ∨ s*s % 16 = 4 ∨ s*s % 128 = 16 ∨ s*s % 64 = 0 := by
  have check : ∀ x : Fin 128, x.val*x.val % 8 = 1 ∨ x.val*x.val % 16 = 4 ∨
      x.val*x.val % 128 = 16 ∨ x.val*x.val % 64 = 0 := by decide +kernel
  have hx := check ⟨s % 128, Nat.mod_lt _ (by decide)⟩
  dsimp only at hx
  have hs := Nat.mul_mod s s 128
  omega

/-- Removing any square factor that leaves a squarefree part preserves the
    prescribed residue of that part. -/
theorem kernel_residue {r v s m : ℕ} (hr : r < 8) (h4 : r % 4 ≠ 0)
    (hv : v % 128 = seed r % 128) (he : s * s * m = v * (v^2 - 1))
    (hm : Squarefree m) : m % 8 = r := by
  obtain ⟨hpos,ht⟩ := seed_spec hr h4
  have hvpos : 0 < v := by omega
  have hrpos : 0 < seed r := by omega
  have hmod : v ≡ seed r [MOD 128] := hv
  have hp : s*s*m % 128 = seed r * (seed r ^ 2 - 1) % 128 := by
    rw [he]
    exact hmod.mul (Nat.ModEq.sub_right (Nat.pow_pos hvpos) (Nat.pow_pos hrpos) (hmod.pow 2))
  have hm4 : m % 4 ≠ 0 := by
    intro hd
    have hu : IsUnit (2 : ℕ) := hm 2 (Nat.dvd_of_mod_eq_zero hd)
    exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp hu)
  have prod (d b : ℕ) (h : s*s % d = b) : s*s*m % d = b * (m % d) % d := by
    rw [Nat.mul_mod (s*s) m d,h]
  rcases square_classes s with h|h|h|h
  all_goals
    have eq := prod _ _ h
    omega

end TunnellFamily

#print axioms TunnellFamily.kernel_residue
