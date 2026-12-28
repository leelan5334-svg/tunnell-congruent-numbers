import Mathlib.Data.Nat.Squarefree
import standalone.Witness
import standalone.ForcedFactor
import standalone.AreaResidues

/- A construction of unbounded squarefree triangle areas with a specified
   odd squarefree divisor. This part needs no analytic or rank hypothesis. -/

namespace TunnellFamily

open TunnellWitness

theorem area_of_parameter {v s m : ℕ} (hv : 1 < v) (hm : 0 < m)
    (he : s*s*m = v*(v^2-1)) :
    Correct m (sides m 1 v) := by
  apply sides_correct hm
  refine (valid_iff ..).mpr ⟨by decide,hv,m*s,?_⟩
  simp only [area,one_mul,one_pow,← he]
  ring

theorem unbounded_areas (B d r : ℕ) (ho : Odd d) (hd : Squarefree d)
    (hr : r < 8) (h4 : r % 4 ≠ 0) :
    ∃ n : ℕ, B < n ∧ d ∣ n ∧ n % 8 = r ∧ Squarefree n ∧
      ∃ t : Sides, Correct n t := by
  obtain ⟨v,hv,hmod,hfactor⟩ := forced_parameter (seed r) B d ho hd
  have hpos : 0 < v*(v^2-1) :=
    Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (by nlinarith))
  obtain ⟨n,s,hn,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hpos
  rw [pow_two s] at he
  obtain ⟨hdn,hbn⟩ := hfactor s n he
  exact ⟨n,hbn,hdn,kernel_residue hr h4 hmod he hs,hs,_,area_of_parameter hv hn he⟩

end TunnellFamily

#print axioms TunnellFamily.area_of_parameter
#print axioms TunnellFamily.unbounded_areas
