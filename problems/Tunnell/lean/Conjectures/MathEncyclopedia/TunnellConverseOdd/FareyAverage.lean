import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyHecke
import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscPrimitive

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Unnormalized character averages on rational grids. We use ordinary
integer representatives in a finite range and prove the reindexing law
for any invertible multiplier of the grid.
-/

namespace Farey

def residue (N : ℕ) (a : ℤ) : ℕ := (a % (N:ℤ)).toNat

lemma residue_mem {N : ℕ} (hN : 0 < N) (a : ℤ) : residue N a ∈ Finset.range N := by
  have hm : 0 < (N:ℤ) := by omega
  have := Int.emod_lt_of_pos a hm
  unfold residue
  rw [Finset.mem_range]
  omega

lemma residue_congr {N : ℕ} (hN : 0 < N) (a : ℤ) :
    (residue N a : ℤ) ≡ a [ZMOD (N:ℤ)] := by
  unfold Int.ModEq residue
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_emod]

lemma range_congr_eq {N i j : ℕ} (hi : i ∈ Finset.range N) (hj : j ∈ Finset.range N)
    (h : (i:ℤ) ≡ j [ZMOD (N:ℤ)]) : i = j := by
  rw [Finset.mem_range] at hi hj
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

lemma fr_congr {R : Type*} {F : ℚ → R} (hf : Function.Periodic F 1)
    {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : a ≡ b [ZMOD (N:ℤ)]) :
    F (fr a N) = F (fr b N) := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  rw [show b = a+z*(N:ℤ) by linear_combination hz,fr_add (by omega)]
  simpa using (hf.int_mul z (fr a N)).symm

lemma mul_residue_inv {N : ℕ} (hN : 0 < N) {v u : ℤ} (hu : v*u ≡ 1 [ZMOD (N:ℤ)])
    {i : ℕ} (hi : i ∈ Finset.range N) :
    residue N (v*(residue N (u*i):ℤ)) = i := by
  apply range_congr_eq (residue_mem hN _) hi
  refine (residue_congr hN _).trans (((residue_congr hN _).mul_left v).trans ?_)
  rw [← mul_assoc]
  simpa only [one_mul] using hu.mul_right (i:ℤ)

lemma coprime_cast {a N : ℕ} : IsCoprime (a:ℤ) (N:ℤ) ↔ a.Coprime N := by
  rw [Int.isCoprime_iff_nat_coprime]
  simp

def average {R : Type*} [Ring R] (n N : ℕ) (F : ℚ → R) : R :=
  ∑ i ∈ Finset.range N, (discChar n i : R) * F (fr i N)

section
variable {R : Type*} [CommRing R] {n N : ℕ} [hn : Fact (IsTunnellN n)]

lemma average_mul (hd : quadDisc n ∣ N) (hN : 0 < N) {u : ℤ} (hu : IsCoprime u (N:ℤ))
    {F : ℚ → R} (hf : Function.Periodic F 1) :
    average n N F = (discChar n u : R) * average n N (fun x => F (u*x)) := by
  obtain ⟨v,w,hw⟩ := hu
  have hv : v*u ≡ 1 [ZMOD (N:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨w,by linear_combination -hw⟩
  have hv' : u*v ≡ 1 [ZMOD (N:ℤ)] := by rwa [mul_comm]
  rw [average,average,Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun i => residue N (u*i)) (fun i => residue N (v*i))
    (fun _ _ => residue_mem hN _) (fun _ _ => residue_mem hN _)
    (fun _ hi => mul_residue_inv hN hv hi) (fun _ hi => mul_residue_inv hN hv' hi) ?_
  intro i _
  have hm := residue_congr hN (u*i)
  have hχ := discChar_congr (n := n) (hm.of_dvd (by exact_mod_cast hd))
  rw [hχ,fr_congr hf hN hm,discChar_mul,Int.cast_mul,mul_assoc]
  rw [fr,fr,Int.cast_mul,mul_div_assoc]

lemma average_congr_units {F G : ℚ → R}
    (h : ∀ i ∈ Finset.range N, IsCoprime (i:ℤ) (quadDisc n : ℤ) →
      F (fr i N) = G (fr i N)) : average n N F = average n N G := by
  unfold average
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hc : discChar n i = 0
  · simp only [hc,Int.cast_zero,zero_mul]
  rw [h i hi (discChar_coprime hc)]

end

lemma average_add {R : Type*} [Ring R] (n N : ℕ) (F G : ℚ → R) :
    average n N (fun x => F x + G x) = average n N F + average n N G := by
  simp only [average,mul_add,Finset.sum_add_distrib]

lemma average_sub {R : Type*} [Ring R] (n N : ℕ) (F G : ℚ → R) :
    average n N (fun x => F x - G x) = average n N F - average n N G := by
  simp only [average,mul_sub,Finset.sum_sub_distrib]

lemma average_scale {R : Type*} [CommRing R] (n N : ℕ) (c : R) (F : ℚ → R) :
    average n N (fun x => c * F x) = c * average n N F := by
  simp only [average,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
