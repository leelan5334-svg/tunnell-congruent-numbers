import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyAverage
import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyCount

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Grid points with a marked Farey interval. The data C,B,U,V are positive
integers with C*U+B*V=N, C divisible by 32 and coprime to B.
The interval endpoints and the numerator in [0,N) are uniquely recoverable.
-/

namespace Farey

abbrev Site := Σ _j : ℕ, Arc

noncomputable def sites (N : ℕ) : Finset Site :=
  (Finset.range N).sigma fun i => (cover_finite (fr i N)).toFinset

lemma mem_sites {N i : ℕ} {s : Arc} :
    ⟨i,s⟩ ∈ sites N ↔ i ∈ Finset.range N ∧ s.Inside (fr i N) ∧ 32 ∣ s.c := by
  rw [sites,Finset.mem_sigma,Set.Finite.mem_toFinset]
  rfl

lemma sites_average (n N : ℕ) :
    (∑ x ∈ sites N, (discChar n x.1 : ℚ)) = average n N W := by
  rw [sites,Finset.sum_sigma,average]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ _s ∈ (cover_finite (fr i N)).toFinset, (discChar n i : ℚ)) = _
  rw [Finset.sum_const,nsmul_eq_mul,W,Set.ncard_eq_toFinset_card _ (cover_finite _)]
  exact mul_comm _ _

structure Coords where
  C : ℕ
  B : ℕ
  U : ℕ
  V : ℕ

structure Coords.Good (N : ℕ) (d : Coords) : Prop where
  Cpos : 0 < d.C
  Bpos : 0 < d.B
  Upos : 0 < d.U
  Vpos : 0 < d.V
  level : 32 ∣ d.C
  cop : d.C.Coprime d.B
  norm : d.C*d.U+d.B*d.V = N

def datum (N : ℕ) (x : Site) : Coords :=
  ⟨x.2.c.toNat,x.2.b.toNat,(x.2.U x.1 N).toNat,(x.2.V x.1 N).toNat⟩

lemma datum_spec {N : ℕ} {x : Site} (hx : x ∈ sites N) :
    ((datum N x).C:ℤ) = x.2.c ∧ ((datum N x).B:ℤ) = x.2.b ∧
    ((datum N x).U:ℤ) = x.2.U x.1 N ∧ ((datum N x).V:ℤ) = x.2.V x.1 N := by
  obtain ⟨hi,h,_⟩ := mem_sites.mp hx
  have hp : 0 < (N:ℤ) := by rw [Finset.mem_range] at hi; omega
  obtain ⟨he,hu,hv⟩ := (x.2.inside_fr x.1 hp).mp h
  exact ⟨Int.toNat_of_nonneg he.pos.le,Int.toNat_of_nonneg he.pos'.le,
    Int.toNat_of_nonneg hu.le,Int.toNat_of_nonneg hv.le⟩

lemma datum_good {N : ℕ} {x : Site} (hx : x ∈ sites N) : (datum N x).Good N := by
  obtain ⟨hc,hb,hu,hv⟩ := datum_spec hx
  obtain ⟨hi,h,h32⟩ := mem_sites.mp hx
  have hp : 0 < (N:ℤ) := by rw [Finset.mem_range] at hi; omega
  obtain ⟨he,hU,hV⟩ := (x.2.inside_fr x.1 hp).mp h
  have hc' := he.pos
  have hb' := he.pos'
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [← hc] at h32
    exact_mod_cast h32
  · rw [← coprime_cast,hc,hb]
    exact he.coprime
  · have H := Arc.uv_c he x.1 N
    rw [← hc,← hb,← hu,← hv] at H
    exact_mod_cast H

lemma datum_inj (N : ℕ) : Set.InjOn (datum N) ↑(sites N) := by
  rintro ⟨i,s⟩ hx ⟨j,t⟩ hy he
  obtain ⟨hc,hb,hu,hv⟩ := datum_spec hx
  rw [he] at hc hb hu hv
  obtain ⟨hc',hb',hu',hv'⟩ := datum_spec hy
  rw [hc'] at hc
  rw [hb'] at hb
  rw [hu'] at hu
  rw [hv'] at hv
  change t.c = s.c at hc
  change t.b = s.b at hb
  change t.U j N = s.U i N at hu
  change t.V j N = s.V i N at hv
  obtain ⟨hi,hs,_⟩ := mem_sites.mp hx
  obtain ⟨hj,_,_⟩ := mem_sites.mp hy
  have hp : (0:ℤ) < N := by rw [Finset.mem_range] at hi; omega
  have hij : (i:ℤ) ≡ j [ZMOD (N:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨s.a*t.r - s.r*t.a,?_⟩
    have H := Arc.uv_a hs.1 i N
    rw [← hu,← hv,Arc.U,Arc.V,hb,hc] at H
    linear_combination H - (j:ℤ)*hs.1.det
  have hi' := range_congr_eq hi hj hij
  subst j
  have ht : t = s := Arc.packed_injective i hp (by
    unfold Arc.packed
    rw [hc,hb,hu,hv])
  rw [ht]

theorem datum_surj {d : Coords} {N : ℕ} (h : d.Good N) :
    ∃ x ∈ sites N, datum N x = d := by
  have hc : 0 < (d.C:ℤ) := by exact_mod_cast h.Cpos
  have hb : 0 < (d.B:ℤ) := by exact_mod_cast h.Bpos
  have hu : 0 < (d.U:ℤ) := by exact_mod_cast h.Upos
  have hv : 0 < (d.V:ℤ) := by exact_mod_cast h.Vpos
  have hN : 0 < N := h.norm ▸ Nat.add_pos_left (Nat.mul_pos h.Cpos h.Upos) _
  have hD : (d.C:ℤ)*d.U+(d.B:ℤ)*d.V = N := by exact_mod_cast h.norm
  obtain ⟨w,A,hw⟩ := coprime_cast.mpr h.cop
  let r := -w
  have hdet : A*d.B-r*d.C = 1 := by unfold r; linear_combination hw
  let j := residue N (A*d.U+r*d.V)
  have hj : A*d.U+r*d.V ≡ (j:ℤ) [ZMOD (N:ℤ)] := (residue_congr hN _).symm
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hj
  let s : Arc := ⟨A+z*d.C,d.C,r+z*d.B,d.B⟩
  have he : Edge s.a s.c s.r s.b := by
    refine ⟨hc,hb,?_⟩
    dsimp only [s]
    linear_combination hdet
  have hU : s.U j N = d.U := by
    simp only [Arc.U,s]
    linear_combination (d.B:ℤ)*hz + (d.U:ℤ)*hdet + r*hD
  have hV : s.V j N = d.V := by
    simp only [Arc.V,s]
    linear_combination -(d.C:ℤ)*hz + (d.V:ℤ)*hdet - A*hD
  refine ⟨⟨j,s⟩,mem_sites.mpr ⟨residue_mem hN _,?_,?_⟩,?_⟩
  · rw [Arc.inside_fr _ _ (by omega : (0:ℤ) < N),hU,hV]
    exact ⟨he,hu,hv⟩
  · change (32:ℤ) ∣ (d.C:ℤ)
    exact_mod_cast h.level
  · change (⟨s.c.toNat,s.b.toNat,(s.U j N).toNat,(s.V j N).toNat⟩ : Coords) = d
    rw [hU,hV]
    simp only [s,Int.toNat_natCast]

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
