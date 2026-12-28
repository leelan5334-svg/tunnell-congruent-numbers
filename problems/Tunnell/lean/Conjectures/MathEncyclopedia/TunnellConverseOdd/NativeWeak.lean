import Conjectures.MathEncyclopedia.TunnellConverseOdd.CountsCentral
import Mathlib.Analysis.Meromorphic.Order

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A second, independent adapter using the ordinary Hasse-Weil series
and a meromorphic continuation. Its order only sees the punctured germ.
In particular we never identify two arbitrary point values of meromorphic
functions merely because they agree on a half-plane.
-/

open Filter Topology

/-- The unfolded weak BSD statement on rational curves. -/
def NativeWeakBSD : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ M : ℂ → ℂ,
    (Meromorphic M ∧ ∀ s : ℂ, 3 / 2 < s.re → M s = E.LSeries s) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point

/-- Interface provided by the accepted Euler product theorem. -/
def RationalEulerProduct : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    HasProd (congruentLocalFactor E s) (E.LSeries s)

theorem meromorphic_agree_off_center {L M : ℂ → ℂ} (hL : Meromorphic L) (hM : Meromorphic M)
    (he : ∀ s : ℂ, 3 / 2 < s.re → L s = M s) :
    L =ᶠ[𝓝[≠] (1:ℂ)] M := by
  have h : MeromorphicOn (L-M) Set.univ := fun z _ => (hL z).sub (hM z)
  have hh : meromorphicOrderAt (L-M) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hu : ∀ᶠ s : ℂ in 𝓝 (2:ℂ), 3 / 2 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with s hs
    exact sub_eq_zero.mpr (he s hs)
  have hz := h.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ (1:ℂ)) hh
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with z hz'
  exact sub_eq_zero.mp hz'

theorem CurveAnalytic.eq_LSeries (hEuler : RationalEulerProduct)
    {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic] {L : ℂ → ℂ}
    (hL : CurveAnalytic E L) (s : ℂ) (hs : 3 / 2 < s.re) :
    L s = E.LSeries s :=
  (hL.2 s hs).unique (hEuler E s hs)

theorem CurveAnalytic.order_eq_finrank (hEuler : RationalEulerProduct) (hBSD : NativeWeakBSD)
    {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic] {L : ℂ → ℂ}
    (hL : CurveAnalytic E L) :
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
  obtain ⟨M,⟨hM,hm⟩,hr⟩ := hBSD E
  have he := meromorphic_agree_off_center (L := L) (fun z => (hL.1.analyticAt z).meromorphicAt)
    hM (fun s hs => (hL.eq_LSeries hEuler s hs).trans (hm s hs).symm)
  exact (meromorphicOrderAt_congr he).trans hr

theorem rank_of_native_weak (hEuler : RationalEulerProduct) (hBSD : NativeWeakBSD) :
    CentralRankOne := by
  intro n hs L hL hpos
  let _ : (congruentCurve n).IsElliptic := congruentCurve_isElliptic hs.ne_zero
  have hz := (one_le_analyticOrderAt_iff hL).mp hpos
  rw [Cardinal.one_le_iff_ne_zero]
  intro hr
  have he := hL.order_eq_finrank hEuler hBSD
  simp [Module.finrank,hr] at he
  obtain ⟨c,hc,ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero
    (hL.1.analyticAt 1).meromorphicAt he
  have h0 := (hL.1 1).continuousAt.continuousWithinAt (s := {1}ᶜ)
  exact hc ((tendsto_nhds_unique ht h0).trans hz)

theorem both_goals_of_native_weak (hEuler : RationalEulerProduct) (hBSD : NativeWeakBSD) :
    OddGoal ∧ EvenGoal :=
  both_goals_of_rank (rank_of_native_weak hEuler hBSD)

end Conjectures.MathEncyclopedia.TunnellConverseOdd
