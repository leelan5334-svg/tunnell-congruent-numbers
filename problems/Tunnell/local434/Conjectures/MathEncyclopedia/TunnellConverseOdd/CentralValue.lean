import Conjectures.MathEncyclopedia.TunnellConverseOdd.CurveLFunction
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossReduction

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The entire L-function specified by the local polynomials is unique. This
identifies the value in the analytic problem without naming any particular
construction of analytic continuation. The three root-number minus cases
are settled unconditionally here.
-/

open scoped Topology

def CurveAnalytic (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (congruentLocalFactor E s) (L s)

def HasCentralZero (n : ℕ) : Prop := ∃ L, CurveAnalytic (congruentCurve n) L ∧ L 1 = 0

theorem CurveAnalytic.unique {E : WeierstrassCurve.Affine ℚ} {L M : ℂ → ℂ}
    (hL : CurveAnalytic E L) (hM : CurveAnalytic E M) : L = M := by
  have hℒ : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL.1.analyticAt z
  have hℳ : AnalyticOnNhd ℂ M Set.univ := fun z _ => hM.1.analyticAt z
  have hev : L =ᶠ[𝓝 (2 : ℂ)] M := by
    have h : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 3 / 2 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    exact h.mono fun s hs => (hL.2 s hs).unique (hM.2 s hs)
  exact funext fun z => hℒ.eqOn_of_preconnected_of_eventuallyEq hℳ isPreconnected_univ
    (Set.mem_univ _) hev (Set.mem_univ z)

theorem curveAnalytic_existsUnique {n : ℕ} (hs : Squarefree n) :
    ∃! L : ℂ → ℂ, CurveAnalytic (congruentCurve n) L := by
  have hex : ∃ L : ℂ → ℂ, CurveAnalytic (congruentCurve n) L := by
    by_cases he : Even n
    · obtain ⟨m,rfl,hs',ho⟩ := squarefree_even_factor hs he
      let _ : NeZero m := ⟨hs'.ne_zero⟩
      exact ⟨_,hasProd_congruentCurve_fCongruentEven hs' ho⟩
    · let _ : NeZero n := ⟨hs.ne_zero⟩
      exact ⟨_,hasProd_congruentCurve_fCongruentOdd hs (Nat.not_even_iff_odd.mp he)⟩
  obtain ⟨L,hL⟩ := hex
  exact ⟨L,hL,fun _ h => h.unique hL⟩

lemma centralZero_iff {n : ℕ} {L : ℂ → ℂ} (hL : CurveAnalytic (congruentCurve n) L) :
    HasCentralZero n ↔ L 1 = 0 := by
  refine ⟨?_,fun h => ⟨L,hL,h⟩⟩
  rintro ⟨M,hM,h⟩
  rwa [hL.unique hM]

lemma centralZero_iff_odd {m : ℕ} [NeZero m] (hs : Squarefree m) (ho : Odd m) :
    HasCentralZero m ↔ ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentOdd m) 1 = 0 :=
  centralZero_iff (hasProd_congruentCurve_fCongruentOdd hs ho)

lemma centralZero_iff_even {m : ℕ} [NeZero m] (hs : Squarefree m) (ho : Odd m) :
    HasCentralZero (2 * m) ↔ ModularForm.L (by norm_num : (0 : ℤ) < 2) (fCongruentEven m) 1 = 0 :=
  centralZero_iff (hasProd_congruentCurve_fCongruentEven hs ho)

theorem centralZero_automatic {n : ℕ} (hs : Squarefree n)
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : HasCentralZero n := by
  by_cases he : Even n
  · obtain ⟨m,rfl,hs',ho⟩ := squarefree_even_factor hs he
    let _ : NeZero m := ⟨hs'.ne_zero⟩
    exact (centralZero_iff_even hs' ho).mpr
      (L_fCongruentEven_one_eq_zero_of_mod_four (by omega))
  · let _ : NeZero n := ⟨hs.ne_zero⟩
    have ho := Nat.not_even_iff_odd.mp he
    have hodd := Nat.odd_iff.mp ho
    exact (centralZero_iff_odd hs ho).mpr (L_fCongruentOdd_one_eq_zero_of_mod_eight (by omega))

/-- The analytic implication still required at root number plus one. -/
def GrossCentral : Prop :=
  ∀ (n : ℕ) [Fact (IsTunnellN n)] (k : OrderKind), OrderMatches k n → GrossZero k n →
    HasCentralZero n

/-- The full central-value implication. -/
def CountsCentral : Prop :=
  ∀ n : ℕ, Squarefree n → TunnellCounts n → HasCentralZero n

theorem grossCentral_iff_countsCentral : GrossCentral ↔ CountsCentral := by
  constructor
  · intro H n hs hc
    rcases squarefree_mod_eight hs with hn|hauto
    · let _ : Fact (IsTunnellN n) := ⟨hn⟩
      obtain ⟨k,hk⟩ := gross_order_exists hn
      exact H n k hk ((grossZero_iff_counts hk).mpr hc)
    · exact centralZero_automatic hs hauto
  · intro H n hn k hk h
    exact H n hn.out.1 ((grossZero_iff_counts hk).mp h)

end Conjectures.MathEncyclopedia.TunnellConverseOdd
