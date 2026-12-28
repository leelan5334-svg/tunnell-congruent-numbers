import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossSplit
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open scoped nonZeroDivisors Matrix
open Module

/-!
# Gram-Determinant Squeeze and Basepoint Genus Character

Building on `GrossSplit`:
1. Constructs the integral ideal `jIdeal hm hα₀ hw₀ ≃ₗ[ℤ] J₀`.
2. Proves via `AddSubgroup.index_eq_natAbs_det` and the Gram-determinant squeeze that
   `[O₀ : K₀sub ⊔ J₀] = oddPart n`, `Ideal.absNorm (jIdeal) = kScale k * w₀.norm.natAbs`,
   and `splitPos : O₀ → ramOddIdeal / (oddPart n)` is surjective.
3. Evaluates `genusChar n e he (jClass hm hα₀) = grossSgn k e` via cyclic Lagrange identities.
-/

section GramDeterminantSqueeze

/-- The integral ideal `𝔗₀(w₀) = { x ∈ QuadRing n | ∃ w ∈ J₀, φα₀(x) = w * w₀.conj }`. -/
def jIdeal {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (_hw₀ : w₀ ∈ baseJSub k a₀ α₀) : Ideal (QuadRing n) :=
  { add_mem' := by
      rintro x y ⟨wx, hwx, hx⟩ ⟨wy, hwy, hy⟩
      exact ⟨wx + wy, (baseJSub k a₀ α₀).add_mem hwx hwy, by rw [map_add, hx, hy, add_mul]⟩
    carrier := { x : QuadRing n | ∃ w ∈ baseJSub k a₀ α₀,
      embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 x = w * w₀.conj }
    zero_mem' := ⟨0, (baseJSub k a₀ α₀).zero_mem, by simp⟩
    smul_mem' := by
      rintro r x ⟨w, hw, hx⟩
      refine ⟨embedQuad n α₀ _ _ r * w, baseJSub_left_mul_quad hm hα₀ r hw, ?_⟩
      change embedQuad n α₀ _ _ (r * x) = _
      rw [map_mul, hx, mul_assoc] }

lemma jIdeal_ne_bot {k : OrderKind} {n : ℕ} (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0) :
    jIdeal hm hα₀ hw₀ ≠ ⊥ := by
  intro hbot
  have hmem : (w₀.norm : QuadRing n) ∈ jIdeal hm hα₀ hw₀ :=
    ⟨w₀, hw₀, by rw [embedQuad_intCast, Hurwitz.mul_conj]⟩
  rw [hbot, Ideal.mem_bot] at hmem
  have h0 : w₀.norm = 0 := by
    have := congrArg QuadraticAlgebra.re hmem
    simpa using this
  exact hw₀_ne ((Hurwitz.norm_eq_zero_iff w₀).mp h0)

/-- The canonical `ℤ`-linear isomorphism `J₀ ≃ₗ[ℤ] jIdeal hm hα₀ hw₀`. -/
noncomputable def jIdealEquiv {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0) :
    (baseJSub k a₀ α₀) ≃ₗ[ℤ] (jIdeal hm hα₀ hw₀) := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  have hcomm_prod : ∀ w ∈ baseJSub k a₀ α₀, (w * w₀.conj) * α₀ = α₀ * (w * w₀.conj) := by
    intro w hw
    have hw₀c : w₀.conj * α₀ = α₀.conj * w₀.conj := by
      rw [baseJSub_conj hm hα₀ hw₀, neg_mul, mul_neg, hw₀.2]
    have hαc : w * α₀.conj = α₀ * w := by
      have htr := Hurwitz.add_conj α₀
      have htc := Hurwitz.intCast_mul_comm α₀.trace w
      calc w * α₀.conj = w * (α₀ + α₀.conj) - w * α₀ := by noncomm_ring
        _ = (α₀.trace : Hurwitz) * w - α₀.conj * w := by rw [htr, ← htc, hw.2]
        _ = (α₀ + α₀.conj) * w - α₀.conj * w := by rw [← htr]
        _ = α₀ * w := by noncomm_ring
    calc (w * w₀.conj) * α₀ = w * (w₀.conj * α₀) := mul_assoc _ _ _
      _ = w * (α₀.conj * w₀.conj) := by rw [hw₀c]
      _ = (w * α₀.conj) * w₀.conj := (mul_assoc _ _ _).symm
      _ = α₀ * (w * w₀.conj) := by rw [hαc, mul_assoc]
  let toFun : baseJSub k a₀ α₀ → jIdeal hm hα₀ hw₀ := fun w =>
    let hx := (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα₀ (w.1 * w₀.conj)).mp (hcomm_prod w.1 w.2)
    ⟨hx.choose, ⟨w.1, w.2, hx.choose_spec⟩⟩
  have hto_spec : ∀ w : baseJSub k a₀ α₀, φα (toFun w).1 = w.1 * w₀.conj := fun w =>
    (comm_iff_mem_range_embedQuad hnFact.out.1 hm hα₀ (w.1 * w₀.conj)).mp (hcomm_prod w.1 w.2)
      |>.choose_spec
  let invFun : jIdeal hm hα₀ hw₀ → baseJSub k a₀ α₀ := fun x =>
    ⟨x.2.choose, x.2.choose_spec.1⟩
  have hinv_spec : ∀ x : jIdeal hm hα₀ hw₀, φα x.1 = (invFun x).1 * w₀.conj := fun x =>
    x.2.choose_spec.2
  have hw₀c_ne : w₀.conj ≠ 0 := by
    intro h0; exact hw₀_ne (by rw [← Hurwitz.conj_conj w₀, h0, Hurwitz.conj_zero])
  refine LinearEquiv.ofBijective
    ({ toFun := toFun
       map_add' := fun w₁ w₂ => by
         apply Subtype.ext
         apply embedQuad_injective (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
         rw [Submodule.coe_add, map_add, hto_spec, hto_spec, hto_spec, AddSubgroup.coe_add, add_mul]
       map_smul' := fun c w => by
         apply Subtype.ext
         apply embedQuad_injective (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
         change φα (toFun (c • w)).1 = φα (c • (toFun w).1)
         rw [zsmul_eq_mul, map_mul, embedQuad_intCast, hto_spec, hto_spec]
         have hcz : ((c • w : baseJSub k a₀ α₀) : Hurwitz) = (c : Hurwitz) * w.1 := by
           change c • w.1 = (c : Hurwitz) * w.1
           rw [zsmul_eq_mul]
         rw [hcz, mul_assoc] } : baseJSub k a₀ α₀ →ₗ[ℤ] jIdeal hm hα₀ hw₀) ?_
  constructor
  · intro w₁ w₂ heq
    have heq' : toFun w₁ = toFun w₂ := heq
    apply Subtype.ext
    have h1 : w₁.1 * w₀.conj = w₂.1 * w₀.conj := by
      rw [← hto_spec w₁, ← hto_spec w₂, heq']
    have h2 : (w₁.1 - w₂.1) * w₀.conj = 0 := by rw [sub_mul, h1, sub_self]
    exact sub_eq_zero.mp ((Hurwitz.mul_eq_zero_iff _ _).mp h2 |>.resolve_right hw₀c_ne)
  · intro x
    refine ⟨invFun x, ?_⟩
    apply Subtype.ext
    apply embedQuad_injective (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
    change φα (toFun (invFun x)).1 = φα x.1
    rw [hto_spec, ← hinv_spec]

lemma jIdealEquiv_spec {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0)
    (w : baseJSub k a₀ α₀) :
    embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
      (jIdealEquiv hm hα₀ hw₀ hw₀_ne w).1 = w.1 * w₀.conj :=
  (comm_iff_mem_range_embedQuad (Fact.out : IsTunnellN n).1 hm hα₀ (w.1 * w₀.conj)).mp (by
    have hw₀c : w₀.conj * α₀ = α₀.conj * w₀.conj := by
      rw [baseJSub_conj hm hα₀ hw₀, neg_mul, mul_neg, hw₀.2]
    have hαc : w.1 * α₀.conj = α₀ * w.1 := by
      have htr := Hurwitz.add_conj α₀
      have htc := Hurwitz.intCast_mul_comm α₀.trace w.1
      calc w.1 * α₀.conj = w.1 * (α₀ + α₀.conj) - w.1 * α₀ := by noncomm_ring
        _ = (α₀.trace : Hurwitz) * w.1 - α₀.conj * w.1 := by rw [htr, ← htc, w.2.2]
        _ = (α₀ + α₀.conj) * w.1 - α₀.conj * w.1 := by rw [← htr]
        _ = α₀ * w.1 := by noncomm_ring
    calc (w.1 * w₀.conj) * α₀ = w.1 * (w₀.conj * α₀) := mul_assoc _ _ _
      _ = w.1 * (α₀.conj * w₀.conj) := by rw [hw₀c]
      _ = (w.1 * α₀.conj) * w₀.conj := (mul_assoc _ _ _).symm
      _ = α₀ * (w.1 * w₀.conj) := by rw [hαc, mul_assoc]) |>.choose_spec

lemma jIdealEquiv_norm {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0)
    (w : baseJSub k a₀ α₀) :
    (jIdealEquiv hm hα₀ hw₀ hw₀_ne w).1.norm = w.1.norm * w₀.norm := by
  rw [← embedQuad_norm (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2,
    jIdealEquiv_spec, Hurwitz.norm_mul, Hurwitz.norm_conj]

lemma jIdealEquiv_left_mul {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0)
    (r : QuadRing n) (w : baseJSub k a₀ α₀) :
    (jIdealEquiv hm hα₀ hw₀ hw₀_ne
      ⟨embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 r * w.1,
        baseJSub_left_mul_quad hm hα₀ r w.2⟩).1 =
      r * (jIdealEquiv hm hα₀ hw₀ hw₀_ne w).1 := by
  apply embedQuad_injective (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  rw [jIdealEquiv_spec, map_mul, jIdealEquiv_spec, mul_assoc]

/-- Standard `ℤ`-basis `(1, i, j, ω)` of `Hurwitz`. -/
noncomputable def hurwitzBasis : Basis (Fin 4) ℤ Hurwitz :=
  Basis.ofEquivFun
    { toFun := fun x i => match i with | ⟨0, _⟩ => x.c0 | ⟨1, _⟩ => x.c1 | ⟨2, _⟩ => x.c2 | ⟨3, _⟩ => x.c3
      invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by
        ext i; fin_cases i
        · change (c • x).c0 = c * x.c0; simp [zsmul_eq_mul, Hurwitz.intCast_eq]
        · change (c • x).c1 = c * x.c1; simp [zsmul_eq_mul, Hurwitz.intCast_eq]
        · change (c • x).c2 = c * x.c2; simp [zsmul_eq_mul, Hurwitz.intCast_eq]
        · change (c • x).c3 = c * x.c3; simp [zsmul_eq_mul, Hurwitz.intCast_eq] }

/-- Standard `ℤ`-basis `(1, ω)` of `QuadRing n`. -/
noncomputable def quadRingBasis (n : ℕ) : Basis (Fin 2) ℤ (QuadRing n) :=
  Basis.ofEquivFun
    { toFun := fun x i => match i with | ⟨0, _⟩ => x.re | ⟨1, _⟩ => x.im
      invFun := fun f => ⟨f 0, f 1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Symmetric bilinear trace form `B(x, y) = (x * y.conj).trace` on `Hurwitz`. -/
def hurwitzBilin (x y : Hurwitz) : ℤ := (x * y.conj).trace

private lemma hurwitz_trace_conj (x : Hurwitz) : x.conj.trace = x.trace := by
  simp only [Hurwitz.trace, Hurwitz.conj]; ring

lemma hurwitzBilin_symm (x y : Hurwitz) : hurwitzBilin x y = hurwitzBilin y x := by
  simp only [hurwitzBilin, Hurwitz.trace, Hurwitz.conj, Hurwitz.mul_c0, Hurwitz.mul_c3]; ring

lemma hurwitzBilin_self (x : Hurwitz) : hurwitzBilin x x = 2 * x.norm := by
  rw [hurwitzBilin, Hurwitz.mul_conj, Hurwitz.intCast_eq]; simp [Hurwitz.trace]

lemma hurwitzBilin_add_left (x y z : Hurwitz) :
    hurwitzBilin (x + y) z = hurwitzBilin x z + hurwitzBilin y z := by
  simp only [hurwitzBilin, add_mul, Hurwitz.trace, Hurwitz.add_c0, Hurwitz.add_c3]; ring

lemma hurwitzBilin_add_right (x y z : Hurwitz) :
    hurwitzBilin x (y + z) = hurwitzBilin x y + hurwitzBilin x z := by
  rw [hurwitzBilin_symm, hurwitzBilin_add_left, hurwitzBilin_symm y, hurwitzBilin_symm z]

lemma hurwitzBilin_zsmul_left (c : ℤ) (x y : Hurwitz) :
    hurwitzBilin (c • x) y = c * hurwitzBilin x y := by
  simp only [hurwitzBilin, zsmul_eq_mul, mul_assoc]
  rw [Hurwitz.intCast_eq]; simp only [Hurwitz.trace, Hurwitz.mul_c0, Hurwitz.mul_c3]; ring

lemma hurwitzBilin_zsmul_right (c : ℤ) (x y : Hurwitz) :
    hurwitzBilin x (c • y) = c * hurwitzBilin x y := by
  rw [hurwitzBilin_symm, hurwitzBilin_zsmul_left, hurwitzBilin_symm]

lemma hurwitzBilin_sum_left {ι : Type*} (s : Finset ι) (f : ι → Hurwitz) (y : Hurwitz) :
    hurwitzBilin (∑ i ∈ s, f i) y = ∑ i ∈ s, hurwitzBilin (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hurwitzBilin, Hurwitz.trace]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hurwitzBilin_add_left, ih, Finset.sum_insert ha]

lemma hurwitzBilin_sum_right {ι : Type*} (s : Finset ι) (x : Hurwitz) (f : ι → Hurwitz) :
    hurwitzBilin x (∑ i ∈ s, f i) = ∑ i ∈ s, hurwitzBilin x (f i) := by
  rw [hurwitzBilin_symm, hurwitzBilin_sum_left]
  exact Finset.sum_congr rfl fun i _ => hurwitzBilin_symm _ _

/-- Gram matrix of a `Fin m`-indexed tuple of Hurwitz quaternions under `hurwitzBilin`. -/
def gramMat {m : ℕ} (v : Fin m → Hurwitz) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => hurwitzBilin (v i) (v j)

lemma gramMat_hurwitzBasis_det : (gramMat (fun i => hurwitzBasis i)).det = 4 := by
  have hb0 : hurwitzBasis 0 = ⟨1, 0, 0, 0⟩ := by
    simp [hurwitzBasis, Basis.ofEquivFun]
  have hb1 : hurwitzBasis 1 = ⟨0, 1, 0, 0⟩ := by
    simp [hurwitzBasis, Basis.ofEquivFun]
  have hb2 : hurwitzBasis 2 = ⟨0, 0, 1, 0⟩ := by
    simp [hurwitzBasis, Basis.ofEquivFun]
  have hb3 : hurwitzBasis 3 = ⟨0, 0, 0, 1⟩ := by
    simp [hurwitzBasis, Basis.ofEquivFun]
  have hM : gramMat (fun i => hurwitzBasis i) =
      !![2, 0, 0, 1; 0, 2, 0, 1; 0, 0, 2, 1; 1, 1, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramMat, hurwitzBilin, hb0, hb1, hb2, hb3, Hurwitz.trace, Hurwitz.conj]
  rw [hM]; decide

lemma det_gramMat_of_basis {L : AddSubgroup Hurwitz} (bL : Basis (Fin 4) ℤ L) :
    (gramMat (fun i => (bL i : Hurwitz))).det = 4 * (L.index : ℤ) ^ 2 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := hurwitzBasis.toMatrix (fun i => (bL i : Hurwitz))
  have hgram : gramMat (fun i => (bL i : Hurwitz)) =
      Mᵀ * gramMat (fun i => hurwitzBasis i) * M := by
    ext r s
    have hr : (bL r : Hurwitz) = ∑ i : Fin 4, M i r • hurwitzBasis i := by
      have h := (hurwitzBasis.sum_repr (bL r : Hurwitz)).symm
      exact h
    have hs : (bL s : Hurwitz) = ∑ j : Fin 4, M j s • hurwitzBasis j := by
      have h := (hurwitzBasis.sum_repr (bL s : Hurwitz)).symm
      exact h
    change hurwitzBilin (bL r : Hurwitz) (bL s : Hurwitz) = _
    rw [hr, hs, hurwitzBilin_sum_left]
    simp_rw [hurwitzBilin_sum_right, hurwitzBilin_zsmul_left, hurwitzBilin_zsmul_right]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, gramMat, Matrix.of_apply]
    conv_rhs =>
      arg 2; ext j
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gramMat_hurwitzBasis_det]
  have hidx : L.index = M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det hurwitzBasis L bL, Basis.det_apply]
  rw [hidx, Int.natCast_natAbs, sq_abs]
  ring

/-- Every nonzero ideal `I` of `QuadRing n` admits a `ℤ`-basis of cardinality 2. -/
lemma exists_basis_ideal_quadRing {n : ℕ} [Fact (IsTunnellN n)] (I : Ideal (QuadRing n))
    (hI : I ≠ ⊥) :
    ∃ bI : Basis (Fin 2) ℤ I,
      ((quadRingBasis n).det (fun i => (bI i : QuadRing n))).natAbs = Ideal.absNorm I := by
  have : Module.Free ℤ (QuadRing n) := Module.Free.of_basis (quadRingBasis n)
  have : Module.Finite ℤ (QuadRing n) := Module.Finite.of_basis (quadRingBasis n)
  have : Module.Finite ℤ (I.restrictScalars ℤ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (I.restrictScalars ℤ))
  have : IsTorsionFree ℤ (I.restrictScalars ℤ) := inferInstance
  obtain ⟨r, br⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := I.restrictScalars ℤ)
  have hr_eq : r = 2 := by
    have hfin_Q : Module.finrank ℤ (QuadRing n) = 2 := by
      rw [Module.finrank_eq_card_basis (quadRingBasis n), Fintype.card_fin]
    have hfin_I : Module.finrank ℤ (I.restrictScalars ℤ) = r := by
      rw [Module.finrank_eq_card_basis br, Fintype.card_fin]
    have hle : r ≤ 2 := by
      rw [← hfin_I, ← hfin_Q]
      exact Submodule.finrank_le (I.restrictScalars ℤ)
    have hge : 2 ≤ r := by
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      let f : QuadRing n →ₗ[ℤ] I.restrictScalars ℤ :=
        { toFun := fun x => ⟨x * c, I.mul_mem_left x hc_mem⟩
          map_add' := fun x y => Subtype.ext (add_mul x y c)
          map_smul' := fun a x => Subtype.ext (by
            change (a • x) * c = a • (x * c)
            exact smul_mul_assoc a x c) }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have h1 : x * c = y * c := congrArg Subtype.val hxy
        exact mul_right_cancel₀ hc_ne h1
      rw [← hfin_I, ← hfin_Q]
      exact LinearMap.finrank_le_finrank_of_injective hf_inj
    omega
  subst hr_eq
  refine ⟨br, ?_⟩
  have h1 := Submodule.natAbs_det_basis_change (quadRingBasis n) (I.restrictScalars ℤ) br
  rw [Ideal.absNorm_apply]
  change ((quadRingBasis n).det (fun i => (br i : QuadRing n))).natAbs =
    Nat.card (QuadRing n ⧸ I.restrictScalars ℤ)
  exact h1

lemma det_gramMat_quadRing_ideal {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n) {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz}
    (hα₀ : α₀ ∈ embSet k n a₀) {I : Ideal (QuadRing n)} (bI : Basis (Fin 2) ℤ I)
    (hdet : ((quadRingBasis n).det (fun i => (bI i : QuadRing n))).natAbs = Ideal.absNorm I) :
    (gramMat (fun i => embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
      (bI i : QuadRing n))).det = (Ideal.absNorm I : ℤ) ^ 2 * (quadDisc n : ℤ) := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  let M : Matrix (Fin 2) (Fin 2) ℤ := (quadRingBasis n).toMatrix (fun i => (bI i : QuadRing n))
  have hgram_Q : (gramMat (fun i => φα (quadRingBasis n i))).det = (quadDisc n : ℤ) := by
    have h0 : quadRingBasis n 0 = 1 := by simp [quadRingBasis, Basis.ofEquivFun]
    have h1 : quadRingBasis n 1 = QuadraticAlgebra.omega := by
      simp [quadRingBasis, Basis.ofEquivFun]; ext <;> rfl
    have hω : φα QuadraticAlgebra.omega = α₀ := embedQuad_omega _ _
    have hM : gramMat (fun i => φα (quadRingBasis n i)) =
        !![2, α₀.trace; α₀.trace, 2 * α₀.norm] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [gramMat, h0, hurwitzBilin_self, Hurwitz.norm_one]
      · simp [gramMat, h0, h1, hω, hurwitzBilin, hurwitz_trace_conj]
      · simp [gramMat, h0, h1, hω, hurwitzBilin, Hurwitz.conj_one]
      · simp [gramMat, h1, hω, hurwitzBilin_self]
    rw [hM, Matrix.det_fin_two_of]
    cases k
    · have h3 : n % 8 = 3 := hm
      rw [hα₀.1]; simp only [quadDisc, h3, ↓reduceIte]; linarith [hα₀.2.1]
    · have h1' : n % 8 = 1 := hm
      rw [hα₀.1, hα₀.2.1]; simp only [quadDisc, show n % 8 ≠ 3 by omega, ↓reduceIte]; push_cast; ring
    · have h2' : n % 16 = 2 := hm
      rw [hα₀.1, hα₀.2.1]; simp only [quadDisc, show n % 8 ≠ 3 by omega, ↓reduceIte]; push_cast; ring
    · have h10' : n % 16 = 10 := hm
      rw [hα₀.1, hα₀.2.1]; simp only [quadDisc, show n % 8 ≠ 3 by omega, ↓reduceIte]; push_cast; ring
  have hgram : gramMat (fun i => φα (bI i : QuadRing n)) =
      Mᵀ * gramMat (fun i => φα (quadRingBasis n i)) * M := by
    ext r s
    have hr : φα (bI r : QuadRing n) = ∑ i : Fin 2, M i r • φα (quadRingBasis n i) := by
      have h := ((quadRingBasis n).sum_repr (bI r : QuadRing n)).symm
      conv_lhs => rw [h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]; rfl
    have hs : φα (bI s : QuadRing n) = ∑ j : Fin 2, M j s • φα (quadRingBasis n j) := by
      have h := ((quadRingBasis n).sum_repr (bI s : QuadRing n)).symm
      conv_lhs => rw [h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul]; rfl
    change hurwitzBilin (φα (bI r : QuadRing n)) (φα (bI s : QuadRing n)) = _
    rw [hr, hs, hurwitzBilin_sum_left]
    simp_rw [hurwitzBilin_sum_right, hurwitzBilin_zsmul_left, hurwitzBilin_zsmul_right]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, gramMat, Matrix.of_apply]
    conv_rhs =>
      arg 2; ext j
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hgram_Q]
  have hMdet : M.det.natAbs = Ideal.absNorm I := by rw [← Basis.det_apply]; exact hdet
  rw [← hMdet, Int.natCast_natAbs, sq_abs]
  ring

private lemma sq_factor_of_disc_eq {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    {u v t a b c : ℤ} (hu : 0 < u) (hv : 0 < v) (ht : t = 4 * a * c - b ^ 2)
    (heq : u ^ 2 * t = v ^ 2 * (quadDisc n : ℤ)) :
    (quadDisc n : ℤ) ≤ t := by
  have ht_pos : 0 < t := by
    have hD_pos : (0 : ℤ) < (quadDisc n : ℤ) := by
      have := quadDisc_ge_three hnFact.out; omega
    nlinarith
  -- Step 1: n ∣ t (by squarefreeness of n)
  have hn_dvd_t : (n : ℤ) ∣ t := by
    refine dvd_int_of_squarefree_forall_prime hnFact.out.1 fun p hp hpn => ?_
    have hp_val_D : Odd ((quadDisc n).factorization p) := by
      have hsf := hnFact.out.1
      have hn_ne : n ≠ 0 := hnFact.out.ne_zero
      have hvp_n : n.factorization p = 1 := by
        have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn_ne).mp hpn
        have h2 : ¬ p ^ 2 ∣ n := fun h => hp.not_isUnit (hsf p (by rwa [sq] at h))
        have h3 : n.factorization p < 2 := by
          by_contra hge
          exact h2 ((hp.pow_dvd_iff_le_factorization hn_ne).mpr (by omega))
        omega
      unfold quadDisc; split_ifs with h3
      · rw [hvp_n]; exact odd_one
      · rw [Nat.factorization_mul (by norm_num) hn_ne, Finsupp.add_apply, hvp_n]
        by_cases hp2 : p = 2
        · subst hp2
          have : (4 : ℕ).factorization 2 = 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
            simp
          rw [this]; exact ⟨1, by norm_num⟩
        · have : (4 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h =>
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))))
          rw [this, zero_add]; exact odd_one
    have hnat : u.natAbs ^ 2 * t.natAbs = v.natAbs ^ 2 * quadDisc n := by
      have h1 : ((u.natAbs ^ 2 * t.natAbs : ℕ) : ℤ) = ((v.natAbs ^ 2 * quadDisc n : ℕ) : ℤ) := by
        push_cast; rw [abs_of_nonneg (by omega : 0 ≤ t), sq_abs, sq_abs]; exact heq
      exact_mod_cast h1
    have hu_ne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have hv_ne : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have ht_ne : t.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have hD_ne : quadDisc n ≠ 0 := by have := quadDisc_ge_three hnFact.out; omega
    have hvp := congrArg (fun m => m.factorization p) hnat
    simp only [Nat.factorization_mul (pow_ne_zero 2 hu_ne) ht_ne,
      Nat.factorization_mul (pow_ne_zero 2 hv_ne) hD_ne,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hvp
    have hvp_t_pos : 1 ≤ t.natAbs.factorization p := by
      rcases hp_val_D with ⟨k, hk⟩; omega
    have hdvd_nat : p ∣ t.natAbs := (hp.dvd_iff_one_le_factorization ht_ne).mpr hvp_t_pos
    exact Int.natCast_dvd.mpr hdvd_nat
  obtain ⟨m_t, hm_t⟩ := hn_dvd_t
  have hn_pos : (0 : ℤ) < (n : ℤ) := by have := hnFact.out.pos; exact_mod_cast this
  have hmt_pos : 0 < m_t := by nlinarith
  -- Step 2: m_t is a square: u^2 * m_t = v^2 * d_fac where d_fac = 1 or 4
  let d_fac : ℕ := if n % 8 = 3 then 1 else 4
  have hD_eq : quadDisc n = d_fac * n := by
    unfold quadDisc; dsimp only [d_fac]; split_ifs <;> ring
  have hm_sq_eq : (u.natAbs : ℕ) ^ 2 * m_t.natAbs = (v.natAbs * (if n % 8 = 3 then 1 else 2)) ^ 2 := by
    have h1 : u ^ 2 * m_t = v ^ 2 * (d_fac : ℤ) := by
      have hD_Z : (quadDisc n : ℤ) = (d_fac : ℤ) * (n : ℤ) := by exact_mod_cast hD_eq
      rw [hm_t, hD_Z] at heq
      nlinarith
    have h2 : ((u.natAbs ^ 2 * m_t.natAbs : ℕ) : ℤ) =
        (((v.natAbs * (if n % 8 = 3 then 1 else 2)) ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [mul_pow, abs_of_nonneg (by omega : 0 ≤ m_t), sq_abs, sq_abs]
      dsimp only [d_fac] at h1; split_ifs at h1 ⊢ <;> norm_num at h1 ⊢ <;> linarith
    exact_mod_cast h2
  have hmt_sq : ∃ r : ℕ, m_t.natAbs = r ^ 2 := by
    have hu_pos : 0 < u.natAbs := Int.natAbs_pos.mpr (by omega)
    have hq : u.natAbs ∣ v.natAbs * (if n % 8 = 3 then 1 else 2) := by
      have hdvd : u.natAbs ^ 2 ∣ (v.natAbs * (if n % 8 = 3 then 1 else 2)) ^ 2 :=
        ⟨m_t.natAbs, hm_sq_eq.symm⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd
    obtain ⟨r, hr⟩ := hq
    refine ⟨r, ?_⟩
    rw [hr, mul_pow] at hm_sq_eq
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hu_pos 2) hm_sq_eq
  obtain ⟨r, hr⟩ := hmt_sq
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    rw [this] at hr; have : m_t.natAbs = 0 := hr; omega
  have ht_r : t = (r : ℤ) ^ 2 * (n : ℤ) := by
    rw [hm_t, ← Int.natAbs_of_nonneg (by omega : 0 ≤ m_t), hr]; push_cast; ring
  have ht_mod4 : t % 4 = 0 ∨ t % 4 = 3 := by
    have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    have hsq : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      rcases hb4 with h | h | h | h <;> rw [h] <;> decide
    have ht_eq : t = 4 * (a * c) - b ^ 2 := by linarith
    omega
  rcases hnFact.out.2 with h1 | h2 | h3
  · -- n % 8 = 1, quadDisc n = 4 * n
    have hr_even : 2 ∣ r := by
      by_contra hodd
      have hr2 : (r : ℤ) ^ 2 % 4 = 1 := by
        have hrm : (r : ℤ) % 4 = 1 ∨ (r : ℤ) % 4 = 3 := by omega
        rw [sq, Int.mul_emod]
        rcases hrm with h | h <;> rw [h] <;> decide
      have : t % 4 = 1 := by rw [ht_r, Int.mul_emod, hr2, show (n : ℤ) % 4 = 1 by omega]; norm_num
      omega
    obtain ⟨r', rfl⟩ := hr_even
    have hr'_Z : (1 : ℤ) ≤ (r' : ℤ) := by exact_mod_cast (by omega : 1 ≤ r')
    have hD4 : quadDisc n = 4 * n := by simp [quadDisc]; omega
    rw [hD4, ht_r]; push_cast
    have h4le : (4 : ℤ) ≤ (2 * (r' : ℤ)) ^ 2 := by nlinarith only [hr'_Z]
    nlinarith only [h4le, hn_pos]
  · -- n % 8 = 2, quadDisc n = 4 * n
    have hr_even : 2 ∣ r := by
      by_contra hodd
      have hr2 : (r : ℤ) ^ 2 % 4 = 1 := by
        have hrm : (r : ℤ) % 4 = 1 ∨ (r : ℤ) % 4 = 3 := by omega
        rw [sq, Int.mul_emod]
        rcases hrm with h | h <;> rw [h] <;> decide
      have : t % 4 = 2 := by rw [ht_r, Int.mul_emod, hr2, show (n : ℤ) % 4 = 2 by omega]; norm_num
      omega
    obtain ⟨r', rfl⟩ := hr_even
    have hr'_Z : (1 : ℤ) ≤ (r' : ℤ) := by exact_mod_cast (by omega : 1 ≤ r')
    have hD4 : quadDisc n = 4 * n := by simp [quadDisc]; omega
    rw [hD4, ht_r]; push_cast
    have h4le : (4 : ℤ) ≤ (2 * (r' : ℤ)) ^ 2 := by nlinarith only [hr'_Z]
    nlinarith only [h4le, hn_pos]
  · -- n % 8 = 3, quadDisc n = n
    have hDn : quadDisc n = n := by simp [quadDisc, h3]
    rw [hDn, ht_r]
    have : (1 : ℤ) ≤ (r : ℤ) ^ 2 := by
      have hrZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (by omega : 1 ≤ r)
      nlinarith only [hrZ]
    nlinarith only [this, hn_pos]

/-- Master Gram-determinant squeeze theorem:
1. `[O₀ : K₀sub ⊔ J₀] = oddPart n`,
2. `Ideal.absNorm (jIdeal hm hα₀ hw₀) = kScale k * w₀.norm.natAbs`,
3. `splitPos` induces an isomorphism `O₀ ⧸ (K₀sub ⊔ J₀) ≃+ ramOddIdeal ⧸ (oddPart n)`. -/
theorem gram_squeeze_master {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0) :
    (baseKSub hm hα₀ ⊔ baseJSub k a₀ α₀).relIndex (baseOrder k a₀) = oddPart n ∧
    Ideal.absNorm (jIdeal hm hα₀ hw₀) = kScale k * w₀.norm.natAbs := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  let L : AddSubgroup Hurwitz := baseKSub hm hα₀ ⊔ baseJSub k a₀ α₀
  have hL_le : L ≤ baseOrder k a₀ := sup_le (baseKSub_le_baseOrder hm hα₀) (baseJSub_le_baseOrder k a₀ α₀)
  -- Upper bound: L.relIndex (baseOrder k a₀) ≤ oddPart n
  have hs_le : L.relIndex (baseOrder k a₀) ≤ oddPart n := by
    let dI : Ideal (QuadRing n) := Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n))
    have hdI_le : dI ≤ ramOddIdeal (n := n) := by
      dsimp only [dI]; rw [← ramOddIdeal_sq, sq]; exact Ideal.mul_le_left
    let Q := (ramOddIdeal (n := n)).toAddSubgroup ⧸
      dI.toAddSubgroup.addSubgroupOf (ramOddIdeal (n := n)).toAddSubgroup
    let ψ : baseOrder k a₀ →+ Q :=
      { toFun := fun u => QuotientAddGroup.mk ⟨splitPos hm hα₀ u, splitPos_mem_ramOddIdeal hm hα₀ u⟩
        map_zero' := by
          have h0 : splitPos hm hα₀ 0 = 0 := by
            exact (split_unique hm hα₀ (baseJSub k a₀ α₀).zero_mem (by simp)).1.symm
          show (QuotientAddGroup.mk ⟨splitPos hm hα₀ 0, splitPos_mem_ramOddIdeal hm hα₀ 0⟩ : Q) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          change splitPos hm hα₀ 0 ∈ dI
          rw [h0]; exact dI.zero_mem
        map_add' := fun u v => by
          show (QuotientAddGroup.mk ⟨splitPos hm hα₀ (u + v), splitPos_mem_ramOddIdeal hm hα₀ (u + v)⟩ : Q) =
            (QuotientAddGroup.mk ⟨splitPos hm hα₀ u, splitPos_mem_ramOddIdeal hm hα₀ u⟩ : Q) +
            (QuotientAddGroup.mk ⟨splitPos hm hα₀ v, splitPos_mem_ramOddIdeal hm hα₀ v⟩ : Q)
          rw [← QuotientAddGroup.mk_add]
          congr 1; apply Subtype.ext; exact splitPos_add hm hα₀ u v }
    have hker : L.addSubgroupOf (baseOrder k a₀) = ψ.ker := by
      ext u
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      have hψ0 : ψ u = 0 ↔ splitPos hm hα₀ u ∈ dI := by
        change (QuotientAddGroup.mk ⟨splitPos hm hα₀ u, splitPos_mem_ramOddIdeal hm hα₀ u⟩ : Q) = 0 ↔ _
        rw [QuotientAddGroup.eq_zero_iff]; rfl
      rw [hψ0]
      constructor
      · intro huL
        rw [AddSubgroup.mem_sup] at huL
        rcases huL with ⟨zK, ⟨y, rfl⟩, zJ, hzJ, hsum⟩
        have hsp : (oddPart n : QuadRing n) * y = splitPos hm hα₀ u := by
          refine (split_unique hm hα₀ ((baseJSub k a₀ α₀).zsmul_mem hzJ (oddPart n : ℤ)) ?_).1
          rw [map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast, ← mul_add, hsum]
        rw [← hsp]
        exact Ideal.mem_span_singleton.mpr ⟨y, rfl⟩
      · intro hmem
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
        have hsplit := split_add_eq hm hα₀ u
        rw [hy, map_mul, map_natCast] at hsplit
        have hw_div : (oddPart n : Hurwitz) * (u.1 - φα y) = splitNeg hm hα₀ u := by
          calc (oddPart n : Hurwitz) * (u.1 - φα y)
              = (oddPart n : Hurwitz) * u.1 - (oddPart n : Hurwitz) * φα y := mul_sub _ _ _
            _ = splitNeg hm hα₀ u := by rw [← hsplit]; abel
        have hw_memJ : u.1 - φα y ∈ baseJSub k a₀ α₀ := by
          refine ⟨(baseOrder k a₀).sub_mem u.2 (embedQuad_inHom hm hα₀ y), ?_⟩
          apply Hurwitz.intCast_mul_cancel (c := (oddPart n : ℤ))
            (by have := oddPart_pos hnFact.out; omega)
          have h1 := Hurwitz.natCast_mul_comm (oddPart n) α₀.conj
          calc ((oddPart n : ℤ) : Hurwitz) * ((u.1 - φα y) * α₀)
              = ((oddPart n : Hurwitz) * (u.1 - φα y)) * α₀ := by rw [Int.cast_natCast, mul_assoc]
            _ = splitNeg hm hα₀ u * α₀ := by rw [hw_div]
            _ = α₀.conj * splitNeg hm hα₀ u := (splitNeg_mem_baseJSub hm hα₀ u).2
            _ = α₀.conj * ((oddPart n : Hurwitz) * (u.1 - φα y)) := by rw [hw_div]
            _ = ((oddPart n : ℤ) : Hurwitz) * (α₀.conj * (u.1 - φα y)) := by
                rw [Int.cast_natCast, ← mul_assoc, ← h1, mul_assoc]
        have hu_eq : u.1 = φα y + (u.1 - φα y) := by abel
        rw [hu_eq]
        exact AddSubgroup.add_mem_sup ⟨y, rfl⟩ hw_memJ
    have hcardQ : Nat.card Q = oddPart n := by
      -- Tower law on dI ≤ ramOddIdeal ≤ ⊤: [⊤ : dI] = [⊤ : ramOddIdeal] * [ramOddIdeal : dI]
      have h1 : dI.toAddSubgroup.index = (oddPart n) ^ 2 := by
        change Submodule.cardQuot dI = (oddPart n) ^ 2
        rw [← Ideal.absNorm_apply, absNorm_span_singleton_quadRing, QuadraticAlgebra.norm_natCast]
        rw [sq, Int.natAbs_mul, Int.natAbs_natCast]; ring
      have h2 : (ramOddIdeal (n := n)).toAddSubgroup.index = oddPart n := by
        change Submodule.cardQuot (ramOddIdeal (n := n)) = oddPart n
        rw [← Ideal.absNorm_apply, absNorm_ramOddIdeal]
      have h3 := AddSubgroup.relIndex_mul_index (H := dI.toAddSubgroup)
        (K := (ramOddIdeal (n := n)).toAddSubgroup) hdI_le
      rw [h1, h2] at h3
      have h4 : dI.toAddSubgroup.relIndex (ramOddIdeal (n := n)).toAddSubgroup = oddPart n := by
        have hpos := oddPart_pos hnFact.out
        nlinarith only [h3, hpos]
      exact h4
    have hfinQ : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact (oddPart_pos hnFact.out).ne')
    have hinj : Function.Injective (QuotientAddGroup.kerLift ψ) := QuotientAddGroup.kerLift_injective ψ
    have hle_card : Nat.card ((baseOrder k a₀) ⧸ ψ.ker) ≤ Nat.card Q :=
      Nat.card_le_card_of_injective _ hinj
    rw [AddSubgroup.relIndex, hker]
    exact hle_card.trans_eq hcardQ
  -- Build Z-basis of L = K₀sub ⊔ J₀ from basis of K₀sub and basis of J₀ ≃ jIdeal
  obtain ⟨bI, hbI_det⟩ := exists_basis_ideal_quadRing (jIdeal hm hα₀ hw₀) (jIdeal_ne_bot hm hα₀ hw₀ hw₀_ne)
  let eJ := jIdealEquiv hm hα₀ hw₀ hw₀_ne
  let wB : Fin 2 → baseJSub k a₀ α₀ := fun i => eJ.symm (bI i)
  let vL : Fin 4 → L := fun i => match i with
    | ⟨0, _⟩ => ⟨1, AddSubgroup.mem_sup_left ⟨1, map_one _⟩⟩
    | ⟨1, _⟩ => ⟨α₀, AddSubgroup.mem_sup_left ⟨QuadraticAlgebra.omega, embedQuad_omega _ _⟩⟩
    | ⟨2, _⟩ => ⟨(wB 0).1, AddSubgroup.mem_sup_right (wB 0).2⟩
    | ⟨3, _⟩ => ⟨(wB 1).1, AddSubgroup.mem_sup_right (wB 1).2⟩
  have hspan : Submodule.span ℤ (Set.range vL) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hzL⟩ _
    rw [AddSubgroup.mem_sup] at hzL
    rcases hzL with ⟨zK, ⟨x, rfl⟩, zJ, hzJ, rfl⟩
    have hx_mem : (⟨φα x, AddSubgroup.mem_sup_left ⟨x, rfl⟩⟩ : L) ∈ Submodule.span ℤ (Set.range vL) := by
      have h1 : (⟨φα x, AddSubgroup.mem_sup_left ⟨x, rfl⟩⟩ : L) = x.re • vL 0 + x.im • vL 1 := by
        apply Subtype.ext
        change (x.re : Hurwitz) + (x.im : Hurwitz) * α₀ = x.re • (1 : Hurwitz) + x.im • α₀
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hJ_mem : (⟨zJ, AddSubgroup.mem_sup_right hzJ⟩ : L) ∈ Submodule.span ℤ (Set.range vL) := by
      let c := bI.repr (eJ ⟨zJ, hzJ⟩)
      have hc : (⟨zJ, hzJ⟩ : baseJSub k a₀ α₀) = c 0 • wB 0 + c 1 • wB 1 := by
        have h1 : eJ ⟨zJ, hzJ⟩ = c 0 • bI 0 + c 1 • bI 1 := by
          have := (bI.sum_repr (eJ ⟨zJ, hzJ⟩)).symm
          rwa [Fin.sum_univ_two] at this
        apply eJ.injective
        rw [map_add, map_smul, map_smul]
        dsimp only [wB]; simp only [LinearEquiv.apply_symm_apply]
        exact h1
      have h2 : (⟨zJ, AddSubgroup.mem_sup_right hzJ⟩ : L) = c 0 • vL 2 + c 1 • vL 3 := by
        apply Subtype.ext
        have hval : zJ = c 0 • (wB 0).1 + c 1 • (wB 1).1 := congrArg Subtype.val hc
        exact hval
      rw [h2]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
    exact Submodule.add_mem _ hx_mem hJ_mem
  have hli : LinearIndependent ℤ vL := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (φα ⟨c 0, c 1⟩) + (c 2 • (wB 0).1 + c 3 • (wB 1).1) = 0 := by
      have hval := congrArg Subtype.val hc
      rw [Fin.sum_univ_four] at hval
      change c 0 • (1 : Hurwitz) + c 1 • α₀ + c 2 • (wB 0).1 + c 3 • (wB 1).1 = 0 at hval
      have hK : φα ⟨c 0, c 1⟩ = c 0 • (1 : Hurwitz) + c 1 • α₀ := by
        change (c 0 : Hurwitz) + (c 1 : Hurwitz) * α₀ = _
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
      rw [hK]; rw [← add_assoc]; exact hval
    have hK_eq : φα ⟨c 0, c 1⟩ = -(c 2 • (wB 0).1 + c 3 • (wB 1).1) := eq_neg_of_add_eq_zero_left hsum
    have hK0 : φα ⟨c 0, c 1⟩ = 0 := by
      refine AddSubgroup.disjoint_def.mp (baseKSub_disjoint_baseJSub hm hα₀) ⟨⟨c 0, c 1⟩, rfl⟩ ?_
      rw [hK_eq]
      exact (baseJSub k a₀ α₀).neg_mem ((baseJSub k a₀ α₀).add_mem
        ((baseJSub k a₀ α₀).zsmul_mem (wB 0).2 _) ((baseJSub k a₀ α₀).zsmul_mem (wB 1).2 _))
    have hc01 : (⟨c 0, c 1⟩ : QuadRing n) = 0 :=
      embedQuad_injective _ _ (hK0.trans (map_zero _).symm)
    have hJ0 : c 2 • wB 0 + c 3 • wB 1 = 0 := by
      apply Subtype.ext
      rw [hK0] at hsum; simpa using hsum
    have hI0 : c 2 • bI 0 + c 3 • bI 1 = 0 := by
      have := congrArg eJ hJ0
      rw [map_add, map_smul, map_smul, map_zero] at this
      dsimp only [wB] at this; simp only [LinearEquiv.apply_symm_apply] at this
      exact this
    have hc23 := Fintype.linearIndependent_iff.mp bI.linearIndependent
      (fun j : Fin 2 => if j = 0 then c 2 else c 3) (by rw [Fin.sum_univ_two]; simpa using hI0)
    intro i; fin_cases i
    · exact congrArg QuadraticAlgebra.re hc01
    · exact congrArg QuadraticAlgebra.im hc01
    · simpa using hc23 0
    · simpa using hc23 1
  let bL : Basis (Fin 4) ℤ L := Basis.mk hli (le_of_eq hspan.symm)
  -- Block-diagonal Gram determinant of bL
  have hdet_L : (gramMat (fun i => (bL i : Hurwitz))).det =
      (quadDisc n : ℤ) * (gramMat (fun i => (wB i).1)).det := by
    have hbL_eq : ∀ i, (bL i : Hurwitz) = (vL i).1 := fun i => by simp [bL]
    have h02 : hurwitzBilin (vL 0).1 (vL 2).1 = 0 := by
      simpa [vL, hurwitzBilin] using baseKSub_orth_baseJSub hm hα₀ 1 (wB 0).2
    have h03 : hurwitzBilin (vL 0).1 (vL 3).1 = 0 := by
      simpa [vL, hurwitzBilin] using baseKSub_orth_baseJSub hm hα₀ 1 (wB 1).2
    have h12 : hurwitzBilin (vL 1).1 (vL 2).1 = 0 := by
      have := baseKSub_orth_baseJSub hm hα₀ QuadraticAlgebra.omega (wB 0).2
      rw [embedQuad_omega] at this; exact this
    have h13 : hurwitzBilin (vL 1).1 (vL 3).1 = 0 := by
      have := baseKSub_orth_baseJSub hm hα₀ QuadraticAlgebra.omega (wB 1).2
      rw [embedQuad_omega] at this; exact this
    have hK_det : hurwitzBilin 1 1 * hurwitzBilin α₀ α₀ - hurwitzBilin 1 α₀ * hurwitzBilin α₀ 1 =
        (quadDisc n : ℤ) := by
      have h11 : hurwitzBilin 1 1 = 2 := by rw [hurwitzBilin_self, Hurwitz.norm_one]; norm_num
      have hαα : hurwitzBilin α₀ α₀ = 2 * α₀.norm := hurwitzBilin_self α₀
      have h1α : hurwitzBilin 1 α₀ = α₀.trace := by simp [hurwitzBilin, hurwitz_trace_conj]
      have hα1 : hurwitzBilin α₀ 1 = α₀.trace := by rw [hurwitzBilin_symm, h1α]
      rw [h11, hαα, h1α, hα1]
      cases k
      · have h3 : n % 8 = 3 := hm
        rw [hα₀.1]; simp only [quadDisc, h3, ↓reduceIte]; linarith [hα₀.2.1]
      · have h1' : n % 8 = 1 := hm
        rw [hα₀.1, hα₀.2.1]; simp only [quadDisc, show n % 8 ≠ 3 by omega, ↓reduceIte]; push_cast; ring
      · have h2' : n % 16 = 2 := hm
        rw [hα₀.1, hα₀.2.1]; simp only [quadDisc, show n % 8 ≠ 3 by omega, ↓reduceIte]; push_cast; ring
      · have h10' : n % 16 = 10 := hm
        rw [hα₀.1, hα₀.2.1]; simp only [quadDisc, show n % 8 ≠ 3 by omega, ↓reduceIte]; push_cast; ring
    have hM_eq : gramMat (fun i => (bL i : Hurwitz)) =
        !![hurwitzBilin 1 1, hurwitzBilin 1 α₀, 0, 0;
           hurwitzBilin α₀ 1, hurwitzBilin α₀ α₀, 0, 0;
           0, 0, hurwitzBilin (wB 0).1 (wB 0).1, hurwitzBilin (wB 0).1 (wB 1).1;
           0, 0, hurwitzBilin (wB 1).1 (wB 0).1, hurwitzBilin (wB 1).1 (wB 1).1] := by
      ext i j; simp only [gramMat, Matrix.of_apply, hbL_eq]
      fin_cases i <;> fin_cases j <;>
        simp [vL, h02, h03, h12, h13, hurwitzBilin_symm]
    rw [hM_eq]
    have hdet4 : (!![hurwitzBilin 1 1, hurwitzBilin 1 α₀, 0, 0;
        hurwitzBilin α₀ 1, hurwitzBilin α₀ α₀, 0, 0;
        0, 0, hurwitzBilin (wB 0).1 (wB 0).1, hurwitzBilin (wB 0).1 (wB 1).1;
        0, 0, hurwitzBilin (wB 1).1 (wB 0).1, hurwitzBilin (wB 1).1 (wB 1).1] :
        Matrix (Fin 4) (Fin 4) ℤ).det =
        (hurwitzBilin 1 1 * hurwitzBilin α₀ α₀ - hurwitzBilin 1 α₀ * hurwitzBilin α₀ 1) *
        (hurwitzBilin (wB 0).1 (wB 0).1 * hurwitzBilin (wB 1).1 (wB 1).1 -
          hurwitzBilin (wB 0).1 (wB 1).1 * hurwitzBilin (wB 1).1 (wB 0).1) := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.succAbove]; ring
    rw [hdet4, hK_det, Matrix.det_fin_two]
    rfl
  -- Relation between det(gramMat wB) and Ideal.absNorm (jIdeal)
  have hdet_wB_ideal : w₀.norm ^ 2 * (gramMat (fun i => (wB i).1)).det =
      (Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℤ) ^ 2 * (quadDisc n : ℤ) := by
    have h1 := det_gramMat_quadRing_ideal hm hα₀ bI hbI_det
    have hbilin : ∀ i j : Fin 2, hurwitzBilin (φα (bI i : QuadRing n)) (φα (bI j : QuadRing n)) =
        w₀.norm * hurwitzBilin (wB i).1 (wB j).1 := by
      intro i j
      have hbi : φα (bI i : QuadRing n) = (wB i).1 * w₀.conj := by
        have := jIdealEquiv_spec hm hα₀ hw₀ hw₀_ne (wB i)
        dsimp only [wB, eJ] at this ⊢; simpa using this
      have hbj : φα (bI j : QuadRing n) = (wB j).1 * w₀.conj := by
        have := jIdealEquiv_spec hm hα₀ hw₀ hw₀_ne (wB j)
        dsimp only [wB, eJ] at this ⊢; simpa using this
      rw [hurwitzBilin, hurwitzBilin, hbi, hbj, Hurwitz.conj_mul, Hurwitz.conj_conj]
      have hmul : (wB i).1 * w₀.conj * (w₀ * (wB j).1.conj) =
          (w₀.norm : Hurwitz) * ((wB i).1 * (wB j).1.conj) := by
        calc (wB i).1 * w₀.conj * (w₀ * (wB j).1.conj)
            = (wB i).1 * (w₀.conj * w₀) * (wB j).1.conj := by simp only [mul_assoc]
          _ = (wB i).1 * (w₀.norm : Hurwitz) * (wB j).1.conj := by rw [Hurwitz.conj_mul_self]
          _ = (w₀.norm : Hurwitz) * ((wB i).1 * (wB j).1.conj) := by
              rw [← Hurwitz.intCast_mul_comm w₀.norm (wB i).1, mul_assoc]
      rw [hmul, Hurwitz.intCast_eq]; simp only [Hurwitz.trace, Hurwitz.mul_c0, Hurwitz.mul_c3]; ring
    have hM : gramMat (fun i => φα (bI i : QuadRing n)) =
        w₀.norm • gramMat (fun i => (wB i).1) := by
      ext i j; simp [gramMat, hbilin]
    rw [hM, Matrix.det_smul, Fintype.card_fin] at h1
    exact h1
  -- Factor out (kScale k)^2 from det(gramMat wB)
  obtain ⟨qa, hqa⟩ := baseJSub_norm_dvd hm hα₀ (wB 0).2
  obtain ⟨qc, hqc⟩ := baseJSub_norm_dvd hm hα₀ (wB 1).2
  obtain ⟨qac, hqac⟩ := baseJSub_norm_dvd hm hα₀ ((baseJSub k a₀ α₀).add_mem (wB 0).2 (wB 1).2)
  set qb : ℤ := qac - qa - qc
  have hbilin01 : hurwitzBilin (wB 0).1 (wB 1).1 = (kScale k : ℤ) * qb := by
    have hnorm_sum : ((wB 0).1 + (wB 1).1).norm =
        (wB 0).1.norm + (wB 1).1.norm + hurwitzBilin (wB 0).1 (wB 1).1 := by
      have h1 : ((wB 0).1 + (wB 1).1) * ((wB 0).1 + (wB 1).1).conj =
          (wB 0).1 * (wB 0).1.conj + (wB 1).1 * (wB 1).1.conj +
          ((wB 0).1 * (wB 1).1.conj + ((wB 0).1 * (wB 1).1.conj).conj) := by
        rw [Hurwitz.conj_add, Hurwitz.conj_mul, Hurwitz.conj_conj]; noncomm_ring
      rw [Hurwitz.mul_conj, Hurwitz.mul_conj, Hurwitz.mul_conj, Hurwitz.add_conj] at h1
      have h2 := congrArg Hurwitz.c0 h1
      simp only [Hurwitz.intCast_eq, Hurwitz.add_c0] at h2
      exact h2
    dsimp only [qb]; linarith only [hnorm_sum, hqa, hqc, hqac]
  set t : ℤ := 4 * qa * qc - qb ^ 2
  have hdet_wB_t : (gramMat (fun i => (wB i).1)).det = (kScale k : ℤ) ^ 2 * t := by
    rw [Matrix.det_fin_two]
    simp only [gramMat, Matrix.of_apply, hurwitzBilin_self, hurwitzBilin_symm (wB 1).1, hqa, hqc, hbilin01]
    dsimp only [t]; ring
  -- Lower bound: quadDisc n ≤ t
  have hw₀_pos : 0 < w₀.norm := by
    have hnn := Hurwitz.norm_nonneg w₀
    have hne := mt (Hurwitz.norm_eq_zero_iff w₀).mp hw₀_ne
    omega
  have hI_pos : (0 : ℤ) < (Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℤ) := by
    have hne := Ideal.absNorm_eq_zero_iff.not.mpr (jIdeal_ne_bot hm hα₀ hw₀ hw₀_ne)
    omega
  have ht_ge : (quadDisc n : ℤ) ≤ t := by
    refine sq_factor_of_disc_eq (u := w₀.norm * (kScale k : ℤ))
      (v := (Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℤ))
      (mul_pos hw₀_pos (by exact_mod_cast kScale_pos k)) hI_pos rfl ?_
    rw [mul_pow, mul_assoc, ← hdet_wB_t, hdet_wB_ideal]
  -- Index equation: D * s^2 = d_odd^2 * t
  set s : ℕ := L.relIndex (baseOrder k a₀)
  have hL_idx : L.index = 16 * s := by
    have h1 := AddSubgroup.relIndex_mul_index hL_le
    rw [baseOrder_index] at h1
    dsimp only [s]; linarith only [h1]
  have hgram_eq : 1024 * (s : ℤ) ^ 2 = (quadDisc n : ℤ) * (kScale k : ℤ) ^ 2 * t := by
    have h1 := det_gramMat_of_basis bL
    rw [hdet_L, hdet_wB_t, hL_idx] at h1
    push_cast at h1; linarith only [h1]
  have hkD : (kScale k : ℤ) * (quadDisc n : ℤ) = 32 * (oddPart n : ℤ) := by
    exact_mod_cast kScale_mul_quadDisc hm
  have hDs2 : (quadDisc n : ℤ) * (s : ℤ) ^ 2 = (oddPart n : ℤ) ^ 2 * t := by
    have hD_pos : (0 : ℤ) < (quadDisc n : ℤ) := by
      have := quadDisc_ge_three hnFact.out; omega
    have hk_pos : (0 : ℤ) < (kScale k : ℤ) := by exact_mod_cast kScale_pos k
    have hmul : (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) * ((quadDisc n : ℤ) * (s : ℤ) ^ 2) =
        (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) * ((oddPart n : ℤ) ^ 2 * t) := by
      have hsq : (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) ^ 2 = 1024 * (oddPart n : ℤ) ^ 2 := by
        calc (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) ^ 2
            = ((kScale k : ℤ) * (quadDisc n : ℤ)) ^ 2 := by ring
          _ = (32 * (oddPart n : ℤ)) ^ 2 := by rw [hkD]
          _ = 1024 * (oddPart n : ℤ) ^ 2 := by ring
      calc (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) * ((quadDisc n : ℤ) * (s : ℤ) ^ 2)
          = (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) ^ 2 * (s : ℤ) ^ 2 := by ring
        _ = (oddPart n : ℤ) ^ 2 * (1024 * (s : ℤ) ^ 2) := by rw [hsq]; ring
        _ = (oddPart n : ℤ) ^ 2 * ((quadDisc n : ℤ) * (kScale k : ℤ) ^ 2 * t) := by rw [hgram_eq]
        _ = (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) * ((oddPart n : ℤ) ^ 2 * t) := by ring
    exact mul_left_cancel₀ (by positivity : (kScale k : ℤ) ^ 2 * (quadDisc n : ℤ) ≠ 0) hmul
  -- Squeeze s = oddPart n and t = quadDisc n!
  have hs_eq : s = oddPart n := by
    have hD_pos : (0 : ℤ) < (quadDisc n : ℤ) := by
      have := quadDisc_ge_three hnFact.out; omega
    have hge_sq : (oddPart n : ℤ) ^ 2 ≤ (s : ℤ) ^ 2 := by
      have hmul : (quadDisc n : ℤ) * (oddPart n : ℤ) ^ 2 ≤ (quadDisc n : ℤ) * (s : ℤ) ^ 2 := by
        rw [hDs2]
        have h1 : (oddPart n : ℤ) ^ 2 * (quadDisc n : ℤ) ≤ (oddPart n : ℤ) ^ 2 * t :=
          mul_le_mul_of_nonneg_left ht_ge (sq_nonneg _)
        linarith only [h1]
      exact le_of_mul_le_mul_left hmul hD_pos
    have hs_ge : oddPart n ≤ s := by
      have h1 : (oddPart n : ℤ) ≤ (s : ℤ) := by
        nlinarith only [hge_sq, Int.natCast_nonneg s, Int.natCast_nonneg (oddPart n)]
      exact_mod_cast h1
    omega
  have ht_eq : t = (quadDisc n : ℤ) := by
    have hd_ne : (oddPart n : ℤ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast (oddPart_pos hnFact.out).ne')
    rw [hs_eq] at hDs2
    exact mul_left_cancel₀ hd_ne (hDs2.symm.trans (mul_comm _ _))
  refine ⟨hs_eq, ?_⟩
  rw [hdet_wB_t, ht_eq] at hdet_wB_ideal
  have hD_ne : (quadDisc n : ℤ) ≠ 0 := by have := quadDisc_ge_three hnFact.out; omega
  have hsq_eq : (Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℤ) ^ 2 = (w₀.norm * (kScale k : ℤ)) ^ 2 := by
    have h1 : (Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℤ) ^ 2 * (quadDisc n : ℤ) =
        (w₀.norm * (kScale k : ℤ)) ^ 2 * (quadDisc n : ℤ) := by
      rw [← hdet_wB_ideal]; ring
    exact mul_right_cancel₀ hD_ne h1
  have hpos_r : 0 ≤ w₀.norm * (kScale k : ℤ) := by positivity
  have heq_Z : (Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℤ) = (kScale k : ℤ) * w₀.norm := by
    have h1 : (Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℤ) = w₀.norm * (kScale k : ℤ) := by
      nlinarith only [hsq_eq, hI_pos, hpos_r]
    linarith only [h1]
  have heq_nat : Ideal.absNorm (jIdeal hm hα₀ hw₀) = kScale k * w₀.norm.natAbs := by
    have : ((Ideal.absNorm (jIdeal hm hα₀ hw₀) : ℕ) : ℤ) = ((kScale k * w₀.norm.natAbs : ℕ) : ℤ) := by
      push_cast; rw [abs_of_nonneg (by omega : 0 ≤ w₀.norm)]; exact heq_Z
    exact_mod_cast this
  exact heq_nat

/-- Surjectivity of `splitPos : O₀ → ramOddIdeal / (oddPart n)`: every `x ∈ ramOddIdeal`
lifts to some `u ∈ O₀` with `splitPos u ≡ x (mod oddPart n)`. -/
theorem splitPos_surjective_mod_oddPart {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {x : QuadRing n} (hx : x ∈ ramOddIdeal (n := n)) :
    ∃ u : baseOrder k a₀,
      splitPos hm hα₀ u - x ∈ Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n)) := by
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := baseJSub_exists_nonzero hm hα₀
  have hrel := (gram_squeeze_master hm hα₀ hw₀ hw₀_ne).1
  let dI : Ideal (QuadRing n) := Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n))
  let L : AddSubgroup Hurwitz := baseKSub hm hα₀ ⊔ baseJSub k a₀ α₀
  let Q := (ramOddIdeal (n := n)).toAddSubgroup ⧸
    dI.toAddSubgroup.addSubgroupOf (ramOddIdeal (n := n)).toAddSubgroup
  let ψ : baseOrder k a₀ →+ Q :=
    { toFun := fun u => QuotientAddGroup.mk ⟨splitPos hm hα₀ u, splitPos_mem_ramOddIdeal hm hα₀ u⟩
      map_zero' := by
        have h0 : splitPos hm hα₀ 0 = 0 :=
          (split_unique hm hα₀ (baseJSub k a₀ α₀).zero_mem (by simp)).1.symm
        show (QuotientAddGroup.mk ⟨splitPos hm hα₀ 0, splitPos_mem_ramOddIdeal hm hα₀ 0⟩ : Q) = 0
        rw [QuotientAddGroup.eq_zero_iff]; change splitPos hm hα₀ 0 ∈ dI
        rw [h0]; exact dI.zero_mem
      map_add' := fun u v => by
        show (QuotientAddGroup.mk ⟨splitPos hm hα₀ (u + v), splitPos_mem_ramOddIdeal hm hα₀ (u + v)⟩ : Q) =
          (QuotientAddGroup.mk ⟨splitPos hm hα₀ u, splitPos_mem_ramOddIdeal hm hα₀ u⟩ : Q) +
          (QuotientAddGroup.mk ⟨splitPos hm hα₀ v, splitPos_mem_ramOddIdeal hm hα₀ v⟩ : Q)
        rw [← QuotientAddGroup.mk_add]; congr 1; apply Subtype.ext; exact splitPos_add hm hα₀ u v }
  have hker : L.addSubgroupOf (baseOrder k a₀) = ψ.ker := by
    ext u
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    have hψ0 : ψ u = 0 ↔ splitPos hm hα₀ u ∈ dI := by
      change (QuotientAddGroup.mk ⟨splitPos hm hα₀ u, splitPos_mem_ramOddIdeal hm hα₀ u⟩ : Q) = 0 ↔ _
      rw [QuotientAddGroup.eq_zero_iff]; rfl
    rw [hψ0]
    constructor
    · intro huL
      rw [AddSubgroup.mem_sup] at huL
      rcases huL with ⟨zK, ⟨y, rfl⟩, zJ, hzJ, hsum⟩
      have hsp : (oddPart n : QuadRing n) * y = splitPos hm hα₀ u := by
        refine (split_unique hm hα₀ ((baseJSub k a₀ α₀).zsmul_mem hzJ (oddPart n : ℤ)) ?_).1
        rw [map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast, ← mul_add, hsum]
      rw [← hsp]; exact Ideal.mem_span_singleton.mpr ⟨y, rfl⟩
    · intro hmem
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
      have hsplit := split_add_eq hm hα₀ u
      rw [hy, map_mul, map_natCast] at hsplit
      have hw_div : (oddPart n : Hurwitz) *
          (u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y) =
          splitNeg hm hα₀ u := by
        calc (oddPart n : Hurwitz) *
              (u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y)
            = (oddPart n : Hurwitz) * u.1 -
              (oddPart n : Hurwitz) *
                embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y :=
              mul_sub _ _ _
          _ = splitNeg hm hα₀ u := by rw [← hsplit]; abel
      have hw_memJ : u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y ∈
          baseJSub k a₀ α₀ := by
        refine ⟨(baseOrder k a₀).sub_mem u.2 (embedQuad_inHom hm hα₀ y), ?_⟩
        apply Hurwitz.intCast_mul_cancel (c := (oddPart n : ℤ))
          (by have := oddPart_pos hnFact.out; omega)
        have h1 := Hurwitz.natCast_mul_comm (oddPart n) α₀.conj
        calc ((oddPart n : ℤ) : Hurwitz) *
              ((u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y) * α₀)
            = ((oddPart n : Hurwitz) *
                (u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y)) * α₀ := by
              rw [Int.cast_natCast, mul_assoc]
          _ = splitNeg hm hα₀ u * α₀ := by rw [hw_div]
          _ = α₀.conj * splitNeg hm hα₀ u := (splitNeg_mem_baseJSub hm hα₀ u).2
          _ = α₀.conj * ((oddPart n : Hurwitz) *
                (u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y)) := by
              rw [hw_div]
          _ = ((oddPart n : ℤ) : Hurwitz) *
              (α₀.conj *
                (u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y)) := by
              rw [Int.cast_natCast, ← mul_assoc, ← h1, mul_assoc]
      have hu_eq : u.1 = embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y +
          (u.1 - embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2 y) := by abel
      rw [hu_eq]; exact AddSubgroup.add_mem_sup ⟨y, rfl⟩ hw_memJ
  have hcardQ : Nat.card Q = oddPart n := by
    have hdI_le : dI ≤ ramOddIdeal (n := n) := by
      dsimp only [dI]; rw [← ramOddIdeal_sq, sq]; exact Ideal.mul_le_left
    have h1 : dI.toAddSubgroup.index = (oddPart n) ^ 2 := by
      change Submodule.cardQuot dI = (oddPart n) ^ 2
      rw [← Ideal.absNorm_apply, absNorm_span_singleton_quadRing, QuadraticAlgebra.norm_natCast,
        sq, Int.natAbs_mul, Int.natAbs_natCast]; ring
    have h2 : (ramOddIdeal (n := n)).toAddSubgroup.index = oddPart n := by
      change Submodule.cardQuot (ramOddIdeal (n := n)) = oddPart n
      rw [← Ideal.absNorm_apply, absNorm_ramOddIdeal]
    have h3 := AddSubgroup.relIndex_mul_index (H := dI.toAddSubgroup)
      (K := (ramOddIdeal (n := n)).toAddSubgroup) hdI_le
    rw [h1, h2] at h3
    have hpos := oddPart_pos hnFact.out
    change dI.toAddSubgroup.relIndex (ramOddIdeal (n := n)).toAddSubgroup = oddPart n
    nlinarith only [h3, hpos]
  have hcard_dom : Nat.card ((baseOrder k a₀) ⧸ ψ.ker) = oddPart n := by
    rw [← hker]; exact hrel
  have hfinQ : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact (oddPart_pos hnFact.out).ne')
  have hfinD : Finite ((baseOrder k a₀) ⧸ ψ.ker) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dom]; exact (oddPart_pos hnFact.out).ne')
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype ((baseOrder k a₀) ⧸ ψ.ker) := Fintype.ofFinite _
  have hbij : Function.Bijective (QuotientAddGroup.kerLift ψ) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨QuotientAddGroup.kerLift_injective ψ, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcardQ]⟩
  obtain ⟨qu, hqu⟩ := hbij.2 (QuotientAddGroup.mk (⟨x, hx⟩ : (ramOddIdeal (n := n)).toAddSubgroup))
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective qu
  refine ⟨u, ?_⟩
  change (QuotientAddGroup.mk ⟨splitPos hm hα₀ u, splitPos_mem_ramOddIdeal hm hα₀ u⟩ : Q) =
    (QuotientAddGroup.mk ⟨x, hx⟩ : Q) at hqu
  rw [QuotientAddGroup.eq] at hqu
  change -(splitPos hm hα₀ u) + x ∈ dI at hqu
  have : splitPos hm hα₀ u - x = -(-(splitPos hm hα₀ u) + x) := by abel
  rw [this]; exact dI.neg_mem hqu

/-- Every `splitNeg u` maps into `ramOddIdeal * jIdeal` under `jIdealEquiv`. -/
lemma splitNeg_mem_ramOdd_jIdeal {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0)
    (u : baseOrder k a₀) :
    (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨splitNeg hm hα₀ u, splitNeg_mem_baseJSub hm hα₀ u⟩).1 ∈
      ramOddIdeal (n := n) * jIdeal hm hα₀ hw₀ := by
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  set yw : QuadRing n :=
    (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨splitNeg hm hα₀ u, splitNeg_mem_baseJSub hm hα₀ u⟩).1
  have hle : ramOddIdeal (n := n) * Ideal.span ({yw} : Set (QuadRing n)) ≤
      ramOddIdeal (n := n) ^ 2 * jIdeal hm hα₀ hw₀ := by
    rw [ramOddIdeal_sq, Ideal.mul_le]
    intro r hr z hz
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hrx : r * splitPos hm hα₀ u ∈ Ideal.span ({(oddPart n : QuadRing n)} : Set (QuadRing n)) := by
      rw [← ramOddIdeal_sq, sq]
      exact Ideal.mul_mem_mul hr (splitPos_mem_ramOddIdeal hm hα₀ u)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hrx
    have hsplit := split_add_eq hm hα₀ u
    have hmul : (oddPart n : Hurwitz) * (φα r * u.1 - φα q) = φα r * splitNeg hm hα₀ u := by
      have h1 : φα r * ((oddPart n : Hurwitz) * u.1) = (oddPart n : Hurwitz) * (φα r * u.1) := by
        rw [← mul_assoc, ← Hurwitz.natCast_mul_comm (oddPart n) (φα r), mul_assoc]
      have h2 : φα r * φα (splitPos hm hα₀ u) = (oddPart n : Hurwitz) * φα q := by
        rw [← map_mul, hq, map_mul, map_natCast]
      calc (oddPart n : Hurwitz) * (φα r * u.1 - φα q)
          = φα r * ((oddPart n : Hurwitz) * u.1) - φα r * φα (splitPos hm hα₀ u) := by
            rw [mul_sub, h1, h2]
        _ = φα r * splitNeg hm hα₀ u := by rw [← hsplit, mul_add]; abel
    have hvJ : φα r * u.1 - φα q ∈ baseJSub k a₀ α₀ := by
      refine ⟨(baseOrder k a₀).sub_mem (baseOrder_mul_mem (embedQuad_inHom hm hα₀ r) u.2)
        (embedQuad_inHom hm hα₀ q), ?_⟩
      apply Hurwitz.intCast_mul_cancel (c := (oddPart n : ℤ))
        (by have := oddPart_pos (Fact.out : IsTunnellN n); omega)
      have h1 := Hurwitz.natCast_mul_comm (oddPart n) α₀.conj
      have hrwJ := baseJSub_left_mul_quad hm hα₀ r (splitNeg_mem_baseJSub hm hα₀ u)
      calc ((oddPart n : ℤ) : Hurwitz) * ((φα r * u.1 - φα q) * α₀)
          = ((oddPart n : Hurwitz) * (φα r * u.1 - φα q)) * α₀ := by rw [Int.cast_natCast, mul_assoc]
        _ = (φα r * splitNeg hm hα₀ u) * α₀ := by rw [hmul]
        _ = α₀.conj * (φα r * splitNeg hm hα₀ u) := hrwJ.2
        _ = α₀.conj * ((oddPart n : Hurwitz) * (φα r * u.1 - φα q)) := by rw [hmul]
        _ = ((oddPart n : ℤ) : Hurwitz) * (α₀.conj * (φα r * u.1 - φα q)) := by
            rw [Int.cast_natCast, ← mul_assoc, ← h1, mul_assoc]
    have hdiv : r * yw = (oddPart n : QuadRing n) *
        (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨φα r * u.1 - φα q, hvJ⟩).1 := by
      apply embedQuad_injective (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
      rw [map_mul, map_mul, map_natCast, jIdealEquiv_spec, jIdealEquiv_spec]
      dsimp only
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      exact hmul.symm
    have hmem : r * (yw * t) = ((oddPart n : QuadRing n) * t) *
        (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨φα r * u.1 - φα q, hvJ⟩).1 := by
      calc r * (yw * t) = (r * yw) * t := (mul_assoc _ _ _).symm
        _ = ((oddPart n : QuadRing n) * t) * _ := by rw [hdiv]; ring
    rw [hmem]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ⟨t, rfl⟩)
      (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨φα r * u.1 - φα q, hvJ⟩).2
  have hle' : Ideal.span ({yw} : Set (QuadRing n)) ≤ ramOddIdeal (n := n) * jIdeal hm hα₀ hw₀ := by
    have h1 : ramOddIdeal (n := n) * Ideal.span ({yw} : Set (QuadRing n)) ≤
        ramOddIdeal (n := n) * (ramOddIdeal (n := n) * jIdeal hm hα₀ hw₀) := by
      rwa [← mul_assoc, ← sq]
    -- Use Dedekind cancellation: ramOddIdeal * A ≤ ramOddIdeal * B ↔ B ∣ A (here A ≤ B)
    rw [← Ideal.dvd_iff_le] at h1 ⊢
    rcases h1 with ⟨C, hC⟩
    rw [mul_assoc] at hC
    exact ⟨C, mul_left_cancel₀ (ramOddIdeal_ne_bot (n := n)) hC⟩
  exact hle' (Ideal.subset_span rfl)

end GramDeterminantSqueeze

section GenusCharacterAtBasepoint

/-- The canonical ideal class `C₀ = [jIdeal hm hα₀ hw₀] ∈ ClassGroup (QuadRing n)`. -/
noncomputable def jClass {k : OrderKind} {n : ℕ} [Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀) :
    ClassGroup (QuadRing n) :=
  let h := baseJSub_exists_nonzero hm hα₀
  ClassGroup.mk0 ⟨jIdeal hm hα₀ h.choose_spec.1,
    mem_nonZeroDivisors_of_ne_zero (jIdeal_ne_bot hm hα₀ h.choose_spec.1 h.choose_spec.2)⟩

/-- `jClass hm hα₀` is independent of the choice of nonzero `w₀ ∈ J₀`. -/
lemma jClass_eq_mk0 {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {w₀ : Hurwitz} (hw₀ : w₀ ∈ baseJSub k a₀ α₀) (hw₀_ne : w₀ ≠ 0) :
    jClass hm hα₀ = ClassGroup.mk0 ⟨jIdeal hm hα₀ hw₀,
      mem_nonZeroDivisors_of_ne_zero (jIdeal_ne_bot hm hα₀ hw₀ hw₀_ne)⟩ := by
  dsimp only [jClass]
  set h := baseJSub_exists_nonzero hm hα₀
  set w₁ := h.choose
  have hw₁ : w₁ ∈ baseJSub k a₀ α₀ := h.choose_spec.1
  have hw₁_ne : w₁ ≠ 0 := h.choose_spec.2
  let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
  set c : QuadRing n := (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨w₁, hw₁⟩).1
  have hc_spec : φα c = w₁ * w₀.conj := jIdealEquiv_spec hm hα₀ hw₀ hw₀_ne ⟨w₁, hw₁⟩
  have hstar : φα (star c) = w₀ * w₁.conj := by
    rw [embedQuad_star, hc_spec, Hurwitz.conj_mul, Hurwitz.conj_conj]
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc_spec
    have hw₀c_ne : w₀.conj ≠ 0 := fun h' => hw₀_ne (by rw [← Hurwitz.conj_conj w₀, h', Hurwitz.conj_zero])
    exact ((Hurwitz.mul_eq_zero_iff w₁ w₀.conj).mp hc_spec.symm).elim hw₁_ne hw₀c_ne
  have hw₀n_ne : (w₀.norm : QuadRing n) ≠ 0 := by
    intro h0
    have : w₀.norm = 0 := by simpa using congrArg QuadraticAlgebra.re h0
    exact hw₀_ne ((Hurwitz.norm_eq_zero_iff w₀).mp this)
  have hideal_eq : Ideal.span ({(w₀.norm : QuadRing n)} : Set (QuadRing n)) * jIdeal hm hα₀ hw₁ =
      Ideal.span ({star c} : Set (QuadRing n)) * jIdeal hm hα₀ hw₀ := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨w, hw, hwb⟩ := hb
      have hx_mem : (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨w, hw⟩).1 ∈ jIdeal hm hα₀ hw₀ :=
        (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨w, hw⟩).2
      have hmul : (w₀.norm : QuadRing n) * b = star c * (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨w, hw⟩).1 := by
        apply embedQuad_injective (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
        rw [map_mul, embedQuad_intCast, hwb, map_mul, hstar, jIdealEquiv_spec]
        calc (w₀.norm : Hurwitz) * (w * w₁.conj)
            = w * (w₀.norm : Hurwitz) * w₁.conj := by rw [← Hurwitz.intCast_mul_comm w₀.norm w, mul_assoc]
          _ = w * (w₀.conj * w₀) * w₁.conj := by rw [Hurwitz.conj_mul_self]
          _ = (w * w₀.conj) * (w₀ * w₁.conj) := by simp only [mul_assoc]
          _ = (w₀ * w₁.conj) * (w * w₀.conj) := by
              rw [← jIdealEquiv_spec hm hα₀ hw₀ hw₀_ne ⟨w, hw⟩, ← hstar, ← map_mul, mul_comm, map_mul]
      have heq : (w₀.norm : QuadRing n) * r * b =
          (star c * r) * (jIdealEquiv hm hα₀ hw₀ hw₀_ne ⟨w, hw⟩).1 := by
        rw [mul_assoc, mul_comm r b, ← mul_assoc, hmul]; ring
      rw [heq]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩) hx_mem
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨w, hw, hwb⟩ := hb
      have hx_mem : (jIdealEquiv hm hα₀ hw₁ hw₁_ne ⟨w, hw⟩).1 ∈ jIdeal hm hα₀ hw₁ :=
        (jIdealEquiv hm hα₀ hw₁ hw₁_ne ⟨w, hw⟩).2
      have hmul : star c * b = (w₀.norm : QuadRing n) * (jIdealEquiv hm hα₀ hw₁ hw₁_ne ⟨w, hw⟩).1 := by
        apply embedQuad_injective (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
        rw [map_mul, hstar, hwb, map_mul, embedQuad_intCast, jIdealEquiv_spec]
        calc (w₀ * w₁.conj) * (w * w₀.conj)
            = (w * w₀.conj) * (w₀ * w₁.conj) := by
              rw [← hwb, ← hstar, ← map_mul, mul_comm, map_mul]
          _ = w * (w₀.conj * w₀) * w₁.conj := by simp only [mul_assoc]
          _ = w * (w₀.norm : Hurwitz) * w₁.conj := by rw [Hurwitz.conj_mul_self]
          _ = (w₀.norm : Hurwitz) * (w * w₁.conj) := by rw [← Hurwitz.intCast_mul_comm w₀.norm w, mul_assoc]
      have heq : star c * r * b =
          ((w₀.norm : QuadRing n) * r) * (jIdealEquiv hm hα₀ hw₁ hw₁_ne ⟨w, hw⟩).1 := by
        rw [mul_assoc, mul_comm r b, ← mul_assoc, hmul]; ring
      rw [heq]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩) hx_mem
  have hstar_ne : star c ≠ 0 := by intro h0; exact hc_ne (by rw [← star_star c, h0, star_zero])
  have hw₀n_span_ne : Ideal.span ({(w₀.norm : QuadRing n)} : Set (QuadRing n)) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hw₀n_ne
  have hstar_span_ne : Ideal.span ({star c} : Set (QuadRing n)) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hstar_ne
  have h1 : ClassGroup.mk0 ⟨Ideal.span ({(w₀.norm : QuadRing n)} : Set (QuadRing n)),
      mem_nonZeroDivisors_of_ne_zero hw₀n_span_ne⟩ = 1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨(w₀.norm : QuadRing n), rfl⟩⟩
  have h2 : ClassGroup.mk0 ⟨Ideal.span ({star c} : Set (QuadRing n)),
      mem_nonZeroDivisors_of_ne_zero hstar_span_ne⟩ = 1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨star c, rfl⟩⟩
  have heq_sub : (⟨Ideal.span ({(w₀.norm : QuadRing n)} : Set (QuadRing n)),
        mem_nonZeroDivisors_of_ne_zero hw₀n_span_ne⟩ *
      ⟨jIdeal hm hα₀ hw₁, mem_nonZeroDivisors_of_ne_zero (jIdeal_ne_bot hm hα₀ hw₁ hw₁_ne)⟩ :
        (Ideal (QuadRing n))⁰) =
      ⟨Ideal.span ({star c} : Set (QuadRing n)),
        mem_nonZeroDivisors_of_ne_zero hstar_span_ne⟩ *
      ⟨jIdeal hm hα₀ hw₀, mem_nonZeroDivisors_of_ne_zero (jIdeal_ne_bot hm hα₀ hw₀ hw₀_ne)⟩ :=
    Subtype.ext hideal_eq
  have hmk := congrArg ClassGroup.mk0 heq_sub
  rw [map_mul, map_mul, h1, h2, one_mul, one_mul] at hmk
  exact hmk

private lemma exists_baseJSub_norm_not_dvd_prime {k : OrderKind} {n : ℕ}
    [hnFact : Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {p : ℕ} (hp : p.Prime) (hp_odd : p ∣ oddPart n) :
    ∃ w ∈ baseJSub k a₀ α₀, w ≠ 0 ∧ ¬ (p : ℤ) ∣ (w.norm / (kScale k : ℤ)) := by
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := baseJSub_exists_nonzero hm hα₀
  obtain ⟨bI, hbI_det⟩ := exists_basis_ideal_quadRing (jIdeal hm hα₀ hw₀) (jIdeal_ne_bot hm hα₀ hw₀ hw₀_ne)
  let eJ := jIdealEquiv hm hα₀ hw₀ hw₀_ne
  let w₁ := eJ.symm (bI 0)
  let w₂ := eJ.symm (bI 1)
  have hI_norm := (gram_squeeze_master hm hα₀ hw₀ hw₀_ne).2
  by_contra hall
  push Not at hall
  have hdiv : ∀ w : baseJSub k a₀ α₀, (p : ℤ) ∣ (w.1.norm / (kScale k : ℤ)) := fun w => by
    by_cases h0 : w.1 = 0
    · simp [h0, Hurwitz.norm]
    · exact hall w.1 w.2 h0
  obtain ⟨qa, hqa⟩ := baseJSub_norm_dvd hm hα₀ w₁.2
  obtain ⟨qc, hqc⟩ := baseJSub_norm_dvd hm hα₀ w₂.2
  obtain ⟨qac, hqac⟩ := baseJSub_norm_dvd hm hα₀ ((baseJSub k a₀ α₀).add_mem w₁.2 w₂.2)
  have hk_ne : (kScale k : ℤ) ≠ 0 := by have := kScale_pos k; omega
  have hpa : (p : ℤ) ∣ qa := by
    have := hdiv w₁; rwa [hqa, Int.mul_ediv_cancel_left _ hk_ne] at this
  have hpc : (p : ℤ) ∣ qc := by
    have := hdiv w₂; rwa [hqc, Int.mul_ediv_cancel_left _ hk_ne] at this
  have hpac : (p : ℤ) ∣ qac := by
    have := hdiv ⟨w₁.1 + w₂.1, (baseJSub k a₀ α₀).add_mem w₁.2 w₂.2⟩
    rwa [hqac, Int.mul_ediv_cancel_left _ hk_ne] at this
  have hpb : (p : ℤ) ∣ (qac - qa - qc) := dvd_sub (dvd_sub hpac hpa) hpc
  -- Compute det(gramMat [w₁, w₂]) = (kScale k)^2 * (4*qa*qc - qb^2) = (kScale k)^2 * quadDisc n
  have hdet_D : 4 * qa * qc - (qac - qa - qc) ^ 2 = (quadDisc n : ℤ) := by
    let φα := embedQuad n α₀ (embSet_trace_norm hm hα₀).1 (embSet_trace_norm hm hα₀).2
    have h1 := det_gramMat_quadRing_ideal hm hα₀ bI hbI_det
    have hbilin : ∀ i j : Fin 2, hurwitzBilin (φα (bI i : QuadRing n)) (φα (bI j : QuadRing n)) =
        w₀.norm * hurwitzBilin (eJ.symm (bI i)).1 (eJ.symm (bI j)).1 := by
      intro i j
      have hbi : φα (bI i : QuadRing n) = (eJ.symm (bI i)).1 * w₀.conj := by
        have := jIdealEquiv_spec hm hα₀ hw₀ hw₀_ne (eJ.symm (bI i))
        dsimp only [eJ] at this ⊢; simpa using this
      have hbj : φα (bI j : QuadRing n) = (eJ.symm (bI j)).1 * w₀.conj := by
        have := jIdealEquiv_spec hm hα₀ hw₀ hw₀_ne (eJ.symm (bI j))
        dsimp only [eJ] at this ⊢; simpa using this
      rw [hurwitzBilin, hurwitzBilin, hbi, hbj, Hurwitz.conj_mul, Hurwitz.conj_conj]
      have hmul : (eJ.symm (bI i)).1 * w₀.conj * (w₀ * (eJ.symm (bI j)).1.conj) =
          (w₀.norm : Hurwitz) * ((eJ.symm (bI i)).1 * (eJ.symm (bI j)).1.conj) := by
        calc (eJ.symm (bI i)).1 * w₀.conj * (w₀ * (eJ.symm (bI j)).1.conj)
            = (eJ.symm (bI i)).1 * (w₀.conj * w₀) * (eJ.symm (bI j)).1.conj := by simp only [mul_assoc]
          _ = (eJ.symm (bI i)).1 * (w₀.norm : Hurwitz) * (eJ.symm (bI j)).1.conj := by
              rw [Hurwitz.conj_mul_self]
          _ = (w₀.norm : Hurwitz) * ((eJ.symm (bI i)).1 * (eJ.symm (bI j)).1.conj) := by
              rw [← Hurwitz.intCast_mul_comm w₀.norm (eJ.symm (bI i)).1, mul_assoc]
      rw [hmul, Hurwitz.intCast_eq]; simp only [Hurwitz.trace, Hurwitz.mul_c0, Hurwitz.mul_c3]; ring
    have hM : gramMat (fun i => φα (bI i : QuadRing n)) =
        w₀.norm • gramMat (fun i => (eJ.symm (bI i)).1) := by
      ext i j; simp [gramMat, hbilin]
    rw [hM, Matrix.det_smul, Fintype.card_fin] at h1
    have hbilin01 : hurwitzBilin w₁.1 w₂.1 = (kScale k : ℤ) * (qac - qa - qc) := by
      have hnorm_sum : (w₁.1 + w₂.1).norm = w₁.1.norm + w₂.1.norm + hurwitzBilin w₁.1 w₂.1 := by
        have h2 : (w₁.1 + w₂.1) * (w₁.1 + w₂.1).conj =
            w₁.1 * w₁.1.conj + w₂.1 * w₂.1.conj + (w₁.1 * w₂.1.conj + (w₁.1 * w₂.1.conj).conj) := by
          rw [Hurwitz.conj_add, Hurwitz.conj_mul, Hurwitz.conj_conj]; noncomm_ring
        rw [Hurwitz.mul_conj, Hurwitz.mul_conj, Hurwitz.mul_conj, Hurwitz.add_conj] at h2
        have h3 := congrArg Hurwitz.c0 h2
        simp only [Hurwitz.intCast_eq, Hurwitz.add_c0] at h3
        exact h3
      linarith
    have hdet2 : (gramMat (fun i => (eJ.symm (bI i)).1)).det =
        (kScale k : ℤ) ^ 2 * (4 * qa * qc - (qac - qa - qc) ^ 2) := by
      rw [Matrix.det_fin_two]
      simp only [gramMat, Matrix.of_apply, hurwitzBilin_self]
      change 2 * w₁.1.norm * (2 * w₂.1.norm) - hurwitzBilin w₁.1 w₂.1 * hurwitzBilin w₂.1 w₁.1 = _
      rw [hurwitzBilin_symm w₂.1 w₁.1, hqa, hqc, hbilin01]; ring
    rw [hdet2, hI_norm] at h1
    have hw₀_nn : 0 ≤ w₀.norm := Hurwitz.norm_nonneg w₀
    have hw₀_ne0 : w₀.norm ≠ 0 := mt (Hurwitz.norm_eq_zero_iff w₀).mp hw₀_ne
    have hcast : ((kScale k * w₀.norm.natAbs : ℕ) : ℤ) = (kScale k : ℤ) * w₀.norm := by
      push_cast; rw [abs_of_nonneg hw₀_nn]
    rw [hcast] at h1
    have hfac_pos : (0 : ℤ) < w₀.norm ^ 2 * (kScale k : ℤ) ^ 2 := by
      have : (0 : ℤ) < (kScale k : ℤ) := by exact_mod_cast kScale_pos k
      positivity
    nlinarith
  obtain ⟨ua, hua⟩ := hpa
  obtain ⟨uc, huc⟩ := hpc
  obtain ⟨ub, hub⟩ := hpb
  have hp2D : (p : ℤ) * (p : ℤ) ∣ (quadDisc n : ℤ) :=
    ⟨4 * ua * uc - ub ^ 2, by rw [← hdet_D, hub, hua, huc]; ring⟩
  have hp2D_nat : p * p ∣ quadDisc n := Int.natCast_dvd_natCast.mp (by simpa using hp2D)
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have := Nat.odd_iff.mp (oddPart_odd hnFact.out)
    obtain ⟨t, ht⟩ := hp_odd; omega
  have hp2n : p * p ∣ n := by
    unfold quadDisc at hp2D_nat; split_ifs at hp2D_nat
    · exact hp2D_nat
    · have hcop2 : p.Coprime 2 :=
        hp.coprime_iff_not_dvd.mpr (fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      have hcop4 : (p * p).Coprime 4 := by
        simpa [sq] using (hcop2.pow_left 2).pow_right 2
      exact hcop4.dvd_of_dvd_mul_left hp2D_nat
  exact hp.not_isUnit (hnFact.out.1 p hp2n)

/-- Exact genus character evaluation at a prime `p ∣ oddPart n`:
`genusChar n p hp (jClass hm hα₀) = grossSgn k p`. -/
lemma genusChar_jClass_prime {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {p : ℕ} (hp : p.Prime) (hp_odd : p ∣ oddPart n) :
    ((genusChar n p hp_odd (jClass hm hα₀) : ℤˣ) : ℤ) = grossSgn k p := by
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have := Nat.odd_iff.mp (oddPart_odd hnFact.out)
    obtain ⟨t, ht⟩ := hp_odd; omega
  obtain ⟨w, hw, hw_ne, hndvd⟩ := exists_baseJSub_norm_not_dvd_prime hm hα₀ hp hp_odd
  obtain ⟨mw_int, hmw_eq⟩ := baseJSub_norm_dvd hm hα₀ hw
  have hk_pos : 0 < kScale k := kScale_pos k
  have hw_pos : 0 < w.norm := by
    have hnn := Hurwitz.norm_nonneg w
    have hne := mt (Hurwitz.norm_eq_zero_iff w).mp hw_ne
    omega
  have hmw_pos : 0 < mw_int := by nlinarith
  set mw : ℕ := mw_int.toNat
  have hmw_cast : (mw : ℤ) = mw_int := Int.toNat_of_nonneg (by omega)
  have hmw_nat_pos : 0 < mw := by omega
  have hp_ndvd_mw : ¬ p ∣ mw := by
    intro hdvd
    apply hndvd
    rw [hmw_eq, Int.mul_ediv_cancel_left _ (by omega : (kScale k : ℤ) ≠ 0), ← hmw_cast]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have hcop_p : mw.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hp_ndvd_mw)
  -- Step 1: genusChar n p hp_odd (jClass) = jacobiSym mw p
  have hgc_eq : ((genusChar n p hp_odd (jClass hm hα₀) : ℤˣ) : ℤ) = jacobiSym (mw : ℤ) p := by
    rw [jClass_eq_mk0 hm hα₀ hw hw_ne, genusChar_mk0_val]
    have hnorm := (gram_squeeze_master hm hα₀ hw hw_ne).2
    have hwnat : w.norm.natAbs = kScale k * mw := by
      have : ((w.norm.natAbs : ℕ) : ℤ) = ((kScale k * mw : ℕ) : ℤ) := by
        push_cast; rw [abs_of_nonneg (by omega : 0 ≤ w.norm), hmw_cast, hmw_eq]
      exact_mod_cast this
    rw [hnorm, hwnat, ← mul_assoc, ← sq,
      tildeChi_mul p (pow_ne_zero 2 hk_pos.ne') hmw_nat_pos.ne',
      tildeChi_pow p hk_pos.ne' 2, tildeChi_sq_eq_one hp_odd hk_pos.ne', one_mul,
      tildeChi_eq_kron_of_coprime hmw_nat_pos.ne' hcop_p,
      kron_signedOdd_prime_eq_jacobiSym hp hp_ne2 hmw_nat_pos.ne']
  rw [hgc_eq, grossSgn_prime k hp hp_ne2]
  -- Step 2: Cyclic Lagrange identity gives jacobiSym (kScale k) p * jacobiSym mw p = jacobiSym (-1) p
  set b1 : ℤ := 2 * α₀.c1 + α₀.c3
  set b2 : ℤ := 2 * α₀.c2 + α₀.c3
  set b3 : ℤ := α₀.c3
  set c1 : ℤ := 2 * w.c1 + w.c3
  set c2 : ℤ := 2 * w.c2 + w.c3
  set c3 : ℤ := w.c3
  have hb_sum : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = (if k = .Rw then (n : ℤ) else 4 * (n : ℤ)) := by
    have h4 := Hurwitz.four_mul_norm α₀
    cases k
    · have htr : 2 * α₀.c0 + α₀.c3 = 1 := hα₀.1
      have h4n : 4 * α₀.norm = (n : ℤ) + 1 := hα₀.2.1
      rw [htr] at h4; simp only [↓reduceIte]; dsimp only [b1, b2, b3]; linarith
    · have htr : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
      have hnm : α₀.norm = (n : ℤ) := hα₀.2.1
      rw [htr] at h4; simp only [reduceCtorEq, ↓reduceIte]; dsimp only [b1, b2, b3]; linarith
    · have htr : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
      have hnm : α₀.norm = (n : ℤ) := hα₀.2.1
      rw [htr] at h4; simp only [reduceCtorEq, ↓reduceIte]; dsimp only [b1, b2, b3]; linarith
    · have htr : 2 * α₀.c0 + α₀.c3 = 0 := hα₀.1
      have hnm : α₀.norm = (n : ℤ) := hα₀.2.1
      rw [htr] at h4; simp only [reduceCtorEq, ↓reduceIte]; dsimp only [b1, b2, b3]; linarith
  have hc_sum : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 4 * w.norm := by
    have h4 := Hurwitz.four_mul_norm w
    have htr : 2 * w.c0 + w.c3 = 0 := baseJSub_trace_zero hm hα₀ hw
    rw [htr] at h4; dsimp only [c1, c2, c3]; linarith
  have horth : b1 * c1 + b2 * c2 + b3 * c3 = 0 := by
    have h := anticomm_orth_int (baseJSub_trace_zero hm hα₀ hw) hw.2
    dsimp only [b1, b2, b3, c1, c2, c3]; linarith
  have hpn : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (hp_odd.trans (oddPart_dvd_n hnFact.out))
  have hp_bsum : (p : ℤ) ∣ (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    rw [hb_sum]; split_ifs
    · exact hpn
    · exact dvd_mul_of_dvd_right hpn 4
  -- At least one of b1, b2, b3 is not divisible by p (since n is squarefree and p ≠ 2)
  have hnot_all : ¬ ((p : ℤ) ∣ b1 ∧ (p : ℤ) ∣ b2 ∧ (p : ℤ) ∣ b3) := by
    rintro ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩
    have hp2_bsum : (p : ℤ) * (p : ℤ) ∣ (if k = .Rw then (n : ℤ) else 4 * (n : ℤ)) :=
      ⟨u1 ^ 2 + u2 ^ 2 + u3 ^ 2, by rw [← hb_sum, hu1, hu2, hu3]; ring⟩
    have hp2n : p * p ∣ n := by
      split_ifs at hp2_bsum
      · exact Int.natCast_dvd_natCast.mp (by simpa using hp2_bsum)
      · have hp2_4n : p * p ∣ 4 * n := Int.natCast_dvd_natCast.mp (by simpa using hp2_bsum)
        have hcop2 : p.Coprime 2 :=
          hp.coprime_iff_not_dvd.mpr (fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        have hcop4 : (p * p).Coprime 4 := by
          simpa [sq] using (hcop2.pow_left 2).pow_right 2
        exact hcop4.dvd_of_dvd_mul_left hp2_4n
    exact hp.not_isUnit (hnFact.out.1 p hp2n)
  -- Helper: given b_k not divisible by p and b_k^2 * (4*w.norm) + cross^2 = (b1^2 + b2^2 + b3^2) * (...)
  have hfrom_lagrange : ∀ bk cross sq_other : ℤ, ¬ (p : ℤ) ∣ bk →
      bk ^ 2 * (4 * w.norm) + cross ^ 2 = (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * sq_other →
      jacobiSym (mw : ℤ) p = jacobiSym (-(kScale k : ℤ)) p := by
    intro bk cross sq_other hbk hlag
    have hcong : ((2 * bk) ^ 2 * ((kScale k : ℤ) * (mw : ℤ)) : ℤ) ≡ -(cross ^ 2) [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hdiff : (-(cross ^ 2)) - (2 * bk) ^ 2 * ((kScale k : ℤ) * (mw : ℤ)) =
          -((b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * sq_other) := by
        have hw_eq' : w.norm = (kScale k : ℤ) * (mw : ℤ) := by rw [hmw_cast]; exact hmw_eq
        rw [hw_eq'] at hlag; linarith
      rw [hdiff]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left hp_bsum _)
    have hsym := jacobiSym.mod_left' hcong
    have hcross_ndvd : ¬ (p : ℤ) ∣ cross := by
      intro hpc
      have hdiv_lhs : (p : ℤ) ∣ (2 * bk) ^ 2 * ((kScale k : ℤ) * (mw : ℤ)) := by
        have hd : (p : ℤ) ∣ (-(cross ^ 2)) - (2 * bk) ^ 2 * ((kScale k : ℤ) * (mw : ℤ)) :=
          Int.modEq_iff_dvd.mp hcong
        have hc2 : (p : ℤ) ∣ -(cross ^ 2) := dvd_neg.mpr (dvd_pow hpc (by norm_num))
        have := dvd_sub hc2 hd
        simpa using this
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      rcases hpZ.dvd_or_dvd hdiv_lhs with h1 | h2
      · have h2bk := hpZ.dvd_of_dvd_pow h1
        rcases hpZ.dvd_or_dvd h2bk with h2' | hbk'
        · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2'))
        · exact hbk hbk'
      · rcases hpZ.dvd_or_dvd h2 with hk' | hm'
        · have hk_nat : p ∣ kScale k := Int.natCast_dvd_natCast.mp hk'
          have hk2 : kScale k ∣ 2 ^ 5 := by cases k <;> decide
          have hp32 : p ∣ 2 ^ 5 := hk_nat.trans hk2
          exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp32))
        · exact hp_ndvd_mw (Int.natCast_dvd_natCast.mp hm')
    have h2bk_cop : (2 * bk).natAbs.Coprime p := by
      refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hd => ?_)
      have h1 : (p : ℤ) ∣ 2 * bk := Int.natCast_dvd.mpr hd
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      rcases hpZ.dvd_or_dvd h1 with h2' | hbk'
      · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2'))
      · exact hbk hbk'
    have hcr_cop : cross.natAbs.Coprime p :=
      Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (fun hd => hcross_ndvd (Int.natCast_dvd.mpr hd)))
    have hk_cop : (kScale k).Coprime p := by
      refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hd => ?_)
      have hk2 : kScale k ∣ 2 ^ 5 := by cases k <;> decide
      exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (hd.trans hk2)))
    rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym_sq_left_eq_one h2bk_cop, one_mul,
      show -(cross ^ 2) = (-1) * cross ^ 2 by ring, jacobiSym.mul_left,
      jacobiSym_sq_left_eq_one hcr_cop, mul_one] at hsym
    have hk_sq : jacobiSym (kScale k : ℤ) p * jacobiSym (kScale k : ℤ) p = 1 := by
      rw [← sq]
      exact jacobiSym_sq_eq_one_of_coprime (a := (kScale k : ℤ)) (by simpa using hk_cop)
    calc jacobiSym (mw : ℤ) p
        = (jacobiSym (kScale k : ℤ) p * jacobiSym (kScale k : ℤ) p) * jacobiSym (mw : ℤ) p := by
          rw [hk_sq, one_mul]
      _ = jacobiSym (kScale k : ℤ) p * (jacobiSym (kScale k : ℤ) p * jacobiSym (mw : ℤ) p) := by ring
      _ = jacobiSym (kScale k : ℤ) p * jacobiSym (-1) p := by rw [hsym]
      _ = jacobiSym (-(kScale k : ℤ)) p := by
          rw [mul_comm, ← jacobiSym.mul_left]; ring_nf
  by_cases h1 : ¬ (p : ℤ) ∣ b1
  · exact hfrom_lagrange b1 (b2 * c3 - b3 * c2) (c2 ^ 2 + c3 ^ 2) h1 (by
      rw [← hc_sum]; linear_combination (b1 * c1 - b2 * c2 - b3 * c3) * horth)
  · by_cases h2 : ¬ (p : ℤ) ∣ b2
    · exact hfrom_lagrange b2 (b3 * c1 - b1 * c3) (c3 ^ 2 + c1 ^ 2) h2 (by
        rw [← hc_sum]; linear_combination (b2 * c2 - b3 * c3 - b1 * c1) * horth)
    · have h3 : ¬ (p : ℤ) ∣ b3 := fun hb3 => hnot_all ⟨not_not.mp h1, not_not.mp h2, hb3⟩
      exact hfrom_lagrange b3 (b1 * c2 - b2 * c1) (c1 ^ 2 + c2 ^ 2) h3 (by
        rw [← hc_sum]; linear_combination (b3 * c3 - b1 * c1 - b2 * c2) * horth)

/-- Exact genus character evaluation for EVERY divisor `e ∣ oddPart n`:
`genusChar n e he (jClass hm hα₀) = grossSgn k e`. -/
theorem genusChar_jClass_eq_grossSgn {k : OrderKind} {n : ℕ} [hnFact : Fact (IsTunnellN n)]
    (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    {e : ℕ} (he : e ∣ oddPart n) :
    ((genusChar n e he (jClass hm hα₀) : ℤˣ) : ℤ) = grossSgn k e := by
  have he_sf : Squarefree e := (oddPart_squarefree hnFact.out).squarefree_of_dvd he
  have hprod : ∏ p ∈ e.primeFactors, p = e := Nat.prod_primeFactors_of_squarefree he_sf
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (hsub : s ⊆ (oddPart n).primeFactors) →
      ∀ hdvd : (∏ p ∈ s, p) ∣ oddPart n,
        ((genusChar n (∏ p ∈ s, p) hdvd (jClass hm hα₀) : ℤˣ) : ℤ) = grossSgn k (∏ p ∈ s, p) by
    have hsub : e.primeFactors ⊆ (oddPart n).primeFactors :=
      Nat.primeFactors_mono he (oddPart_pos hnFact.out).ne'
    have h := this e.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hsub
    generalize hprod_eq : (∏ p ∈ e.primeFactors, p) = e' at h hprod
    subst hprod
    exact h he
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ hdvd
    simp only [Finset.prod_empty, genusChar_one_eq_one, grossSgn_one]; rfl
  | insert p s hps ih =>
    intro hpr hsub hdvd
    have hp_prime : p.Prime := hpr p (Finset.mem_insert_self p s)
    have hp_odd : p ∣ oddPart n := Nat.dvd_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))
    have hs_sub : s ⊆ (oddPart n).primeFactors :=
      (Finset.subset_insert p s).trans hsub
    have hs_dvd : (∏ q ∈ s, q) ∣ oddPart n := by
      have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hs_sub
      rwa [Nat.prod_primeFactors_of_squarefree (oddPart_squarefree hnFact.out)] at h1
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_prime (hpr q (Finset.mem_insert_of_mem hq))).mpr
        (fun h => hps (h ▸ hq))
    have hmul_eq : ∏ q ∈ insert p s, q = p * ∏ q ∈ s, q := Finset.prod_insert hps
    have hsym_eq : p * (∏ q ∈ s, q) / (p.gcd (∏ q ∈ s, q)) ^ 2 = ∏ q ∈ insert p s, q := by
      rw [hcop.gcd_eq_one, one_pow, Nat.div_one, hmul_eq]
    have hsym_dvd : p * (∏ q ∈ s, q) / (p.gcd (∏ q ∈ s, q)) ^ 2 ∣ oddPart n :=
      hsym_eq.symm ▸ hdvd
    have hgc_mul := congrArg (fun f => ((f (jClass hm hα₀) : ℤˣ) : ℤ))
      (genusChar_symmDiff_mul (n := n) hp_odd hs_dvd hsym_dvd)
    have h1 : ((genusChar n (∏ q ∈ insert p s, q) hdvd (jClass hm hα₀) : ℤˣ) : ℤ) =
        ((genusChar n p hp_odd (jClass hm hα₀) : ℤˣ) : ℤ) *
        ((genusChar n (∏ q ∈ s, q) hs_dvd (jClass hm hα₀) : ℤˣ) : ℤ) := by
      have hcast : ((genusChar n (p * (∏ q ∈ s, q) / (p.gcd (∏ q ∈ s, q)) ^ 2) hsym_dvd
          (jClass hm hα₀) : ℤˣ) : ℤ) =
          ((genusChar n p hp_odd (jClass hm hα₀) : ℤˣ) : ℤ) *
          ((genusChar n (∏ q ∈ s, q) hs_dvd (jClass hm hα₀) : ℤˣ) : ℤ) := by
        simpa [MonoidHom.mul_apply, Units.val_mul] using hgc_mul
      generalize hsym_e : p * (∏ q ∈ s, q) / (p.gcd (∏ q ∈ s, q)) ^ 2 = e' at hsym_dvd hcast hsym_eq
      subst hsym_eq
      exact hcast
    rw [h1, genusChar_jClass_prime hm hα₀ hp_prime hp_odd,
      ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq)) hs_sub hs_dvd,
      hmul_eq, grossSgn_mul k (odd_of_dvd_oddPart hp_odd) (odd_of_dvd_oddPart hs_dvd)]

end GenusCharacterAtBasepoint

end Conjectures.MathEncyclopedia.TunnellConverseOdd
