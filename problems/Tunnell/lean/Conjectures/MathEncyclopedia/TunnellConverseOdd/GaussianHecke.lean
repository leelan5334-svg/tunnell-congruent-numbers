import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMForm
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Gaussian Integer Primary Arithmetic and Hecke Theory for `fCM` and `fCM2`

We identify `cmCoeff m` with the sum of primary Gaussian integers of norm `m`:
  `((cmCoeff m : ℤ) : GaussianInt) = ∑ α ∈ primaryOfNorm m, α`.

From the Euclidean domain arithmetic of `GaussianInt` (`ℤ[i]`) we deduce:
1. `cmCoeff_mul`: multiplicativity `cmCoeff (m * n) = cmCoeff m * cmCoeff n` for coprime `m, n`.
2. `cmCoeff_prime_pow_rec`: Hecke recurrence at every odd prime `p`:
   `cmCoeff (p ^ (k + 2)) = cmCoeff p * cmCoeff (p ^ (k + 1)) - p * cmCoeff (p ^ k)`.
3. `cmCoeff_prime_one_mod_four`: for `p % 4 = 1`, `cmCoeff p = 2 * π.re` for primary `π` with `π.norm = p`.
4. `cmCoeff_prime_sq_le`: Ramanujan bound `(cmCoeff p) ^ 2 ≤ 4 * p` for every prime `p`.
5. `cmCoeff2_eq_jacobi_two_mul_cmCoeff`: `cmCoeff2 m = jacobiSym 2 m * cmCoeff m`.
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open Zsqrtd GaussianInt

private lemma gaussianInt_norm_pow (x : GaussianInt) (k : ℕ) : (x ^ k).norm = x.norm ^ k :=
  (Zsqrtd.normMonoidHom (d := -1)).map_pow x k

private lemma gaussianInt_isUnit_iff_norm_eq_one (x : GaussianInt) :
    IsUnit x ↔ x.norm = 1 := by
  rw [← Zsqrtd.norm_eq_one_iff]
  have hnn := GaussianInt.norm_nonneg x
  omega

/-- A Gaussian integer `α = a + b i` is primary if `a ≡ 1 (mod 2)`, `b ≡ 0 (mod 2)`, and
`a + b ≡ 1 (mod 4)` (equivalently `α ≡ 1 (mod (1 + i)^3)`). -/
def IsPrimary (α : GaussianInt) : Prop :=
  α.re % 2 = 1 ∧ α.im % 2 = 0 ∧ (α.re + α.im) % 4 = 1

instance : DecidablePred IsPrimary := fun α => by
  unfold IsPrimary; infer_instance

lemma isPrimary_one : IsPrimary 1 := by
  simp [IsPrimary]

lemma IsPrimary.mul {α β : GaussianInt} (hα : IsPrimary α) (hβ : IsPrimary β) :
    IsPrimary (α * β) := by
  rcases hα with ⟨ha1, ha2, ha4⟩
  rcases hβ with ⟨hb1, hb2, hb4⟩
  refine ⟨?_, ?_, ?_⟩
  · change (α.re * β.re + (-1) * α.im * β.im) % 2 = 1
    have hre : α.re * β.re % 2 = 1 := by
      rw [Int.mul_emod, ha1, hb1]; decide
    have him : ((-1) * α.im * β.im) % 2 = 0 := by
      rw [Int.mul_emod, hb2]; simp
    omega
  · change (α.re * β.im + α.im * β.re) % 2 = 0
    have h1 : α.re * β.im % 2 = 0 := by rw [Int.mul_emod, hb2]; simp
    have h2 : α.im * β.re % 2 = 0 := by rw [Int.mul_emod, ha2]; simp
    omega
  · change ((α.re * β.re + (-1) * α.im * β.im) + (α.re * β.im + α.im * β.re)) % 4 = 1
    have hbd : 4 ∣ α.im * β.im := by
      obtain ⟨b, hb⟩ : 2 ∣ α.im := Int.dvd_of_emod_eq_zero ha2
      obtain ⟨d, hd⟩ : 2 ∣ β.im := Int.dvd_of_emod_eq_zero hb2
      exact ⟨b * d, by rw [hb, hd]; ring⟩
    have hid : (α.re * β.re + (-1) * α.im * β.im) + (α.re * β.im + α.im * β.re) =
        (α.re + α.im) * (β.re + β.im) - 2 * (α.im * β.im) := by ring
    rw [hid]
    obtain ⟨k, hk⟩ := hbd
    rw [hk]
    have hprod : ((α.re + α.im) * (β.re + β.im)) % 4 = 1 := by
      rw [Int.mul_emod, ha4, hb4]; decide
    omega

lemma IsPrimary.pow {α : GaussianInt} (hα : IsPrimary α) (k : ℕ) : IsPrimary (α ^ k) := by
  induction k with
  | zero => simpa using isPrimary_one
  | succ k ih => rw [pow_succ]; exact ih.mul hα

lemma IsPrimary.star {α : GaussianInt} (hα : IsPrimary α) : IsPrimary (star α) := by
  rcases hα with ⟨h1, h2, h4⟩
  refine ⟨h1, ?_, ?_⟩
  · change (-α.im) % 2 = 0; omega
  · change (α.re + (-α.im)) % 4 = 1; omega

lemma IsPrimary.norm_mod_four {α : GaussianInt} (hα : IsPrimary α) : α.norm % 4 = 1 := by
  rcases hα with ⟨h1, h2, _⟩
  have hdef : α.norm = α.re * α.re + α.im * α.im := by
    simp [Zsqrtd.norm_def]
  rw [hdef]
  obtain ⟨a, ha⟩ : ∃ a, α.re = 2 * a + 1 := ⟨α.re / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, α.im = 2 * b := ⟨α.im / 2, by omega⟩
  rw [ha, hb]
  have : (2 * a + 1) * (2 * a + 1) + 2 * b * (2 * b) = 4 * (a ^ 2 + a + b ^ 2) + 1 := by ring
  rw [this]; omega

lemma IsPrimary.ne_zero {α : GaussianInt} (hα : IsPrimary α) : α ≠ 0 := by
  intro h; rw [h] at hα; simp [IsPrimary] at hα

lemma gaussianInt_isUnit_iff (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  constructor
  · intro hu
    have hn : u.norm = 1 := (gaussianInt_isUnit_iff_norm_eq_one u).mp hu
    have hdef : u.re * u.re + u.im * u.im = 1 := by
      simpa [Zsqrtd.norm_def] using hn
    have hre_le : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have him_le : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hcases : (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
        (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
      rcases (show u.re = -1 ∨ u.re = 0 ∨ u.re = 1 by omega) with hr | hr | hr <;>
        rcases (show u.im = -1 ∨ u.im = 0 ∨ u.im = 1 by omega) with hi | hi | hi <;>
        first
        | (rw [hr, hi] at hdef; norm_num at hdef; done)
        | (rw [hr, hi]; decide)
    rcases hcases with ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩
    · left; ext <;> simp [r, i]
    · right; left; ext <;> simp [r, i]
    · right; right; left; ext <;> simp [r, i]
    · right; right; right; ext <;> simp [r, i]
  · rintro (rfl | rfl | rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact (gaussianInt_isUnit_iff_norm_eq_one _).mpr (by simp [Zsqrtd.norm_def])
    · exact (gaussianInt_isUnit_iff_norm_eq_one _).mpr (by simp [Zsqrtd.norm_def])

lemma IsPrimary.exists_unique_unit_mul {α : GaussianInt} (hodd : α.norm % 2 = 1) :
    ∃! u : GaussianInt, IsUnit u ∧ IsPrimary (u * α) := by
  have hdef : α.norm = α.re * α.re + α.im * α.im := by simp [Zsqrtd.norm_def]
  rw [hdef] at hodd
  have huniq : ∀ u₁ u₂ : GaussianInt,
      IsUnit u₁ → IsPrimary (u₁ * α) → IsUnit u₂ → IsPrimary (u₂ * α) → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hp₁ hu₂ hp₂
    rw [gaussianInt_isUnit_iff] at hu₁ hu₂
    rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso
         simp only [IsPrimary, one_mul, neg_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
           Zsqrtd.re_mul, Zsqrtd.im_mul] at hp₁ hp₂
         omega)
  have hex : ∃ u : GaussianInt, IsUnit u ∧ IsPrimary (u * α) := by
    by_cases hre : α.re % 2 = 1
    · have him : α.im % 2 = 0 := by
        have h1 : α.re * α.re % 2 = 1 := by rw [Int.mul_emod, hre]; decide
        have h2 : α.im * α.im % 2 = 0 := by omega
        by_contra h
        have h3 : α.im % 2 = 1 := by omega
        have h4 : α.im * α.im % 2 = 1 := by rw [Int.mul_emod, h3]; decide
        omega
      by_cases h4 : (α.re + α.im) % 4 = 1
      · exact ⟨1, isUnit_one, by rw [one_mul]; exact ⟨hre, him, h4⟩⟩
      · refine ⟨-1, isUnit_one.neg, ?_⟩
        simp only [IsPrimary, neg_mul, one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg]
        omega
    · have hre0 : α.re % 2 = 0 := by omega
      have him : α.im % 2 = 1 := by
        have h1 : α.re * α.re % 2 = 0 := by rw [Int.mul_emod, hre0]; simp
        have h2 : α.im * α.im % 2 = 1 := by omega
        by_contra h
        have h3 : α.im % 2 = 0 := by omega
        have h4 : α.im * α.im % 2 = 0 := by rw [Int.mul_emod, h3]; simp
        omega
      by_cases h4 : (-α.im + α.re) % 4 = 1
      · refine ⟨⟨0, 1⟩, (gaussianInt_isUnit_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        simp only [IsPrimary, Zsqrtd.re_mul, Zsqrtd.im_mul]
        omega
      · refine ⟨⟨0, -1⟩, (gaussianInt_isUnit_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
        simp only [IsPrimary, Zsqrtd.re_mul, Zsqrtd.im_mul]
        omega
  obtain ⟨u, hu, hpu⟩ := hex
  exact ⟨u, ⟨hu, hpu⟩, fun v ⟨hv, hpv⟩ => huniq v u hv hpv hu hpu⟩

lemma IsPrimary.eq_of_associated {α β : GaussianInt}
    (hα : IsPrimary α) (hβ : IsPrimary β) (h : Associated α β) : α = β := by
  obtain ⟨u, hu⟩ := h
  have hodd : α.norm % 2 = 1 := by have := hα.norm_mod_four; omega
  obtain ⟨u₀, _, huniq⟩ := IsPrimary.exists_unique_unit_mul hodd
  have h1 : (1 : GaussianInt) = u₀ := huniq 1 ⟨isUnit_one, by simpa using hα⟩
  have h2 : (u : GaussianInt) = u₀ := huniq u ⟨u.isUnit, by rwa [mul_comm, hu]⟩
  have hu1 : (u : GaussianInt) = 1 := h2.trans h1.symm
  rw [← hu, hu1, mul_one]

lemma IsPrimary.of_mul_left {α β : GaussianInt}
    (hα : IsPrimary α) (hαβ : IsPrimary (α * β)) : IsPrimary β := by
  have hodd_αβ : (α * β).norm % 2 = 1 := by have := hαβ.norm_mod_four; omega
  have hodd_β : β.norm % 2 = 1 := by
    rw [Zsqrtd.norm_mul] at hodd_αβ
    by_contra h
    have hβ0 : β.norm % 2 = 0 := by omega
    have : α.norm * β.norm % 2 = 0 := by rw [Int.mul_emod, hβ0]; simp
    omega
  obtain ⟨u, ⟨hu, huβ⟩, _⟩ := IsPrimary.exists_unique_unit_mul hodd_β
  have hαuβ : IsPrimary (α * (u * β)) := hα.mul huβ
  have hass : Associated (α * β) (α * (u * β)) := by
    obtain ⟨u', rfl⟩ := hu
    exact ⟨u', by ring⟩
  have heq : α * β = α * (u * β) := hαβ.eq_of_associated hαuβ hass
  have hβ_eq : β = u * β := mul_left_cancel₀ hα.ne_zero heq
  rwa [hβ_eq]

/-- The finite set of primary Gaussian integers of norm `m`. -/
def primaryOfNorm (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).filter
      (fun α => IsPrimary α ∧ α.norm = (m : ℤ))

lemma mem_primaryOfNorm {m : ℕ} {α : GaussianInt} :
    α ∈ primaryOfNorm m ↔ IsPrimary α ∧ α.norm = (m : ℤ) := by
  simp only [primaryOfNorm, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, Prod.exists, and_iff_right_iff_imp]
  rintro ⟨_, hnorm⟩
  have hdef : α.re * α.re + α.im * α.im = (m : ℤ) := by
    simpa [Zsqrtd.norm_def] using hnorm
  have hre : -(m : ℤ) ≤ α.re ∧ α.re ≤ (m : ℤ) := by
    constructor <;> nlinarith [sq_nonneg α.re, sq_nonneg α.im]
  have him : -(m : ℤ) ≤ α.im ∧ α.im ≤ (m : ℤ) := by
    constructor <;> nlinarith [sq_nonneg α.re, sq_nonneg α.im]
  exact ⟨α.re, α.im, ⟨hre, him⟩, by cases α; rfl⟩

lemma cmCoeff_eq_sum_primaryOfNorm (m : ℕ) :
    cmCoeff m = ∑ α ∈ primaryOfNorm m, α.re := by
  let sgn : ℤ → ℤ := fun r => if Even r then 1 else -1
  have hsgn_sq : ∀ r : ℤ, sgn r * sgn r = 1 := fun r => by dsimp [sgn]; split_ifs <;> norm_num
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter
      (fun p => (4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (m : ℤ))
  have hcm : cmCoeff m = ∑ p ∈ S, (4 * p.1 + 1) * sgn p.2 := by
    unfold cmCoeff
    rw [← Finset.sum_product']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [sgn]
    split_ifs <;> ring
  rw [hcm]
  refine Finset.sum_nbij (fun p => (⟨(4 * p.1 + 1) * sgn p.2, 2 * p.2⟩ : GaussianInt))
    ?_ ?_ ?_ ?_
  · intro ⟨k, r⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [mem_primaryOfNorm]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp [sgn]; split_ifs <;> omega
    · dsimp; omega
    · dsimp [sgn]
      split_ifs with hr
      · rcases hr with ⟨t, rfl⟩; omega
      · have : r % 2 = 1 := by
          by_contra h; apply hr; exact ⟨r / 2, by omega⟩
        omega
    · simp only [Zsqrtd.norm_def]
      have h1 := hsgn_sq r
      have h2 : ((4 * k + 1) * sgn r) * ((4 * k + 1) * sgn r) = (4 * k + 1) ^ 2 := by
        calc ((4 * k + 1) * sgn r) * ((4 * k + 1) * sgn r)
            = (4 * k + 1) ^ 2 * (sgn r * sgn r) := by ring
          _ = (4 * k + 1) ^ 2 := by rw [h1, mul_one]
      linarith [hp.2]
  · intro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ h
    simp only [Zsqrtd.ext_iff] at h
    have hr : r₁ = r₂ := by omega
    subst hr
    have h1 := hsgn_sq r₁
    have hk : 4 * k₁ + 1 = 4 * k₂ + 1 := by
      have := congrArg (· * sgn r₁) h.1
      calc 4 * k₁ + 1 = (4 * k₁ + 1) * (sgn r₁ * sgn r₁) := by rw [h1, mul_one]
        _ = (4 * k₁ + 1) * sgn r₁ * sgn r₁ := by ring
        _ = (4 * k₂ + 1) * sgn r₁ * sgn r₁ := this
        _ = (4 * k₂ + 1) * (sgn r₁ * sgn r₁) := by ring
        _ = 4 * k₂ + 1 := by rw [h1, mul_one]
    ext <;> omega
  · intro α hα
    rw [Finset.mem_coe, mem_primaryOfNorm] at hα
    rcases hα with ⟨⟨hre1, him2, hsum4⟩, hnorm⟩
    let r : ℤ := α.im / 2
    have hr_eq : 2 * r = α.im := by omega
    let a : ℤ := α.re * sgn r
    have ha_mod : a % 4 = 1 := by
      dsimp [a, sgn]
      split_ifs with hr
      · rcases hr with ⟨t, ht⟩; omega
      · have : r % 2 = 1 := by
          by_contra h; apply hr; exact ⟨r / 2, by omega⟩
        omega
    let k : ℤ := (a - 1) / 4
    have hk_eq : 4 * k + 1 = a := by omega
    have hre_eq : (4 * k + 1) * sgn r = α.re := by
      rw [hk_eq]
      calc α.re * sgn r * sgn r = α.re * (sgn r * sgn r) := by ring
        _ = α.re := by rw [hsgn_sq r, mul_one]
    have hsq : (4 * k + 1) ^ 2 + 4 * r ^ 2 = (m : ℤ) := by
      have hdef : α.re * α.re + α.im * α.im = (m : ℤ) := by simpa [Zsqrtd.norm_def] using hnorm
      have h1 : (4 * k + 1) ^ 2 = α.re * α.re := by
        rw [hk_eq]; dsimp [a]
        calc (α.re * sgn r) ^ 2 = α.re * α.re * (sgn r * sgn r) := by ring
          _ = α.re * α.re := by rw [hsgn_sq r, mul_one]
      have h2 : 4 * r ^ 2 = α.im * α.im := by rw [← hr_eq]; ring
      linarith
    refine ⟨(k, r), ?_, ?_⟩
    · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsq⟩ <;> nlinarith [sq_nonneg (4 * k + 1), sq_nonneg r]
    · ext <;> simp [hre_eq, hr_eq]
  · intro ⟨k, r⟩ _; rfl

lemma sum_primaryOfNorm_im (m : ℕ) : ∑ α ∈ primaryOfNorm m, α.im = 0 := by
  have hneg : ∑ α ∈ primaryOfNorm m, α.im = -(∑ α ∈ primaryOfNorm m, α.im) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij star ?_ ?_ ?_ ?_
    · intro α hα
      rw [mem_primaryOfNorm] at hα ⊢
      exact ⟨hα.1.star, by rw [Zsqrtd.norm_conj]; exact hα.2⟩
    · intro α₁ _ α₂ _ h; exact star_injective h
    · intro α hα
      rw [Finset.mem_coe, mem_primaryOfNorm] at hα
      refine ⟨star α, ?_, star_star α⟩
      rw [Finset.mem_coe, mem_primaryOfNorm]
      exact ⟨hα.1.star, by rw [Zsqrtd.norm_conj]; exact hα.2⟩
    · intro α _; simp [Zsqrtd.im_star]
  omega

lemma cmCoeff_eq_sum_primaryOfNorm_gaussianInt (m : ℕ) :
    ((cmCoeff m : ℤ) : GaussianInt) = ∑ α ∈ primaryOfNorm m, α := by
  ext
  · rw [Zsqrtd.re_intCast, cmCoeff_eq_sum_primaryOfNorm]
    have hre : ∀ s : Finset GaussianInt, (∑ α ∈ s, α).re = ∑ α ∈ s, α.re := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]
    rw [hre]
  · rw [Zsqrtd.im_intCast]
    have him : ∀ s : Finset GaussianInt, (∑ α ∈ s, α).im = ∑ α ∈ s, α.im := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]
    rw [him, sum_primaryOfNorm_im]

lemma cmCoeff_zero : cmCoeff 0 = 0 := by
  rw [cmCoeff_eq_sum_primaryOfNorm]
  have hempty : primaryOfNorm 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro α hα
    rw [mem_primaryOfNorm] at hα
    exact hα.1.ne_zero (GaussianInt.norm_eq_zero.mp (by simpa using hα.2))
  simp [hempty]

lemma cmCoeff_one : cmCoeff 1 = 1 := by
  rw [cmCoeff_eq_sum_primaryOfNorm]
  have hsing : primaryOfNorm 1 = {1} := by
    ext α
    rw [mem_primaryOfNorm, Finset.mem_singleton]
    constructor
    · rintro ⟨hprim, hnorm⟩
      have hu : IsUnit α := (gaussianInt_isUnit_iff_norm_eq_one α).mpr (by simpa using hnorm)
      exact hprim.eq_of_associated isPrimary_one ⟨hu.unit⁻¹, by simp⟩
    · rintro rfl; exact ⟨isPrimary_one, by simp [Zsqrtd.norm_def]⟩
  simp [hsing]

lemma cmCoeff_eq_zero_of_mod_four_ne_one {m : ℕ} (hm : m % 4 ≠ 1) : cmCoeff m = 0 := by
  rw [cmCoeff_eq_sum_primaryOfNorm]
  have hempty : primaryOfNorm m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro α hα
    rw [mem_primaryOfNorm] at hα
    have h4 := hα.1.norm_mod_four
    rw [hα.2] at h4
    omega
  simp [hempty]

/-- Multiplicativity of `cmCoeff` for coprime natural numbers. -/
theorem cmCoeff_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    cmCoeff (m * n) = cmCoeff m * cmCoeff n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [cmCoeff_zero]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [cmCoeff_zero]
  have hcop : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
    have h1 : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    obtain ⟨u, v, huv⟩ := h1
    refine ⟨(u : GaussianInt), (v : GaussianInt), ?_⟩
    exact_mod_cast huv
  have hbij : ∑ γ ∈ primaryOfNorm (m * n), γ =
      ∑ p ∈ primaryOfNorm m ×ˢ primaryOfNorm n, p.1 * p.2 := by
    symm
    refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨α, β⟩ hp
      simp only [Finset.mem_product, mem_primaryOfNorm] at hp ⊢
      exact ⟨hp.1.1.mul hp.2.1, by rw [Zsqrtd.norm_mul, hp.1.2, hp.2.2]; push_cast; ring⟩
    · intro ⟨α₁, β₁⟩ h₁ ⟨α₂, β₂⟩ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, mem_primaryOfNorm] at h₁ h₂
      have hα₁_dvd : α₁ ∣ (m : GaussianInt) := ⟨star α₁, by
        rw [← Zsqrtd.norm_eq_mul_conj, h₁.1.2]; push_cast; rfl⟩
      have hβ₂_dvd : β₂ ∣ (n : GaussianInt) := ⟨star β₂, by
        rw [← Zsqrtd.norm_eq_mul_conj, h₂.2.2]; push_cast; rfl⟩
      have hcop_αβ : IsCoprime α₁ β₂ := by
        obtain ⟨a, b, hab⟩ := hcop
        obtain ⟨c, hc⟩ := hα₁_dvd
        obtain ⟨d, hd⟩ := hβ₂_dvd
        refine ⟨a * c, b * d, ?_⟩
        calc a * c * α₁ + b * d * β₂ = a * (α₁ * c) + b * (β₂ * d) := by ring
          _ = a * (m : GaussianInt) + b * (n : GaussianInt) := by rw [← hc, ← hd]
          _ = 1 := hab
      have hα_dvd : α₁ ∣ α₂ :=
        hcop_αβ.dvd_of_dvd_mul_right ⟨β₁, heq.symm⟩
      obtain ⟨c, hc⟩ := hα_dvd
      have hcnorm : c.norm = 1 := by
        have hmul := congrArg Zsqrtd.norm hc
        rw [Zsqrtd.norm_mul, h₁.1.2, h₂.1.2] at hmul
        have hmpos : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        exact mul_left_cancel₀ hmpos (by linarith : (m : ℤ) * c.norm = (m : ℤ) * 1)
      have hcu : IsUnit c := (gaussianInt_isUnit_iff_norm_eq_one c).mpr hcnorm
      have hα_eq : α₁ = α₂ := h₁.1.1.eq_of_associated h₂.1.1 ⟨hcu.unit, by simpa using hc.symm⟩
      subst hα_eq
      have hβ_eq : β₁ = β₂ := mul_left_cancel₀ h₁.1.1.ne_zero heq
      exact Prod.ext rfl hβ_eq
    · intro γ hγ
      rw [Finset.mem_coe, mem_primaryOfNorm] at hγ
      let g : GaussianInt := EuclideanDomain.gcd γ (m : GaussianInt)
      let h : GaussianInt := EuclideanDomain.gcd γ (n : GaussianInt)
      have hgγ : g ∣ γ := EuclideanDomain.gcd_dvd_left _ _
      have hgm : g ∣ (m : GaussianInt) := EuclideanDomain.gcd_dvd_right _ _
      have hhγ : h ∣ γ := EuclideanDomain.gcd_dvd_left _ _
      have hhn : h ∣ (n : GaussianInt) := EuclideanDomain.gcd_dvd_right _ _
      have hcop_gh : IsCoprime g h := by
        obtain ⟨a, b, hab⟩ := hcop
        obtain ⟨c, hc⟩ := hgm
        obtain ⟨d, hd⟩ := hhn
        refine ⟨a * c, b * d, ?_⟩
        calc a * c * g + b * d * h = a * (g * c) + b * (h * d) := by ring
          _ = a * (m : GaussianInt) + b * (n : GaussianInt) := by rw [← hc, ← hd]
          _ = 1 := hab
      have hgh_dvd : g * h ∣ γ := hcop_gh.mul_dvd hgγ hhγ
      obtain ⟨γ₁, hγ₁⟩ := hgγ
      obtain ⟨m₁, hm₁⟩ := hgm
      have hg0 : g ≠ 0 := by
        intro hg0; rw [hg0, zero_mul] at hγ₁; exact hγ.1.ne_zero hγ₁
      have hcop_γ₁m₁ : IsCoprime γ₁ m₁ := by
        have hbez := EuclideanDomain.gcd_eq_gcd_ab γ (m : GaussianInt)
        change g = γ * EuclideanDomain.gcdA γ (m : GaussianInt) +
            (m : GaussianInt) * EuclideanDomain.gcdB γ (m : GaussianInt) at hbez
        refine ⟨EuclideanDomain.gcdA γ (m : GaussianInt), EuclideanDomain.gcdB γ (m : GaussianInt), ?_⟩
        apply mul_left_cancel₀ hg0
        calc g * (EuclideanDomain.gcdA γ (m : GaussianInt) * γ₁ +
              EuclideanDomain.gcdB γ (m : GaussianInt) * m₁)
            = (g * γ₁) * EuclideanDomain.gcdA γ (m : GaussianInt) +
              (g * m₁) * EuclideanDomain.gcdB γ (m : GaussianInt) := by ring
          _ = γ * EuclideanDomain.gcdA γ (m : GaussianInt) +
              (m : GaussianInt) * EuclideanDomain.gcdB γ (m : GaussianInt) := by rw [← hγ₁, ← hm₁]
          _ = g := hbez.symm
          _ = g * 1 := (mul_one g).symm
      have hγ_dvd_mn : γ ∣ (m : GaussianInt) * (n : GaussianInt) := by
        refine ⟨star γ, ?_⟩
        rw [← Zsqrtd.norm_eq_mul_conj, hγ.2]; push_cast; rfl
      have hγ₁_dvd_m₁n : γ₁ ∣ m₁ * (n : GaussianInt) := by
        obtain ⟨t, ht⟩ := hγ_dvd_mn
        refine ⟨t, mul_left_cancel₀ hg0 ?_⟩
        calc g * (m₁ * (n : GaussianInt)) = (g * m₁) * (n : GaussianInt) := by ring
          _ = (m : GaussianInt) * (n : GaussianInt) := by rw [← hm₁]
          _ = γ * t := ht
          _ = (g * γ₁) * t := by rw [hγ₁]
          _ = g * (γ₁ * t) := by ring
      have hγ₁_dvd_n : γ₁ ∣ (n : GaussianInt) := hcop_γ₁m₁.dvd_of_dvd_mul_left hγ₁_dvd_m₁n
      have hγ₁_dvd_h : γ₁ ∣ h := EuclideanDomain.dvd_gcd ⟨g, by rw [hγ₁, mul_comm]⟩ hγ₁_dvd_n
      have hγ_dvd_gh : γ ∣ g * h := by
        rw [hγ₁]; exact mul_dvd_mul_left g hγ₁_dvd_h
      have hass : Associated (g * h) γ := associated_of_dvd_dvd hgh_dvd hγ_dvd_gh
      have hnorm_gh : g.norm * h.norm = (m : ℤ) * (n : ℤ) := by
        obtain ⟨u, hu⟩ := hass
        have hu1 : (u : GaussianInt).norm = 1 :=
          (gaussianInt_isUnit_iff_norm_eq_one _).mp u.isUnit
        have h1 := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hu1, mul_one, hγ.2] at h1
        simpa using h1
      have hg_dvd_m2 : g.norm.natAbs ∣ m ^ 2 := by
        have h1 := congrArg Zsqrtd.norm hm₁
        rw [Zsqrtd.norm_mul] at h1
        have hmnorm : ((m : GaussianInt).norm) = (m : ℤ) ^ 2 := by
          simp [Zsqrtd.norm_def, sq]
        rw [hmnorm] at h1
        refine ⟨m₁.norm.natAbs, ?_⟩
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg g), abs_of_nonneg (GaussianInt.norm_nonneg m₁)]
        exact h1
      have hh_dvd_n2 : h.norm.natAbs ∣ n ^ 2 := by
        obtain ⟨t, ht⟩ := hhn
        have h1 := congrArg Zsqrtd.norm ht
        rw [Zsqrtd.norm_mul] at h1
        have hnnorm : ((n : GaussianInt).norm) = (n : ℤ) ^ 2 := by
          simp [Zsqrtd.norm_def, sq]
        rw [hnnorm] at h1
        refine ⟨t.norm.natAbs, ?_⟩
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg h), abs_of_nonneg (GaussianInt.norm_nonneg t)]
        exact h1
      have hnat_mul : g.norm.natAbs * h.norm.natAbs = m * n := by
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg g), abs_of_nonneg (GaussianInt.norm_nonneg h)]
        exact hnorm_gh
      have hm_dvd_g : m ∣ g.norm.natAbs :=
        (hmn.pow_right 2 |>.coprime_dvd_right hh_dvd_n2).dvd_of_dvd_mul_right ⟨n, hnat_mul⟩
      have hn_dvd_h : n ∣ h.norm.natAbs :=
        (hmn.symm.pow_right 2 |>.coprime_dvd_right hg_dvd_m2).dvd_of_dvd_mul_left
          ⟨m, by rw [hnat_mul, mul_comm]⟩
      have hg_norm : g.norm = (m : ℤ) := by
        obtain ⟨k₁, hk₁⟩ := hm_dvd_g
        obtain ⟨k₂, hk₂⟩ := hn_dvd_h
        have hkk : (m * n) * (k₁ * k₂) = m * n := by
          calc (m * n) * (k₁ * k₂) = (m * k₁) * (n * k₂) := by ring
            _ = g.norm.natAbs * h.norm.natAbs := by rw [← hk₁, ← hk₂]
            _ = m * n := hnat_mul
        have hk12 : k₁ * k₂ = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hm0)
          (Nat.pos_of_ne_zero hn0)) (by simpa using hkk)
        have hk1 : k₁ = 1 := (mul_eq_one.mp hk12).1
        have : g.norm.natAbs = m := by rw [hk₁, hk1, mul_one]
        rw [← GaussianInt.abs_natCast_norm g, this]
      have hh_norm : h.norm = (n : ℤ) := by
        have hmpos : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        rw [hg_norm] at hnorm_gh
        exact mul_left_cancel₀ hmpos hnorm_gh
      have hodd_g : g.norm % 2 = 1 := by
        have h4 := hγ.1.norm_mod_four
        rw [hγ.2] at h4
        rw [hg_norm]
        have : (m * n : ℕ) % 2 = 1 := by omega
        have hm_odd : m % 2 = 1 := by
          by_contra hm_even
          have : m % 2 = 0 := by omega
          have : (m * n) % 2 = 0 := by rw [Nat.mul_mod, this]; simp
          omega
        omega
      have hodd_h : h.norm % 2 = 1 := by
        have h4 := hγ.1.norm_mod_four
        rw [hγ.2] at h4
        rw [hh_norm]
        have : (m * n : ℕ) % 2 = 1 := by omega
        have hn_odd : n % 2 = 1 := by
          by_contra hn_even
          have : n % 2 = 0 := by omega
          have : (m * n) % 2 = 0 := by rw [Nat.mul_mod, this]; simp
          omega
        omega
      obtain ⟨u, ⟨hu, hu_prim⟩, _⟩ := IsPrimary.exists_unique_unit_mul hodd_g
      obtain ⟨v, ⟨hv, hv_prim⟩, _⟩ := IsPrimary.exists_unique_unit_mul hodd_h
      have hu_norm : u.norm = 1 := (gaussianInt_isUnit_iff_norm_eq_one u).mp hu
      have hv_norm : v.norm = 1 := (gaussianInt_isUnit_iff_norm_eq_one v).mp hv
      refine ⟨(u * g, v * h), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, mem_primaryOfNorm]
        exact ⟨⟨hu_prim, by rw [Zsqrtd.norm_mul, hu_norm, one_mul, hg_norm]⟩,
          ⟨hv_prim, by rw [Zsqrtd.norm_mul, hv_norm, one_mul, hh_norm]⟩⟩
      · have hass' : Associated (u * g * (v * h)) γ := by
          have h1 : Associated (u * g * (v * h)) (g * h) := by
            obtain ⟨u', rfl⟩ := hu
            obtain ⟨v', rfl⟩ := hv
            refine ⟨(u' * v')⁻¹, ?_⟩
            have hmul_inv : ((u' : GaussianInt) * ((u'⁻¹ : GaussianIntˣ) : GaussianInt)) = 1 := by
              simp
            have hmul_inv2 : ((v' : GaussianInt) * ((v'⁻¹ : GaussianIntˣ) : GaussianInt)) = 1 := by
              simp
            have hinv_cast : (((u' * v')⁻¹ : GaussianIntˣ) : GaussianInt) =
                ((v'⁻¹ : GaussianIntˣ) : GaussianInt) * ((u'⁻¹ : GaussianIntˣ) : GaussianInt) := by
              rw [mul_inv_rev, Units.val_mul]
            rw [hinv_cast]
            calc (u' : GaussianInt) * g * ((v' : GaussianInt) * h) *
                  (((v'⁻¹ : GaussianIntˣ) : GaussianInt) * ((u'⁻¹ : GaussianIntˣ) : GaussianInt))
                = ((u' : GaussianInt) * ((u'⁻¹ : GaussianIntˣ) : GaussianInt)) *
                  ((v' : GaussianInt) * ((v'⁻¹ : GaussianIntˣ) : GaussianInt)) * (g * h) := by ring
              _ = g * h := by rw [hmul_inv, hmul_inv2, one_mul, one_mul]
          exact h1.trans hass
        exact (hu_prim.mul hv_prim).eq_of_associated hγ.1 hass'
  have hG : ((cmCoeff (m * n) : ℤ) : GaussianInt) =
      ((cmCoeff m : ℤ) : GaussianInt) * ((cmCoeff n : ℤ) : GaussianInt) := by
    rw [cmCoeff_eq_sum_primaryOfNorm_gaussianInt, cmCoeff_eq_sum_primaryOfNorm_gaussianInt,
      cmCoeff_eq_sum_primaryOfNorm_gaussianInt, hbij, Finset.sum_product,
      Finset.sum_mul_sum]
  have hre := congrArg Zsqrtd.re hG
  simpa using hre

/-- At a prime `p ≡ 3 (mod 4)`, `cmCoeff (p ^ (2 * j)) = (-p) ^ j` and `cmCoeff (p ^ (2 * j + 1)) = 0`. -/
lemma cmCoeff_prime_three_mod_four_even {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (j : ℕ) :
    cmCoeff (p ^ (2 * j)) = (-(p : ℤ)) ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_prime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have hnegp_prim : IsPrimary (-(p : GaussianInt)) := by
    refine ⟨?_, ?_, ?_⟩
    · change (-(p : ℤ)) % 2 = 1; omega
    · change (-(0 : ℤ)) % 2 = 0; omega
    · change (-(p : ℤ) + -(0 : ℤ)) % 4 = 1; omega
  have hsing : primaryOfNorm (p ^ (2 * j)) = {(-(p : GaussianInt)) ^ j} := by
    ext α
    rw [mem_primaryOfNorm, Finset.mem_singleton]
    constructor
    · rintro ⟨hprim, hnorm⟩
      suffices ∀ n : ℕ, ∀ β : GaussianInt, IsPrimary β → β.norm = ((p ^ (2 * n) : ℕ) : ℤ) →
          β = (-(p : GaussianInt)) ^ n from this j α hprim hnorm
      intro n
      induction n with
      | zero =>
        intro β hβ hbn
        have hu : IsUnit β := (gaussianInt_isUnit_iff_norm_eq_one β).mpr (by simpa using hbn)
        exact hβ.eq_of_associated isPrimary_one ⟨hu.unit⁻¹, by simp⟩
      | succ n ih =>
        intro β hβ hbn
        have hpdvd : (p : GaussianInt) ∣ β * star β := by
          rw [← Zsqrtd.norm_eq_mul_conj, hbn]
          refine ⟨((p ^ (2 * n + 1) : ℕ) : GaussianInt), ?_⟩
          have : 2 * (n + 1) = 1 + (2 * n + 1) := by omega
          rw [this, pow_add, pow_one]; push_cast; rfl
        have hpdvdβ : (p : GaussianInt) ∣ β := by
          rcases hp_prime.dvd_or_dvd hpdvd with h | h
          · exact h
          · obtain ⟨c, hc⟩ := h
            refine ⟨star c, ?_⟩
            have hst := congrArg star hc
            simp only [star_star, star_mul, star_natCast] at hst
            rw [mul_comm] at hst
            exact hst
        obtain ⟨γ, hγ⟩ := hpdvdβ
        have hβeq : β = (-(p : GaussianInt)) * (-γ) := by rw [hγ]; ring
        have hγprim : IsPrimary (-γ) := hnegp_prim.of_mul_left (by rwa [← hβeq])
        have hγnorm : (-γ).norm = ((p ^ (2 * n) : ℕ) : ℤ) := by
          have h1 := congrArg Zsqrtd.norm hβeq
          rw [Zsqrtd.norm_mul, hbn] at h1
          have hpn : (-(p : GaussianInt)).norm = (p : ℤ) ^ 2 := by
            simp [Zsqrtd.norm_def, sq]
          rw [hpn] at h1
          have hp2ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
          apply mul_left_cancel₀ hp2ne
          calc (p : ℤ) ^ 2 * (-γ).norm = ((p ^ (2 * (n + 1)) : ℕ) : ℤ) := h1.symm
            _ = (p : ℤ) ^ 2 * ((p ^ (2 * n) : ℕ) : ℤ) := by
                push_cast; rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
        rw [hβeq, ih (-γ) hγprim hγnorm, pow_succ']
    · rintro rfl
      refine ⟨hnegp_prim.pow j, ?_⟩
      rw [gaussianInt_norm_pow]
      have hpn : (-(p : GaussianInt)).norm = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
      rw [hpn, ← pow_mul]; push_cast; rfl
  rw [cmCoeff_eq_sum_primaryOfNorm, hsing, Finset.sum_singleton]
  have hcast : ((-(p : GaussianInt)) ^ j) = (((-(p : ℤ)) ^ j : ℤ) : GaussianInt) := by
    push_cast; rfl
  rw [hcast, Zsqrtd.re_intCast]

lemma cmCoeff_prime_three_mod_four_odd {p : ℕ} (hp3 : p % 4 = 3) (j : ℕ) :
    cmCoeff (p ^ (2 * j + 1)) = 0 := by
  apply cmCoeff_eq_zero_of_mod_four_ne_one
  have h1 : p ^ (2 * j) % 4 = 1 := by
    rw [pow_mul]
    have hp2 : p ^ 2 % 4 = 1 := by
      rw [sq, Nat.mul_mod, hp3]
    rw [Nat.pow_mod, hp2, one_pow]; decide
  rw [pow_succ, Nat.mul_mod, h1, hp3]; decide

/-- For a prime `p ≡ 1 (mod 4)`, there exists a primary Gaussian prime `π` with `π.norm = p`. -/
lemma exists_primary_prime_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ π : GaussianInt, IsPrimary π ∧ π.norm = (p : ℤ) ∧ Prime π := by
  have : Fact p.Prime := ⟨hp⟩
  have hnotp : ¬ Prime (p : GaussianInt) := by
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p]; omega
  have hnotirr : ¬ Irreducible (p : GaussianInt) :=
    fun h => hnotp (irreducible_iff_prime.mp h)
  obtain ⟨a, b, hab⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p hnotirr
  let π₀ : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hnorm0 : π₀.norm = (p : ℤ) := by
    have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    simp only [π₀, Zsqrtd.norm_def]
    linarith [sq (a : ℤ), sq (b : ℤ)]
  have hodd : π₀.norm % 2 = 1 := by rw [hnorm0]; omega
  obtain ⟨u, ⟨hu, hu_prim⟩, _⟩ := IsPrimary.exists_unique_unit_mul hodd
  have hunorm : u.norm = 1 := (gaussianInt_isUnit_iff_norm_eq_one u).mp hu
  refine ⟨u * π₀, hu_prim, by rw [Zsqrtd.norm_mul, hunorm, one_mul, hnorm0], ?_⟩
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hunit
    have h1 := (gaussianInt_isUnit_iff_norm_eq_one (u * π₀)).mp hunit
    rw [Zsqrtd.norm_mul, hunorm, one_mul, hnorm0] at h1
    have := hp.one_lt; omega
  · intro x y hxy
    have h1 := congrArg Zsqrtd.norm hxy
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hunorm, one_mul, hnorm0] at h1
    have hnat : x.norm.natAbs * y.norm.natAbs = p := by
      zify
      rw [abs_of_nonneg (GaussianInt.norm_nonneg x), abs_of_nonneg (GaussianInt.norm_nonneg y)]
      exact h1.symm
    rcases (Nat.dvd_prime hp).mp ⟨y.norm.natAbs, hnat.symm⟩ with hx1 | hxp
    · left
      exact (Zsqrtd.norm_eq_one_iff (x := x)).mp hx1
    · right
      have hy1 : y.norm.natAbs = 1 := by
        rw [hxp] at hnat
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hnat)
      exact (Zsqrtd.norm_eq_one_iff (x := y)).mp hy1

/-- Explicit primary elements of norm `p^k` for a prime `p ≡ 1 (mod 4)`. -/
lemma primaryOfNorm_prime_pow_one_mod_four {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hprim : IsPrimary π) (hnorm : π.norm = (p : ℤ)) (hπ : Prime π) (k : ℕ) :
    primaryOfNorm (p ^ k) =
      (Finset.range (k + 1)).image (fun j => π ^ j * (star π) ^ (k - j)) := by
  ext α
  rw [mem_primaryOfNorm, Finset.mem_image]
  constructor
  · rintro ⟨hα_prim, hα_norm⟩
    suffices ∀ n : ℕ, ∀ β : GaussianInt, IsPrimary β → β.norm = ((p ^ n : ℕ) : ℤ) →
        ∃ j ∈ Finset.range (n + 1), π ^ j * star π ^ (n - j) = β from
      this k α hα_prim hα_norm
    intro n
    induction n with
    | zero =>
      intro β hβ hbn
      have hu : IsUnit β := (gaussianInt_isUnit_iff_norm_eq_one β).mpr (by simpa using hbn)
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simpa using (isPrimary_one.eq_of_associated hβ ⟨hu.unit, by simp⟩)
    | succ n ih =>
      intro β hβ hbn
      have hπ_dvd : π ∣ β * star β := by
        rw [← Zsqrtd.norm_eq_mul_conj, hbn]
        refine ⟨star π * ((p ^ n : ℕ) : GaussianInt), ?_⟩
        rw [← mul_assoc, ← Zsqrtd.norm_eq_mul_conj, hnorm, pow_succ']; push_cast; rfl
      rcases hπ.dvd_or_dvd hπ_dvd with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
      · have hγ_prim : IsPrimary γ := hprim.of_mul_left (by rwa [← hγ])
        have hγ_norm : γ.norm = ((p ^ n : ℕ) : ℤ) := by
          have h1 := congrArg Zsqrtd.norm hγ
          rw [Zsqrtd.norm_mul, hnorm, hbn] at h1
          have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          apply mul_left_cancel₀ hp0
          calc (p : ℤ) * γ.norm = ((p ^ (n + 1) : ℕ) : ℤ) := h1.symm
            _ = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by push_cast; rw [pow_succ']
        obtain ⟨j, hj, hjeq⟩ := ih γ hγ_prim hγ_norm
        rw [Finset.mem_range] at hj
        refine ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.succ_sub_succ, pow_succ', mul_assoc, hjeq, ← hγ]
      · have hst := congrArg star hγ
        simp only [star_star, star_mul] at hst
        rw [mul_comm] at hst
        have hγ_prim : IsPrimary (star γ) := hprim.star.of_mul_left (by rwa [← hst])
        have hγ_norm : (star γ).norm = ((p ^ n : ℕ) : ℤ) := by
          have h1 := congrArg Zsqrtd.norm hst
          rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hnorm, hbn] at h1
          have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          apply mul_left_cancel₀ hp0
          calc (p : ℤ) * (star γ).norm = ((p ^ (n + 1) : ℕ) : ℤ) := h1.symm
            _ = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by push_cast; rw [pow_succ']
        obtain ⟨j, hj, hjeq⟩ := ih (star γ) hγ_prim hγ_norm
        rw [Finset.mem_range] at hj
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ', mul_left_comm, hjeq, ← hst]
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    refine ⟨(hprim.pow j).mul (hprim.star.pow (k - j)), ?_⟩
    rw [Zsqrtd.norm_mul, gaussianInt_norm_pow, gaussianInt_norm_pow, Zsqrtd.norm_conj,
      hnorm, ← pow_add, Nat.add_sub_of_le (by omega)]
    push_cast; rfl

lemma cmCoeff_prime_pow_one_mod_four_gaussianInt {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hprim : IsPrimary π) (hnorm : π.norm = (p : ℤ)) (hπ : Prime π) (k : ℕ) :
    ((cmCoeff (p ^ k) : ℤ) : GaussianInt) =
      ∑ j ∈ Finset.range (k + 1), π ^ j * (star π) ^ (k - j) := by
  rw [cmCoeff_eq_sum_primaryOfNorm_gaussianInt,
    primaryOfNorm_prime_pow_one_mod_four hp hprim hnorm hπ k]
  have hne_star : ¬ (π ∣ star π) := by
    intro ⟨c, hc⟩
    have hcnorm : c.norm = 1 := by
      have h1 := congrArg Zsqrtd.norm hc
      rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, hnorm] at h1
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact mul_left_cancel₀ hp0 (by linarith : (p : ℤ) * c.norm = (p : ℤ) * 1)
    have hcu : IsUnit c := (gaussianInt_isUnit_iff_norm_eq_one c).mpr hcnorm
    have heq : π = star π := hprim.eq_of_associated hprim.star ⟨hcu.unit, by simpa using hc.symm⟩
    have him0 : π.im = 0 := by
      have := congrArg Zsqrtd.im heq
      simp only [Zsqrtd.im_star] at this
      omega
    have hsq : π.re.natAbs ^ 2 = p := by
      zify
      rw [sq_abs]
      have hdef : π.re * π.re + π.im * π.im = (p : ℤ) := by simpa [Zsqrtd.norm_def] using hnorm
      rw [him0] at hdef
      linarith [sq π.re]
    have hdiv : π.re.natAbs ∣ p := ⟨π.re.natAbs, by rw [← sq, hsq]⟩
    rcases (Nat.dvd_prime hp).mp hdiv with h1 | h2
    · rw [h1] at hsq; have := hp.one_lt; omega
    · rw [h2] at hsq; nlinarith [hp.one_lt]
  rw [Finset.sum_image]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hstep : ∀ a b : ℕ, a < k + 1 → b < k + 1 → a < b →
      π ^ a * star π ^ (k - a) = π ^ b * star π ^ (k - b) → False := by
    intro a b ha hb hlt hab
    have hmul : π ^ a * star π ^ (k - b) * star π ^ (b - a) =
        π ^ a * star π ^ (k - b) * π ^ (b - a) := by
      calc π ^ a * star π ^ (k - b) * star π ^ (b - a)
          = π ^ a * star π ^ ((k - b) + (b - a)) := by rw [mul_assoc, ← pow_add]
        _ = π ^ a * star π ^ (k - a) := by rw [show (k - b) + (b - a) = k - a by omega]
        _ = π ^ b * star π ^ (k - b) := hab
        _ = π ^ (a + (b - a)) * star π ^ (k - b) := by rw [show a + (b - a) = b by omega]
        _ = π ^ a * star π ^ (k - b) * π ^ (b - a) := by rw [pow_add]; ring
    have hne0 : π ^ a * star π ^ (k - b) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hprim.ne_zero) (pow_ne_zero _ hprim.star.ne_zero)
    have hpow : star π ^ (b - a) = π ^ (b - a) := mul_left_cancel₀ hne0 hmul
    have hdvd : π ∣ star π ^ (b - a) := by
      rw [hpow]
      exact dvd_pow_self π (by omega)
    exact hne_star (hπ.dvd_of_dvd_pow hdvd)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hstep j₁ j₂ hj₁ hj₂ hlt heq
  · exact hstep j₂ j₁ hj₂ hj₁ hlt heq.symm

lemma cmCoeff_prime_one_mod_four {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hprim : IsPrimary π) (hnorm : π.norm = (p : ℤ)) (hπ : Prime π) :
    cmCoeff p = 2 * π.re := by
  have h1 := cmCoeff_prime_pow_one_mod_four_gaussianInt hp hprim hnorm hπ 1
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self] at h1
  have hre := congrArg Zsqrtd.re h1
  simp only [Zsqrtd.re_intCast, Zsqrtd.re_add, Zsqrtd.re_star] at hre
  omega

/-- Hecke recurrence for `cmCoeff` at every odd prime `p`. -/
theorem cmCoeff_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    cmCoeff (p ^ (k + 2)) = cmCoeff p * cmCoeff (p ^ (k + 1)) - (p : ℤ) * cmCoeff (p ^ k) := by
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by
    have := hp.eq_two_or_odd; omega) with hp1 | hp3
  · obtain ⟨π, hprim, hnorm, hπ⟩ := exists_primary_prime_of_mod_four_eq_one hp hp1
    have hG := cmCoeff_prime_pow_one_mod_four_gaussianInt hp hprim hnorm hπ
    have hp_eq : ((p : ℤ) : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
    have hap_eq : ((cmCoeff p : ℤ) : GaussianInt) = π + star π := by
      have := hG 1
      simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self] at this
      rw [this, add_comm]
    have hrecG : ((cmCoeff (p ^ (k + 2)) : ℤ) : GaussianInt) +
        ((p : ℤ) : GaussianInt) * ((cmCoeff (p ^ k) : ℤ) : GaussianInt) =
        ((cmCoeff p : ℤ) : GaussianInt) * ((cmCoeff (p ^ (k + 1)) : ℤ) : GaussianInt) := by
      rw [hG (k + 2), hG k, hG (k + 1), hp_eq, hap_eq, add_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      have hL : (∑ j ∈ Finset.range (k + 1 + 1), π * (π ^ j * star π ^ (k + 1 - j))) =
          ∑ j ∈ Finset.range (k + 2), π ^ (j + 1) * star π ^ (k + 2 - (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.succ_sub_succ, pow_succ', mul_assoc]
      have hR : (∑ j ∈ Finset.range (k + 1 + 1), star π * (π ^ j * star π ^ (k + 1 - j))) =
          star π ^ (k + 2) +
            ∑ j ∈ Finset.range (k + 1), (π * star π) * (π ^ j * star π ^ (k - j)) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        congr 1
        · rw [← pow_succ']
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [show k + 1 - (j + 1) = k - j by omega, pow_succ']
          ring
      rw [hL, hR]
      rw [Finset.sum_range_succ' (fun j => π ^ j * star π ^ (k + 2 - j)) (k + 2)]
      simp only [pow_zero, one_mul, Nat.sub_zero]
      ring
    have hre := congrArg Zsqrtd.re hrecG
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      mul_zero, add_zero] at hre
    linarith
  · have hap : cmCoeff p = 0 := cmCoeff_eq_zero_of_mod_four_ne_one (by omega)
    rw [hap, zero_mul, zero_sub]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j + 2 = 2 * (j + 1) by omega, show j + j = 2 * j by omega,
        cmCoeff_prime_three_mod_four_even hp hp3 (j + 1),
        cmCoeff_prime_three_mod_four_even hp hp3 j, pow_succ']
      ring
    · rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
        cmCoeff_prime_three_mod_four_odd hp3 (j + 1),
        cmCoeff_prime_three_mod_four_odd hp3 j, mul_zero, neg_zero]

/-- Ramanujan bound `(cmCoeff p) ^ 2 ≤ 4 * p` for every prime `p`. -/
theorem cmCoeff_prime_sq_le {p : ℕ} (hp : p.Prime) : (cmCoeff p) ^ 2 ≤ 4 * (p : ℤ) := by
  by_cases hp1 : p % 4 = 1
  · obtain ⟨π, hprim, hnorm, hπ⟩ := exists_primary_prime_of_mod_four_eq_one hp hp1
    rw [cmCoeff_prime_one_mod_four hp hprim hnorm hπ]
    have hdef : π.re * π.re + π.im * π.im = (p : ℤ) := by simpa [Zsqrtd.norm_def] using hnorm
    nlinarith [sq_nonneg π.im]
  · rw [cmCoeff_eq_zero_of_mod_four_ne_one hp1]
    positivity

lemma cmCoeff_two_pow_succ (k : ℕ) : cmCoeff (2 ^ (k + 1)) = 0 := by
  apply cmCoeff_eq_zero_of_mod_four_ne_one
  have : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
  omega

/-- Exact twist relation `cmCoeff2 m = jacobiSym 2 m * cmCoeff m`. -/
theorem cmCoeff2_eq_jacobi_two_mul_cmCoeff (m : ℕ) :
    cmCoeff2 m = jacobiSym 2 m * cmCoeff m := by
  by_cases hm4 : m % 4 = 1
  · have hodd : Odd m := ⟨m / 2, by omega⟩
    have hj : jacobiSym 2 m = if m % 8 = 1 then 1 else -1 := by
      rw [jacobiSym.at_two hodd]
      have hmod : m % 8 = 1 ∨ m % 8 = 5 := by omega
      rcases hmod with h | h
      · have hz : (m : ZMod 8) = 1 := by rw [← ZMod.natCast_mod m 8, h]; rfl
        simp only [h, ↓reduceIte, ZMod.χ₈, hz]; rfl
      · have hz : (m : ZMod 8) = 5 := by rw [← ZMod.natCast_mod m 8, h]; rfl
        have hne1 : m % 8 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte, ZMod.χ₈, hz]; rfl
    rw [hj]
    unfold cmCoeff2 cmCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases heq : (4 * k + 1) ^ 2 + 4 * r ^ 2 = (m : ℤ)
    · simp only [heq, ↓reduceIte]
      have hmod8 : ((4 * k + 1) ^ 2 + 4 * r ^ 2) % 8 = (m : ℤ) % 8 := congrArg (· % 8) heq
      have h4k : (4 * k + 1) ^ 2 % 8 = 1 := by
        have : (4 * k + 1) ^ 2 = 8 * (2 * k ^ 2 + k) + 1 := by ring
        rw [this]; omega
      by_cases hr : Even r
      · rcases hr with ⟨t, rfl⟩
        have hr8 : (4 * (t + t) ^ 2) % 8 = 0 := by
          have : 4 * (t + t) ^ 2 = 8 * (2 * t ^ 2) := by ring
          rw [this]; omega
        have hm8 : m % 8 = 1 := by omega
        have hEv : Even (t + t) := ⟨t, rfl⟩
        simp only [hm8, hEv, ↓reduceIte, one_mul]
      · have hr1 : r % 2 = 1 := by
          by_contra h; apply hr; exact ⟨r / 2, by omega⟩
        obtain ⟨t, ht⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
        have hr8 : (4 * r ^ 2) % 8 = 4 := by
          rw [ht]
          have : 4 * (2 * t + 1) ^ 2 = 8 * (2 * t ^ 2 + 2 * t) + 4 := by ring
          rw [this]; omega
        have hm8 : m % 8 = 5 := by omega
        have hne1 : m % 8 ≠ 1 := by omega
        simp only [hne1, hr, ↓reduceIte]; ring
    · simp only [heq, ↓reduceIte, mul_zero]
  · rw [cmCoeff_eq_zero_of_mod_four_ne_one hm4, mul_zero]
    unfold cmCoeff2
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ => ?_
    split_ifs with heq
    · exfalso
      have h4 : ((4 * k + 1) ^ 2 + 4 * r ^ 2) % 4 = 1 := by
        have : (4 * k + 1) ^ 2 + 4 * r ^ 2 = 4 * (4 * k ^ 2 + 2 * k + r ^ 2) + 1 := by ring
        rw [this]; omega
      rw [heq] at h4; omega
    · rfl

end Conjectures.MathEncyclopedia.TunnellConverseOdd
