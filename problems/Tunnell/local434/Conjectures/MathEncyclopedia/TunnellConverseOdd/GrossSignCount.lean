import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossWeights

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A sign pattern is prescribed at the primes where the normalized second
norm is nonzero. At a common divisor both signs work. The count is exact
even for the empty set of primes and for the zero shell.
-/

lemma gross_dvd_of_primes {d x : ℕ} (hs : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ x) : d ∣ x := by
  have hg := hs.squarefree_of_dvd (Nat.gcd_dvd_left d x)
  have he : d.primeFactors = (d.gcd x).primeFactors := by
    apply Finset.Subset.antisymm _ (Nat.primeFactors_mono (Nat.gcd_dvd_left d x) hs.ne_zero)
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp,Nat.dvd_gcd hpd (h p hpp hpd),hg.ne_zero⟩
  have hd : d = d.gcd x := by
    calc
      _ = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
      _ = _ := by rw [he,Nat.prod_primeFactors_of_squarefree hg]
  exact hd.symm ▸ Nat.gcd_dvd_right d x

def GrossSignOK (d plus minus e : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → if p ∣ e then p ∣ plus else p ∣ minus

section SignCount

open scoped Classical

variable {d b plus minus : ℕ}

lemma grossSignOK_factor {g h : ℕ} (hgh : g * h = d) (hc : g.Coprime h)
    (hs : Squarefree d) (hgb : g ∣ b) (hcb : h.Coprime b)
    (hall : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ plus ∨ p ∣ minus)
    (hboth : ∀ p : ℕ, p.Prime → p ∣ d → (p ∣ plus ∧ p ∣ minus ↔ p ∣ b))
    {i f : ℕ} (hi : i ∣ g) (hf : f ∣ h) :
    GrossSignOK d plus minus (i * f) ↔ f = h.gcd plus := by
  have hhd : h ∣ d := hgh ▸ dvd_mul_left h g
  have hsf := hs.squarefree_of_dvd hhd
  have hpif : ∀ p : ℕ, p.Prime → p ∣ h → (p ∣ i * f ↔ p ∣ f) := by
    intro p hp hph
    exact ⟨fun H => ((hc.symm.coprime_dvd_left hph).coprime_dvd_right hi).dvd_of_dvd_mul_left H,
      fun H => dvd_mul_of_dvd_right H _⟩
  constructor
  · intro H
    have heq : ∀ p : ℕ, p.Prime → p ∣ h → (p ∣ f ↔ p ∣ plus) := by
      intro p hp hph
      have hpd := hph.trans hhd
      have HH := H p hp hpd
      simp only [hpif p hp hph] at HH
      by_cases hpf : p ∣ f
      · exact iff_of_true hpf (by simpa only [ite_eq_left hpf] using HH)
      · rw [ite_eq_right hpf] at HH
        exact iff_of_false hpf fun hpplus =>
          (hp.coprime_iff_not_dvd.mp (hcb.coprime_dvd_left hph)) ((hboth p hp hpd).mp ⟨hpplus,HH⟩)
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd hf (gross_dvd_of_primes (hsf.squarefree_of_dvd hf)
        fun p hp hpf => (heq p hp (hpf.trans hf)).mp hpf)
    · exact gross_dvd_of_primes (hsf.squarefree_of_dvd (Nat.gcd_dvd_left h plus))
        fun p hp hpg => (heq p hp (hpg.trans (Nat.gcd_dvd_left h plus))).mpr
          (hpg.trans (Nat.gcd_dvd_right h plus))
  · intro heq p hp hpd
    have hpd' : p ∣ g * h := hgh.symm ▸ hpd
    rcases hp.dvd_mul.mp hpd' with hpg|hph
    · obtain ⟨hp₁,hp₂⟩ := (hboth p hp hpd).mpr (hpg.trans hgb)
      split <;> assumption
    · simp only [hpif p hp hph]
      rw [heq]
      split
      next hpg => exact hpg.trans (Nat.gcd_dvd_right h plus)
      next hpg => exact (hall p hp hpd).resolve_left (fun H => hpg (Nat.dvd_gcd hph H))

theorem grossSignOK_count (hs : Squarefree d)
    (hall : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ plus ∨ p ∣ minus)
    (hboth : ∀ p : ℕ, p.Prime → p ∣ d → (p ∣ plus ∧ p ∣ minus ↔ p ∣ b)) :
    ∑ e ∈ d.divisors, (if GrossSignOK d plus minus e then (1 : ℤ) else 0) =
      (d.gcd b).divisors.card := by
  let g := d.gcd b
  let h := d / g
  have hdp := Nat.pos_of_ne_zero hs.ne_zero
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left b hdp
  have hhp : 0 < h := Nat.div_pos (Nat.le_of_dvd hdp (Nat.gcd_dvd_left d b)) hgp
  have hgh : g * h = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d b)
  have hc := Nat.coprime_of_squarefree_mul (hgh.symm ▸ hs : Squarefree (g * h))
  have hcb : h.Coprime b := by
    by_cases hb : b = 0
    · simp [h,g,hb,Nat.div_self hdp]
    · exact Nat.coprime_div_gcd_of_squarefree hs hb
  have hr := gross_divisor_product hgp hhp hc
    (fun e => if GrossSignOK d plus minus e then (1 : ℤ) else 0)
  rw [hgh] at hr
  rw [hr]
  have hgmem : h.gcd plus ∈ h.divisors := Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_left h plus,hhp.ne'⟩
  calc
    _ = ∑ _i ∈ g.divisors, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      calc
        _ = ∑ f ∈ h.divisors, (if f = h.gcd plus then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          simp only [grossSignOK_factor hgh hc hs (Nat.gcd_dvd_right d b) hcb hall hboth
            (Nat.dvd_of_mem_divisors hi) (Nat.dvd_of_mem_divisors hf)]
        _ = _ := by simp [hgmem]
    _ = _ := by simp [g]

lemma gross_divisor_count (hs : Squarefree d) (b : ℕ) :
    d.divisors.card = (d.gcd b).divisors.card * (d / d.gcd b).divisors.card := by
  have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left d b)
  have hc := Nat.coprime_of_squarefree_mul (h.symm ▸ hs : Squarefree (d.gcd b * (d / d.gcd b)))
  exact (congrArg (fun t : ℕ => t.divisors.card) h.symm).trans hc.card_divisors_mul

end SignCount

end Conjectures.MathEncyclopedia.TunnellConverseOdd
