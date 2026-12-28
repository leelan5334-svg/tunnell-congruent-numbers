import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossFourier
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossReindex

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A local cancellation identity for the Gross trace. The classes at the odd
ramified primes not dividing the second norm contribute identical terms.
-/

open scoped nonZeroDivisors

section CharacterLemmas

variable {n : ℕ} [hnFact : Fact (IsTunnellN n)]

lemma grossSgn_eq_jacobi (k : OrderKind) {e : ℕ} (he : Odd e) :
    grossSgn k e = jacobiSym (-(kScale k : ℤ)) e := by
  rw [grossSgn, kron_signedOdd_eq_jacobiSym he (kScale_pos k).ne',
    show -(kScale k : ℤ) = -1 * (kScale k : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one he]
  have h4 : e % 4 = 1 ∨ e % 4 = 3 := by rcases he with ⟨r,rfl⟩; omega
  rcases h4 with h|h <;> rw [← ZMod.natCast_mod, h] <;> simp

lemma grossScale_coprime (k : OrderKind) {e : ℕ} (he : Odd e) :
    (kScale k).Coprime e := by
  have hc := Nat.coprime_two_left.mpr he
  cases k
  · exact hc.pow_left 5
  · exact hc.pow_left 3
  · exact hc.pow_left 2
  · exact hc.pow_left 2

lemma gross_genus_mul {e f : ℕ} (hef : e * f ∣ oddPart n)
    (hc : e.Coprime f) (he : e ∣ oddPart n) (hf : f ∣ oddPart n) :
    genusChar n (e * f) hef = genusChar n e he * genusChar n f hf := by
  have h := genusChar_symmDiff_mul he hf
  simp only [hc.gcd_eq_one, one_pow, Nat.div_one] at h
  exact h hef

lemma gross_twist_coprime {e f t : ℕ} (hef : e * f ∣ oddPart n)
    (hc : e.Coprime f) (ht : 0 < t) (hcft : t.Coprime f) :
    rDivisor (quadDisc n) (signedOdd (e * f)) t =
      jacobiSym (t : ℤ) f * rDivisor (quadDisc n) (signedOdd e) t := by
  classical
  have he := (dvd_mul_right e f).trans hef
  have hf := (dvd_mul_left f e).trans hef
  rw [← sum_genusChar_ideals_eq_rDivisor hef ht,
    ← sum_genusChar_ideals_eq_rDivisor he ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hz : idealCountInClass C t = 0
  · simp [hz]
  obtain ⟨I, hIt, hI, hIC⟩ := Set.nonempty_of_ncard_ne_zero hz
  have hv : ((genusChar n f hf C : ℤˣ) : ℤ) = jacobiSym (t : ℤ) f := by
    rw [← hIC, genusChar_mk0_val, hIt, tildeChi_eq_kron_of_coprime ht.ne' hcft,
      kron_signedOdd_eq_jacobiSym (odd_of_dvd_oddPart hf) ht.ne']
  rw [gross_genus_mul hef hc he hf, MonoidHom.mul_apply, Units.val_mul, hv]
  ring

lemma grossKernel_mul_coprime {k : OrderKind} {a b e f : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : oddPart n ∣ a + kScale k * b) (hef : e * f ∣ oddPart n)
    (hc : e.Coprime f) (hbf : b.Coprime f) :
    grossKernel k n a b (e * f) = grossKernel k n a b e := by
  have he := (dvd_mul_right e f).trans hef
  have hf := (dvd_mul_left f e).trans hef
  have hfo := odd_of_dvd_oddPart hf
  have hsf := grossScale_coprime k hfo
  have hfk := hf.trans hd
  have haf : a.Coprime f := by
    refine Nat.coprime_of_dvd fun p hp hpa hpf => ?_
    have hpm := (Nat.dvd_add_right hpa).mp (hpf.trans hfk)
    have hg := Nat.dvd_gcd hpm hpf
    rw [(hsf.mul_left hbf).gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hmod : (a : ℤ) ≡ -(kScale k : ℤ) * (b : ℤ) [ZMOD (f : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hh : (f : ℤ) ∣ (a : ℤ) + (kScale k : ℤ) * b := by exact_mod_cast hfk
    convert dvd_neg.mpr hh using 1
    ring
  have heq : jacobiSym (a : ℤ) f = grossSgn k f * jacobiSym (b : ℤ) f := by
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, grossSgn_eq_jacobi k hfo]
  have hsg : grossSgn k f ^ 2 = 1 := by
    rw [grossSgn_eq_jacobi k hfo]
    exact jacobiSym_sq_eq_one_of_coprime (by simpa using hsf)
  have hsb : jacobiSym (b : ℤ) f ^ 2 = 1 :=
    jacobiSym_sq_eq_one_of_coprime (by simpa using hbf)
  rw [grossKernel, grossSgn_mul k (odd_of_dvd_oddPart he) hfo,
    gross_twist_coprime hef hc ha haf, gross_twist_coprime hef hc hb hbf, heq]
  calc
    _ = grossSgn k f ^ 2 * jacobiSym (b : ℤ) f ^ 2 * grossKernel k n a b e := by
      unfold grossKernel
      ring
    _ = _ := by rw [hsg, hsb, one_mul, one_mul]

end CharacterLemmas

/-- A product of coprime integers has a unique factorization of every divisor
into a divisor of each factor. -/
lemma gross_divisor_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (F : ℕ → ℤ) :
    ∑ d ∈ (a * b).divisors, F d =
      ∑ e ∈ a.divisors, ∑ f ∈ b.divisors, F (e * f) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨u,v⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, (mul_pos ha hb).ne'⟩
  · rintro ⟨u,v⟩ huv ⟨x,y⟩ hxy heq
    simp only [Finset.mem_product, Nat.mem_divisors] at huv hxy
    have huy : u.Coprime y := (hc.coprime_dvd_left huv.1.1).coprime_dvd_right hxy.2.1
    have hxv : x.Coprime v := (hc.coprime_dvd_left hxy.1.1).coprime_dvd_right huv.2.1
    have hu : u = x := Nat.dvd_antisymm
      (huy.dvd_of_dvd_mul_right ⟨v, heq.symm⟩)
      (hxv.dvd_of_dvd_mul_right ⟨y, heq⟩)
    subst x
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos huv.1.1 ha) heq)
  · intro d hd
    refine ⟨(d.gcd a,d.gcd b), ?_,
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (Nat.dvd_of_mem_divisors hd)⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d a,ha.ne'⟩,⟨Nat.gcd_dvd_right d b,hb.ne'⟩⟩

/-- Number of independent sign choices on the primes on which the two
norms do not vanish. -/
def activeSignCount (n b : ℕ) : ℕ :=
  (oddPart n / (oddPart n).gcd b).divisors.card

lemma activeSignCount_pos {n : ℕ} [hn : Fact (IsTunnellN n)] (b : ℕ) :
    0 < activeSignCount n b := by
  have hd := oddPart_pos hn.out
  have hg := Nat.gcd_pos_of_pos_left b hd
  have hp := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left (oddPart n) b)) hg
  exact Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩

/-- The raw class-pair count is exactly the trace weight times the number
of sign choices away from the common ramified divisors. -/
theorem gross_class_pairs_eq_active_mul_weight {k : OrderKind} {n : ℕ}
    [hn : Fact (IsTunnellN n)] (hm : OrderMatches k n)
    {a₀ : Fin (OrderKind.classNum k)} {α₀ : Hurwitz} (hα₀ : α₀ ∈ embSet k n a₀)
    (U : ClassGroup (QuadRing n)) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : oddPart n ∣ a + kScale k * b) :
    (cOrd k : ℤ) * grossClassPairs U (jClass hm hα₀) a b =
      (activeSignCount n b : ℤ) * grossWeight k n a b := by
  let d := oddPart n
  let g := d.gcd b
  let h := d / g
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left b (oddPart_pos hn.out)
  have hhp : 0 < h := Nat.div_pos
    (Nat.le_of_dvd (oddPart_pos hn.out) (Nat.gcd_dvd_left d b)) hgp
  have hgh : g * h = oddPart n := Nat.mul_div_cancel' (Nat.gcd_dvd_left d b)
  have hc : g.Coprime h := Nat.coprime_of_squarefree_mul
    (hgh.symm ▸ oddPart_squarefree hn.out : Squarefree (g * h))
  have hcb : h.Coprime b := Nat.coprime_div_gcd_of_squarefree (oddPart_squarefree hn.out) hb.ne'
  rw [gross_class_pairs_fourier hm hα₀ U ha hb]
  change ∑ e ∈ (oddPart n).divisors, grossKernel k n a b e =
    (h.divisors.card : ℤ) * ∑ e ∈ g.divisors, grossKernel k n a b e
  rw [← hgh, gross_divisor_product hgp hhp hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have heg := Nat.dvd_of_mem_divisors he
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfh := Nat.dvd_of_mem_divisors hf
  exact grossKernel_mul_coprime ha hb hd
    (hgh ▸ mul_dvd_mul heg hfh) ((hc.coprime_dvd_left heg).coprime_dvd_right hfh)
    (hcb.symm.coprime_dvd_right hfh)

end Conjectures.MathEncyclopedia.TunnellConverseOdd
