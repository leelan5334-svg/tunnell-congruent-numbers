import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscKron

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
For an odd prime in the discriminant, lift a nonsquare at that prime
and the identity at the other factors. This one multiplier handles both
the ramified Hecke term and cancellation of boundary values.
-/

section

variable {n : ℕ} [hn : Fact (IsTunnellN n)]

theorem discChar_nonsquare {p : ℕ} (hp : p.Prime) (hd : p ∣ oddPart n) :
    ∃ u : ℤ, discChar n u = -1 ∧ 8 ∣ u-1 ∧ (quadDisc n : ℤ) ∣ (p:ℤ)*(u-1) := by
  let q := oddPart n / p
  have ho := odd_of_dvd_oddPart hd
  have h2 : p ≠ 2 := by obtain ⟨s,hs⟩ := ho; omega
  have hpq : p.Coprime q := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have hsq : p*p ∣ oddPart n := by
      calc
        p*p ∣ p*q := mul_dvd_mul_left _ h
        _ = oddPart n := Nat.mul_div_cancel' hd
    exact hp.not_isUnit (oddPart_squarefree hn.out p hsq)
  have h8 : p.Coprime 8 := (Nat.coprime_two_right.mpr ho).pow_right 3
  let : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨u,hu,hu'⟩ := Nat.chineseRemainder (h8.mul_right hpq) a.val 1
  have hpu : (u:ℤ) ≡ (a.val:ℤ) [ZMOD (p:ℤ)] := by exact_mod_cast hu
  have hqu : (u:ℤ) ≡ 1 [ZMOD (q:ℤ)] := by
    exact_mod_cast hu'.of_dvd (dvd_mul_left q 8)
  have h8u : (u:ℤ) ≡ 1 [ZMOD 8] := by
    exact_mod_cast hu'.of_dvd (dvd_mul_right 8 q)
  have htwo : twoChar n u = 1 :=
    (twoChar_congr (h8u.of_dvd (by exact_mod_cast twoPart_dvd_eight n))).trans (twoChar_one n)
  have hjp : jacobiSym (u:ℤ) p = -1 := by
    rw [jacobiSym.mod_left' hpu,← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff]
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using ha
  have hjq : jacobiSym (u:ℤ) q = 1 := by
    rw [jacobiSym.mod_left' hqu,jacobiSym.one_left]
  refine ⟨u,?_,Int.modEq_iff_dvd.mp h8u.symm,?_⟩
  · rw [discChar_factor hd,htwo,hjp,hjq,one_mul,mul_one]
  · have hq : ((8*q:ℕ):ℤ) ∣ (u:ℤ)-1 :=
      Int.modEq_iff_dvd.mp (by exact_mod_cast hu'.symm)
    have hD : quadDisc n ∣ p*(8*q) := by
      rw [quadDisc_eq_twoPart_mul hn.out,mul_left_comm p 8,
        show p*q = oddPart n from Nat.mul_div_cancel' hd]
      exact mul_dvd_mul_right (twoPart_dvd_eight n) _
    exact dvd_trans (by exact_mod_cast hD) (mul_dvd_mul_left (p:ℤ) hq)

lemma odd_prime_dvd_oddPart {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ quadDisc n) :
    p ∣ oddPart n := by
  rw [quadDisc_eq_twoPart_mul hn.out] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · have hh : p.Coprime 8 := (Nat.coprime_two_right.mpr ho).pow_right 3
    exact False.elim ((hp.coprime_iff_not_dvd.mp hh) (h.trans (twoPart_dvd_eight n)))
  exact h

lemma discChar_ramified {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : p ∣ quadDisc n) :
    ∃ u : ℤ, discChar n u = -1 ∧ (quadDisc n : ℤ) ∣ (p:ℤ)*(u-1) := by
  obtain ⟨u,hu,_,hv⟩ := discChar_nonsquare hp (odd_prime_dvd_oddPart hp ho h)
  exact ⟨u,hu,hv⟩

lemma discChar_boundary_multiplier (h : n ≠ 1) :
    ∃ u : ℤ, discChar n u = -1 ∧ 4 ∣ u-1 := by
  by_cases hd : oddPart n = 1
  · have hn₂ : n = 2 := by
      have ho := hn.out.2
      unfold oddPart at hd
      split_ifs at hd <;> omega
    subst n
    refine ⟨5,?_,by decide⟩
    rw [discChar,hd,jacobiSym.one_right,mul_one]
    decide
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  obtain ⟨u,hu,h8,_⟩ := discChar_nonsquare hp hpd
  exact ⟨u,hu,by omega⟩

end

end Conjectures.MathEncyclopedia.TunnellConverseOdd
