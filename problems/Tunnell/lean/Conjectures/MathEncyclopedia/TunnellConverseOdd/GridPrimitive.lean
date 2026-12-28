import Conjectures.MathEncyclopedia.TunnellConverseOdd.GridTerms

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The common factor of b and c divides the norm index whenever the
weight is nonzero. Taking it out multiplies the primitive weight by
the full discriminant character. In particular this handles p dividing D.
-/

namespace Farey

structure Block.Primitive (k : OrderKind) (n m : ℕ) (x : Block) : Prop extends x.Valid k n m where
  bc : x.b.Coprime x.c
  ce : x.c.Coprime x.e
  bq : x.b.Coprime (oddPart n / x.e)
  odd_b : Odd x.b

def scaleBlock (g : ℕ) (x : Block) : Block := ⟨x.e,x.a,g*x.b,g*x.c,x.f⟩

lemma scaleBlock_inj {g : ℕ} (hg : 0 < g) : Function.Injective (scaleBlock g) := by
  rintro ⟨e,a,b,c,f⟩ ⟨e',a',b',c',f'⟩ h
  simp only [scaleBlock,Block.mk.injEq] at h
  obtain ⟨rfl,rfl,hb,hc,rfl⟩ := h
  rw [Nat.eq_of_mul_eq_mul_left hg hb,Nat.eq_of_mul_eq_mul_left hg hc]

lemma scaleBlock_gcd {g : ℕ} {x : Block} (h : x.b.Coprime x.c) :
    (scaleBlock g x).b.gcd (scaleBlock g x).c = g := by
  simp only [scaleBlock,Nat.gcd_mul_left,h.gcd_eq_one,mul_one]

lemma scaleBlock_valid {k : OrderKind} {n m g : ℕ} {x : Block} (h : x.Valid k n (m/g))
    (hg : g ∈ m.divisors) : (scaleBlock g x).Valid k n m := by
  have hpos := Nat.pos_of_mem_divisors hg
  have hd := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  refine ⟨h.divisor,h.pa,Nat.mul_pos hpos h.pb,Nat.mul_pos hpos h.pc,h.pf,?_⟩
  simp only [scaleBlock]
  linear_combination g*h.eqn + (oddPart n/x.e)*hd

lemma jacobi_coprime_nat {a e : ℕ} (he : 0 < e) (h : jacobiSym (a:ℤ) e ≠ 0) : a.Coprime e := by
  by_contra hn
  exact h (jacobiSym.eq_zero_iff.mpr ⟨he.ne',by rwa [Int.gcd_natCast_natCast]⟩)

section

variable {k : OrderKind} {n m : ℕ} [hn : Fact (IsTunnellN n)] {x : Block}

lemma scaleBlock_weight (h : x.e ∣ oddPart n) (g : ℕ) :
    weight k n (scaleBlock g x) = discChar n g * weight k n x := by
  rw [discChar_factor h]
  simp only [weight,scaleBlock,Nat.cast_mul,jacobiSym.mul_left,twoChar_mul]
  ring

lemma Block.Valid.odd_b (h : x.Valid k n m) (hm : Odd m) : Odd x.b := by
  have ho := hm.mul (odd_of_dvd_oddPart (Nat.div_dvd_of_dvd h.divisor))
  rw [← h.eqn] at ho
  have hh := Nat.odd_iff.mp ho
  have hs : kScale k % 2 = 0 := by cases k <;> decide
  rw [Nat.add_mod,Nat.mul_mod (kScale k),hs,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at hh
  exact (Nat.odd_mul.mp (Nat.odd_iff.mpr hh)).2

lemma Block.Valid.coprime (h : x.Valid k n m) (hw : weight k n x ≠ 0) :
    x.c.Coprime x.e ∧ x.b.Coprime (oddPart n/x.e) := by
  have hc : jacobiSym x.c x.e ≠ 0 := by
    intro hh
    apply hw
    rw [weight,jacobiSym.mul_left,hh,mul_zero,zero_mul]
  have hb : jacobiSym x.b (oddPart n/x.e) ≠ 0 := by
    intro hh
    apply hw
    rw [weight,jacobiSym.mul_left (x.b:ℤ),hh,zero_mul,mul_zero,mul_zero]
  exact ⟨jacobi_coprime_nat (pos_of_dvd_oddPart h.divisor) hc,
    jacobi_coprime_nat (pos_of_dvd_oddPart (Nat.div_dvd_of_dvd h.divisor)) hb⟩

lemma Block.Valid.factor (h : x.Valid k n m) (hm : Odd m) (hw : weight k n x ≠ 0) :
    ∃ g ∈ m.divisors, ∃ y : Block, y.Primitive k n (m/g) ∧ scaleBlock g y = x := by
  obtain ⟨hce,hbq⟩ := h.coprime hw
  let g := Nat.gcd x.b x.c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ h.pb
  obtain ⟨hgb,hgc⟩ := Nat.gcd_dvd x.b x.c
  change g ∣ x.b at hgb
  change g ∣ x.c at hgc
  have hgm : g ∣ m := by
    apply (Nat.Coprime.of_dvd_left hgb hbq).dvd_of_dvd_mul_right
    rw [← h.eqn]
    exact dvd_add (dvd_mul_of_dvd_right hgb _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hgc _) _)
  let y : Block := ⟨x.e,x.a,x.b/g,x.c/g,x.f⟩
  have he : scaleBlock g y = x := by
    simp only [scaleBlock,y,Nat.mul_div_cancel' hgb,Nat.mul_div_cancel' hgc]
  have hby : 0 < x.b/g := Nat.div_pos (Nat.le_of_dvd h.pb hgb) hg
  have hcy : 0 < x.c/g := Nat.div_pos (Nat.le_of_dvd h.pc hgc) hg
  have hy : y.Valid k n (m/g) := by
    refine ⟨h.divisor,h.pa,hby,hcy,h.pf,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hg
    change g*(x.a*(x.b/g)+kScale k*(x.c/g*x.f)) = g*(m/g*(oddPart n/x.e))
    rw [mul_add,mul_left_comm g x.a,mul_left_comm g (kScale k),← mul_assoc g (x.c/g),
      ← mul_assoc g (m/g),Nat.mul_div_cancel' hgb,Nat.mul_div_cancel' hgc,Nat.mul_div_cancel' hgm]
    exact h.eqn
  refine ⟨g,Nat.mem_divisors.mpr ⟨hgm,hm.pos.ne'⟩,y,?_,he⟩
  exact ⟨hy,Nat.coprime_div_gcd_div_gcd hg,
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hgc) hce,
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hgb) hbq,
    hy.odd_b (Odd.of_dvd_nat hm (Nat.div_dvd_of_dvd hgm))⟩

end
end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
