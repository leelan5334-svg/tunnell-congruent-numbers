import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscKron
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossTrace

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Expansion of the off-diagonal term into five positive integer indices.
No primitivity restriction has been imposed at this stage.
-/

namespace Farey

structure Block where
  e : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  f : ℕ
  deriving DecidableEq

structure Block.Valid (k : OrderKind) (n m : ℕ) (x : Block) : Prop where
  divisor : x.e ∣ oddPart n
  pa : 0 < x.a
  pb : 0 < x.b
  pc : 0 < x.c
  pf : 0 < x.f
  eqn : x.a*x.b + kScale k*(x.c*x.f) = m*(oddPart n / x.e)

def weight (k : OrderKind) (n : ℕ) (x : Block) : ℤ :=
  jacobiSym (-(kScale k:ℤ) * x.a * x.c) x.e *
    (twoChar n (x.b*x.f) * jacobiSym ((x.b:ℤ)*x.f) (oddPart n / x.e))

abbrev RawBlock := Σ _e : ℕ, Σ _z : ℕ, (ℕ × ℕ) × (ℕ × ℕ)

def rawRange (k : OrderKind) (n m : ℕ) : Finset RawBlock :=
  (oddPart n).divisors.sigma fun e =>
    (grossRange k (m*(oddPart n/e))).sigma fun z =>
      (m*(oddPart n/e)-kScale k*z).divisorsAntidiagonal ×ˢ z.divisorsAntidiagonal

def unpack (x : RawBlock) : Block :=
  ⟨x.1,x.2.2.1.1,x.2.2.1.2,x.2.2.2.1,x.2.2.2.2⟩

def pack (x : Block) : RawBlock :=
  ⟨x.e,x.c*x.f,(x.a,x.b),(x.c,x.f)⟩

def blocks (k : OrderKind) (n m : ℕ) := (rawRange k n m).image unpack

lemma raw_spec {k : OrderKind} {n m e z a b c f : ℕ} :
    (⟨e,z,(a,b),(c,f)⟩ : RawBlock) ∈ rawRange k n m ↔
      (e ∣ oddPart n ∧ oddPart n ≠ 0) ∧ (0 < z ∧ kScale k*z < m*(oddPart n/e)) ∧
      (a*b = m*(oddPart n/e)-kScale k*z ∧ m*(oddPart n/e)-kScale k*z ≠ 0) ∧
      (c*f = z ∧ z ≠ 0) := by
  simp only [rawRange,Finset.mem_sigma,Finset.mem_product,mem_grossRange,
    Nat.mem_divisors,Nat.mem_divisorsAntidiagonal]

lemma pack_unpack {k : OrderKind} {n m : ℕ} {x : RawBlock} (hx : x ∈ rawRange k n m) :
    pack (unpack x) = x := by
  obtain ⟨e,z,⟨a,b⟩,⟨c,f⟩⟩ := x
  have he := (raw_spec.mp hx).2.2.2.1
  subst z
  rfl

lemma unpack_inj (k : OrderKind) (n m : ℕ) : Set.InjOn unpack ↑(rawRange k n m) := by
  intro x hx y hy h
  exact (pack_unpack hx).symm.trans ((congrArg pack h).trans (pack_unpack hy))

lemma mem_blocks {k : OrderKind} {n m : ℕ} [hn : Fact (IsTunnellN n)] {x : Block} :
    x ∈ blocks k n m ↔ x.Valid k n m := by
  rw [blocks,Finset.mem_image]
  constructor
  · rintro ⟨⟨e,z,⟨a,b⟩,⟨c,f⟩⟩,h,rfl⟩
    obtain ⟨⟨hd,_⟩,⟨hz,hz'⟩,⟨hab,h₁⟩,⟨hcf,h₂⟩⟩ := raw_spec.mp h
    have ha : a*b ≠ 0 := by omega
    have hc : c*f ≠ 0 := by omega
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨hc,hf⟩ := mul_ne_zero_iff.mp hc
    refine ⟨hd,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,Nat.pos_of_ne_zero hc,
      Nat.pos_of_ne_zero hf,?_⟩
    change a*b + kScale k*(c*f) = m*(oddPart n/e)
    rw [hcf]
    omega
  · intro h
    refine ⟨pack x,?_,rfl⟩
    rw [pack,raw_spec]
    have he := h.eqn
    have hab := Nat.mul_pos h.pa h.pb
    have hcf := Nat.mul_pos h.pc h.pf
    exact ⟨⟨h.divisor,(oddPart_pos hn.out).ne'⟩,⟨hcf,by omega⟩,⟨by omega,by omega⟩,
      ⟨rfl,hcf.ne'⟩⟩

lemma rDivisor_pairs (n e z : ℕ) :
    rDivisor (quadDisc n) (signedOdd e) z =
      ∑ x ∈ z.divisorsAntidiagonal,
        kron (signedOdd e) x.1 * kron (-(quadDisc n:ℤ) / signedOdd e) x.2 :=
  (Nat.sum_divisorsAntidiagonal (fun a b =>
    kron (signedOdd e) a * kron (-(quadDisc n:ℤ) / signedOdd e) b)).symm

lemma weight_eq {n : ℕ} [Fact (IsTunnellN n)] (k : OrderKind) {e : ℕ} (he : e ∣ oddPart n)
    {a b c f : ℕ} (hab : a*b ≠ 0) (hcf : c*f ≠ 0) :
    weight k n ⟨e,a,b,c,f⟩ =
      grossSgn k e * (kron (signedOdd e) a * kron (-(quadDisc n:ℤ)/signedOdd e) b *
        (kron (signedOdd e) c * kron (-(quadDisc n:ℤ)/signedOdd e) f)) := by
  have ho := odd_of_dvd_oddPart he
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨hc,hf⟩ := mul_ne_zero_iff.mp hcf
  simp only [weight,grossSgn_eq_jacobi k ho,kron_signedOdd_eq_jacobiSym ho ha,
    kron_signedOdd_eq_jacobiSym ho hc,kron_cofactor he hb,kron_cofactor he hf,
    jacobiSym.mul_left,twoChar_mul]
  ring

theorem offDiagonal_blocks (k : OrderKind) (n m : ℕ) [Fact (IsTunnellN n)] :
    grossOffDiagonal k n m = ∑ x ∈ blocks k n m, weight k n x := by
  rw [blocks,Finset.sum_image (unpack_inj k n m),rawRange,Finset.sum_sigma,grossOffDiagonal]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [grossConvolution,Finset.mul_sum,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [rDivisor_pairs,rDivisor_pairs,Finset.sum_mul_sum,Finset.mul_sum]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u h₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v h₂ => ?_
  have ha := Nat.mem_divisorsAntidiagonal.mp h₁
  have hc := Nat.mem_divisorsAntidiagonal.mp h₂
  exact (weight_eq k (Nat.dvd_of_mem_divisors he) (by rw [ha.1]; exact ha.2)
    (by rw [hc.1]; exact hc.2)).symm

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
