import standalone.PrimeCounts
import standalone.ThreePrime
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralCriterion

/- Return the arithmetic obstructions to the exact representation
   sets in the questions. Central nonvanishing follows without BSD. -/

namespace TunnellPrime
open Conjectures.MathEncyclopedia.TunnellConverseOdd

private theorem odd_set (p t : ℕ) : tunnellOddSet p (t:ℤ) = reps p 2 t := by
  ext ⟨x,y,z⟩
  simp [tunnellOddSet,reps]

private theorem even_set (p t : ℕ) : tunnellEvenSet (2*p) (2*(t:ℤ)) = reps p 4 t := by
  ext ⟨x,y,z⟩
  change (((2*p : ℕ) : ℤ) = 8*x^2 + 2*y^2 + 2*(t:ℤ)*z^2) ↔
    ((p:ℤ) = ((4:ℕ):ℤ)*x^2 + y^2 + (t:ℤ)*z^2)
  push_cast
  constructor <;> intro h <;> linarith

theorem odd_prime_counts {p : ℕ} (hp : p.Prime) (h : p % 8 = 3) :
    (tunnellOddSet p 32).ncard % 8 = 4 ∧ (tunnellOddSet p 8).ncard % 8 = 4 := by
  have e := odd_set p 32
  have f := odd_set p 8
  norm_num at e f
  rw [e,f]
  exact ⟨prime_count hp (.inl ⟨rfl,h⟩) (by decide) (by decide),
         prime_count hp (.inl ⟨rfl,h⟩) (by decide) (by decide)⟩

theorem even_prime_counts {p : ℕ} (hp : p.Prime) (h : p % 8 = 5) :
    (tunnellEvenSet (2*p) 64).ncard % 8 = 4 ∧
    (tunnellEvenSet (2*p) 16).ncard % 8 = 4 := by
  have e := even_set p 32
  have f := even_set p 8
  norm_num at e f
  rw [e,f]
  exact ⟨prime_count hp (.inr ⟨rfl,h⟩) (by decide) (by decide),
         prime_count hp (.inr ⟨rfl,h⟩) (by decide) (by decide)⟩

theorem triple_prime_counts {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hr : p % 8 = 3) :
    2 * (tunnellOddSet (3*p) 32).ncard ≠ (tunnellOddSet (3*p) 8).ncard := by
  have e := odd_set (3*p) 32
  have f := odd_set (3*p) 8
  norm_num at e f
  rw [e,f]
  exact three_prime_mismatch hp h3 hr

def Obstruction (n : ℕ) : Prop :=
  (n.Prime ∧ n % 8 = 3) ∨ (∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ n = 2*p) ∨
  ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p % 8 = 3 ∧ n = 3*p

theorem obstruction_data {n : ℕ} (h : Obstruction n) :
    Squarefree n ∧ ¬ TunnellCounts n ∧ ¬ HasCentralZero n := by
  suffices Squarefree n ∧ ¬ TunnellCounts n from
    ⟨this.1,this.2,fun hz => this.2 (counts_of_centralZero this.1 hz)⟩
  rcases h with ⟨hp,hr⟩ | ⟨p,hp,hr,rfl⟩ | ⟨p,hp,h3,hr,rfl⟩
  · obtain ⟨ha,hb⟩ := odd_prime_counts hp hr
    refine ⟨hp.squarefree,?_⟩
    rw [tunnellCounts_odd (Nat.odd_iff.mpr (by omega))]
    omega
  · obtain ⟨ha,hb⟩ := even_prime_counts hp hr
    have hodd : Odd p := Nat.odd_iff.mpr (by omega)
    refine ⟨Nat.squarefree_mul_iff.mpr
      ⟨Nat.coprime_two_left.mpr hodd,Nat.prime_two.squarefree,hp.squarefree⟩,?_⟩
    rw [tunnellCounts_even (by exact even_two_mul p)]
    omega

  · have hcop := (Nat.coprime_primes Nat.prime_three hp).mpr (show 3 ≠ p by omega)
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop,Nat.prime_three.squarefree,hp.squarefree⟩,?_⟩
    rw [tunnellCounts_odd (Nat.odd_iff.mpr (by omega))]
    exact triple_prime_counts hp h3 hr

theorem unbounded_obstruction (B r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    ∃ n : ℕ, B < n ∧ n % 8 = r ∧ Obstruction n ∧ Squarefree n ∧
      ¬ TunnellCounts n ∧ ¬ HasCentralZero n := by
  rcases hr with rfl | rfl | rfl
  · obtain ⟨p,hb,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B+3)
      (by decide : 8 ≠ 0) (by decide : Nat.Coprime 3 8)
    have h3 : p % 8 = 3 := hmod
    have h : Obstruction (3*p) := .inr (.inr ⟨p,hp,by omega,h3,rfl⟩)
    exact ⟨3*p,by omega,by omega,h,obstruction_data h⟩
  · obtain ⟨p,hb,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B
      (by decide : 8 ≠ 0) (by decide : Nat.Coprime 5 8)
    have h5 : p % 8 = 5 := hmod
    have h : Obstruction (2*p) := .inr (.inl ⟨p,hp,h5,rfl⟩)
    exact ⟨2*p,by omega,by omega,h,obstruction_data h⟩
  · obtain ⟨p,hb,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B
      (by decide : 8 ≠ 0) (by decide : Nat.Coprime 3 8)
    have h3 : p % 8 = 3 := hmod
    have h : Obstruction p := .inl ⟨hp,h3⟩
    exact ⟨p,hb,h3,h,obstruction_data h⟩

end TunnellPrime

#print axioms TunnellPrime.odd_prime_counts
#print axioms TunnellPrime.even_prime_counts
#print axioms TunnellPrime.triple_prime_counts
#print axioms TunnellPrime.obstruction_data
#print axioms TunnellPrime.unbounded_obstruction
