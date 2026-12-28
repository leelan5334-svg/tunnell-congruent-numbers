import Mathlib

/- Each nonzero coordinate can be exchanged with its negative. After
   counting signs in the first two coordinates, only the solutions with
   last coordinate zero can affect the residue modulo eight. -/

namespace TunnellPrime

theorem split_sign {α : Type*} {S : Set α} (hs : S.Finite)
    (f : α → ℤ) (i : α → α) (hi : Function.Involutive i)
    (hm : Set.MapsTo i S S) (hf : ∀ a, f (i a) = -f a) :
    S.ncard = 2 * {a | a ∈ S ∧ 0 < f a}.ncard + {a | a ∈ S ∧ f a = 0}.ncard := by
  let P := {a | a ∈ S ∧ 0 < f a}
  let N := {a | a ∈ S ∧ f a < 0}
  let Z := {a | a ∈ S ∧ f a = 0}
  have hp : P.Finite := hs.subset fun _ h => h.1
  have hn : N.Finite := hs.subset fun _ h => h.1
  have hz : Z.Finite := hs.subset fun _ h => h.1
  have hpn : Disjoint P N := Set.disjoint_left.mpr fun _ h k => (not_lt_of_ge h.2.le) k.2
  have hdz : Disjoint (P ∪ N) Z := by
    apply Set.disjoint_left.mpr
    rintro a (ha | ha) hb
    · exact ha.2.ne hb.2.symm
    · exact ha.2.ne hb.2
  have hu : (P ∪ N) ∪ Z = S := by
    ext a
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro ha
      rcases lt_trichotomy (f a) 0 with h | h | h
      · exact .inl (.inr ⟨ha,h⟩)
      · exact .inr ⟨ha,h⟩
      · exact .inl (.inl ⟨ha,h⟩)
  have hcard : P.ncard = N.ncard := by
    refine Set.ncard_congr (fun a _ => i a) ?_ (fun _ _ _ _ h => hi.injective h) ?_
    · exact fun a h => ⟨hm h.1, by rw [hf]; exact neg_lt_zero.mpr h.2⟩
    · exact fun a h => ⟨i a, ⟨hm h.1, by rw [hf]; exact neg_pos.mpr h.2⟩,hi a⟩
  have h := Set.ncard_union_eq hdz (hp.union hn) hz
  rw [hu,Set.ncard_union_eq hpn hp hn,← hcard,← two_mul] at h
  exact h

theorem double_sign {α : Type*} {S : Set α} (hs : S.Finite)
    (f : α → ℤ) (i : α → α) (hi : Function.Involutive i)
    (hm : Set.MapsTo i S S) (hf : ∀ a, f (i a) = -f a) (h0 : ∀ a ∈ S, f a ≠ 0) :
    S.ncard = 2 * {a | a ∈ S ∧ 0 < f a}.ncard := by
  have hz : {a | a ∈ S ∧ f a = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun a h => h0 a h.1 h.2
  simpa only [hz,Set.ncard_empty,add_zero] using split_sign hs f i hi hm hf

def reps (p d t : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {q | (p : ℤ) = (d : ℤ)*q.1^2 + q.2.1^2 + (t : ℤ)*q.2.2^2}

theorem reps_finite (p : ℕ) {d t : ℕ} (hd : 0 < d) (ht : 0 < t) :
    (reps p d t).Finite := by
  let I := Set.Icc (-(p:ℤ)) (p:ℤ)
  have hI : I.Finite := Set.finite_Icc _ _
  have hbound (a : ℤ) (h : a^2 ≤ (p:ℤ)) : a ∈ I := by
    change -(p:ℤ) ≤ a ∧ a ≤ p
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have : a ≤ -1 := by omega
      constructor <;> nlinarith
    · subst a; omega
    · have : 1 ≤ a := by omega
      constructor <;> nlinarith
  refine (hI.prod (hI.prod hI)).subset ?_
  rintro ⟨x,y,z⟩ h
  change (p:ℤ) = (d:ℤ)*x^2 + y^2 + (t:ℤ)*z^2 at h
  have hx := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ d by omega) (sq_nonneg x)
  have hz := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ t by omega) (sq_nonneg z)
  exact ⟨hbound x (by nlinarith [sq_nonneg z,sq_nonneg y]),
         hbound y (by nlinarith [sq_nonneg x,sq_nonneg z]),
         hbound z (by nlinarith [sq_nonneg x,sq_nonneg y])⟩

theorem count_mod_eight {p d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (hnz : ∀ q ∈ reps p d t, q.1 ≠ 0 ∧ q.2.1 ≠ 0)
    (hb : ∃! r : ℤ × ℤ, 0 < r.1 ∧ 0 < r.2 ∧ (p:ℤ) = (d:ℤ)*r.1^2 + r.2^2) :
    (reps p d t).ncard % 8 = 4 := by
  let X := {q | q ∈ reps p d t ∧ 0 < q.1}
  let Y := {q : ℤ × ℤ × ℤ | q ∈ X ∧ 0 < q.2.1}
  have hs := reps_finite p hd ht
  have hx : X.Finite := hs.subset fun _ h => h.1
  have hy : Y.Finite := hx.subset fun _ h => h.1
  have ex : (reps p d t).ncard = 2 * X.ncard := by
    refine double_sign hs Prod.fst (fun q => (-q.1,q.2)) ?_ ?_ (fun _ => rfl)
      (fun q h => (hnz q h).1)
    · intro q; simp
    · intro q h; simpa only [reps,Set.mem_ofPred_eq,neg_sq] using h
  have ey : X.ncard = 2 * Y.ncard := by
    refine double_sign hx (fun q => q.2.1) (fun q => (q.1,-q.2.1,q.2.2)) ?_ ?_
      (fun _ => rfl) (fun q h => (hnz q h.1).2)
    · intro q; simp
    · intro q h; simpa only [X,reps,Set.mem_ofPred_eq,neg_sq] using h
  have ez := split_sign hy (fun q => q.2.2) (fun q => (q.1,q.2.1,-q.2.2))
    (by intro q; simp) (by intro q h; simpa only [X,Y,reps,Set.mem_ofPred_eq,neg_sq] using h)
    (fun _ => rfl)
  obtain ⟨⟨x,y⟩,hxy,huniq⟩ := hb
  have hz : {q | q ∈ Y ∧ q.2.2 = 0} = {(x,y,(0:ℤ))} := by
    ext ⟨u,v,w⟩
    simp only [Y,X,reps,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨he,hu⟩,hv⟩,rfl⟩
      have huv : (u,v) = (x,y) := huniq (u,v) ⟨hu,hv,by simpa using he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj huv
      rfl
    · rintro h
      obtain ⟨rfl,h'⟩ := Prod.mk.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      exact ⟨⟨⟨by simpa using hxy.2.2,hxy.1⟩,hxy.2.1⟩,rfl⟩
  rw [hz,Set.ncard_singleton] at ez
  rw [ex,ey,ez]
  omega

end TunnellPrime

#print axioms TunnellPrime.count_mod_eight
