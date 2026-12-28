import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossReverse
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossAverage

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The full pullback bijection, including the diagonal shell. The argument
works for every odd positive norm. No primality or coprimality condition
on the norm index is imposed.
-/

def grossHom (k : OrderKind) (i j : Fin (OrderKind.classNum k)) (m : ℕ) : Set Hurwitz :=
  {t | t.norm = (m : ℤ) ∧ k.inHom i j t = true}

noncomputable def grossH (k : OrderKind) (m : ℕ) (i j : Fin (OrderKind.classNum k)) :=
  (grossHom k i j m).ncard

lemma grossH_one (k : OrderKind) : grossH k 1 = OrderKind.H1 k := by
  funext i j
  rw [grossH,OrderKind.H1,← Set.ncard_coe_finset]
  congr 1
  ext t
  simp only [grossHom,Set.mem_ofPred_eq,Nat.cast_one,Finset.mem_coe,
    Finset.mem_filter,Hurwitz.mem_unitsFinset_iff]

lemma grossH_five (k : OrderKind) : grossH k 5 = OrderKind.H5 k := by
  funext i j
  rw [grossH,OrderKind.H5,← Set.ncard_coe_finset]
  congr 1
  ext t
  simp only [grossHom,Set.mem_ofPred_eq,Nat.cast_ofNat,Finset.mem_coe,
    Finset.mem_filter,Hurwitz.mem_norm5Finset_iff]

namespace GrossFrame

variable {k : OrderKind} {n : ℕ} [hn : Fact (IsTunnellN n)] (F : GrossFrame k n)
  (A B : GrossRep n) {m : ℕ}

def allPairs (m : ℕ) : Set (QuadRing n × QuadRing n) :=
  {v | ∃ a b : ℕ, a + kScale k * b = m * oddPart n ∧ v ∈ F.pairs A B a b}

lemma shell_pull_norm {t : Hurwitz} {x y : QuadRing n} {a b : ℕ}
    (h : F.Coords (F.pull A B t) x y)
    (hx : x ∈ grossShell (A.X B) a) (hy : y ∈ grossShell (F.Y A B) b) :
    t.norm = (m : ℤ) ↔ a + kScale k * b = m * oddPart n := by
  have hd : 0 < (oddPart n : ℤ) := Int.natCast_pos.mpr (oddPart_pos hn.out)
  have hA : 0 < (A.q : ℤ) := Int.natCast_pos.mpr A.pos
  have hB : 0 < (B.q : ℤ) := Int.natCast_pos.mpr B.pos
  have hpos := mul_pos (mul_pos hd F.w_pos) (mul_pos hA hB)
  have he : (a : ℤ) + (kScale k : ℤ) * b = t.norm * (oddPart n : ℤ) := by
    apply mul_left_cancel₀ hpos.ne'
    rw [← F.shell_norm_sum hx hy,h.norm,F.pull_norm,Nat.cast_mul]
    ring
  constructor
  · intro ht
    rw [ht] at he
    exact_mod_cast he
  · intro he'
    apply mul_right_cancel₀ hd.ne'
    rw [← he]
    exact_mod_cast he'

noncomputable def point (t : Hurwitz) (ht : k.inHom (F.idx A) (F.idx B) t = true) :
    QuadRing n × QuadRing n :=
  (F.pos ⟨_,F.pull_mem A B ht⟩,F.neg ⟨_,F.pull_mem A B ht⟩)

lemma point_coords (t : Hurwitz) (ht : k.inHom (F.idx A) (F.idx B) t = true) :
    F.Coords (F.pull A B t) (F.point A B t ht).1 (F.point A B t ht).2 :=
  F.coords ⟨_,F.pull_mem A B ht⟩

lemma point_mem {t : Hurwitz} (ht : t ∈ grossHom k (F.idx A) (F.idx B) m) :
    F.point A B t ht.2 ∈ F.allPairs A B m := by
  have h := F.point_coords A B t ht.2
  obtain ⟨hx,hy⟩ := F.coords_pull A B h
  obtain ⟨a,ha⟩ := gross_norm_dvd_of_mem hx
  obtain ⟨b,hb⟩ := gross_norm_dvd_of_mem hy
  have hsx : (F.point A B t ht.2).1 ∈ grossShell (A.X B) a := ⟨hx,ha⟩
  have hsy : (F.point A B t ht.2).2 ∈ grossShell (F.Y A B) b := ⟨hy,hb⟩
  exact ⟨a,b,(F.shell_pull_norm A B h hsx hsy).mp ht.1,⟨hsx,hsy⟩,_,h⟩

theorem hom_bijection (m : ℕ) :
    grossH k m (F.idx A) (F.idx B) = (F.allPairs A B m).ncard := by
  refine Set.ncard_congr (fun t ht => F.point A B t ht.2)
    (fun _ ht => F.point_mem A B ht) ?_ ?_
  · intro t u ht hu he
    have h := F.point_coords A B t ht.2
    rw [he] at h
    exact F.pull_injective A B (h.inj (F.point_coords A B u hu.2))
  · rintro ⟨x,y⟩ ⟨a,b,he,⟨hx,hy⟩,u,h⟩
    obtain ⟨t,ht,rfl⟩ := F.lattice_pull A B ⟨x,hx.1,y,hy.1,h⟩
    have htN : t.norm = (m : ℤ) := (F.shell_pull_norm A B h hx hy).mpr he
    obtain ⟨hx',hy'⟩ := h.unique (F.pull_mem A B ht)
    exact ⟨t,⟨htN,ht⟩,Prod.ext hx'.symm hy'.symm⟩

lemma allPairs_card (hm : Odd m) :
    ((F.allPairs A B m).ncard : ℤ) = F.totalPairs A B m := by
  classical
  let s := insert 0 (grossRange k (m * oddPart n))
  let T := fun b => (F.pairs_finite A B (m * oddPart n - kScale k * b) b).toFinset
  have he : F.allPairs A B m = (↑(s.biUnion T) : Set (QuadRing n × QuadRing n)) := by
    ext v
    rw [Finset.mem_coe,Finset.mem_biUnion]
    constructor
    · rintro ⟨a,b,hab,hv⟩
      have hka : 0 < a := by
        by_contra! ha
        have ha' : a = 0 := by omega
        rw [ha',zero_add] at hab
        have hk : Even (kScale k) := by cases k <;> decide
        exact Nat.not_even_iff_odd.mpr (hm.mul (oddPart_odd hn.out)) (hab ▸ hk.mul_right b)
      refine ⟨b,?_,?_⟩
      · rw [Finset.mem_insert,mem_grossRange]
        omega
      · apply Set.Finite.mem_toFinset _ |>.mpr
        rwa [show m * oddPart n - kScale k * b = a by omega]
    · rintro ⟨b,hb,hv⟩
      have hl : kScale k * b ≤ m * oddPart n := by
        rw [Finset.mem_insert,mem_grossRange] at hb
        rcases hb with rfl|hb
        · simp
        · exact hb.2.le
      exact ⟨_,b,Nat.sub_add_cancel hl,Set.Finite.mem_toFinset _ |>.mp hv⟩
  have hdis : (↑s : Set ℕ).PairwiseDisjoint T := by
    intro b _ c _ hbc
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hv' := (F.pairs_finite A B (m * oddPart n - kScale k * b) b).mem_toFinset.mp hv
    have hw' := (F.pairs_finite A B (m * oddPart n - kScale k * c) c).mem_toFinset.mp hw
    exact hbc (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr (F.Y_ne A B))) (hv'.1.2.2.symm.trans hw'.1.2.2))
  have hz : 0 ∉ grossRange k (m * oddPart n) := by simp [mem_grossRange]
  rw [he,Set.ncard_coe_finset,Finset.card_biUnion hdis,Finset.sum_insert hz]
  simp only [T, mul_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_sum,totalPairs,
    Set.ncard_eq_toFinset_card _ (F.pairs_finite A B _ _)]

theorem hom_eq_totalPairs (hm : Odd m) :
    (grossH k m (F.idx A) (F.idx B) : ℤ) = F.totalPairs A B m := by
  rw [F.hom_bijection,F.allPairs_card A B hm]

end GrossFrame

end Conjectures.MathEncyclopedia.TunnellConverseOdd
