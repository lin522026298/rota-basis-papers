module
public import RotaSeries.P04.Final
public import RotaSeries.P04.Components

/-! # Rainbow bases for split matroids -/
@[expose] public section
namespace RotaSeries.P04.Cuts
open Finset
variable {α : Type*} [DecidableEq α] {m r : ℕ} {col : α → Fin m} {X Y H K J E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b c : α} {A : Cuts α r}

private lemma count_load (D : Fin m → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (hu : univ.biUnion D = E)
    (H : Finset α) : ∑ i, (D i ∩ H).card = (E ∩ H).card := by
  have h : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => D i ∩ H) :=
    fun i _ j _ hij => ((hd hij).mono_left inter_subset_left).mono_right inter_subset_left
  rw [← card_biUnion h,← hu]
  apply congrArg Finset.card
  ext x
  simp [exists_and_right]

lemma Best.slack (l : A.Best E col C) (hi : A.Bad (C i) H)
    (hrow : ∀ t, A.Good (E.filter (fun x => col x = t))) :
    ∃ j, (C j ∩ H).card < A.cap H := by
  let B := fun t => E.filter (fun x => col x = t)
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    exact disjoint_left.mpr (fun _ h h' => hij
      ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2))
  have hu : univ.biUnion B = E := by ext x;simp [B]
  have he := (count_load B hd hu H).trans (count_load C l.disj l.cover H).symm
  by_contra! h
  have ht : ∑ j, (B j ∩ H).card < ∑ j, (C j ∩ H).card :=
    sum_lt_sum (fun j _ => (hrow j H hi.mem).trans (h j))
      ⟨i,mem_univ _,lt_of_le_of_lt (hrow i H hi.mem) hi.high⟩
  exact ht.ne he

/-- In a blocked same-colour exchange, the forward and reverse
orientations would force the other r-1 entries of that colour into
the intersection of two incompatible tight cuts. -/
theorem Best.good (l : A.Best E col C)
    (hc : ∀ t, (E.filter (fun x => col x = t)).card = r)
    (hrow : ∀ t, A.Good (E.filter (fun x => col x = t))) (i) : A.Good (C i) := by
  apply good_of_not_bad
  rintro ⟨H,hi⟩
  obtain ⟨j,hs⟩ := l.slack hi hrow
  have hij : i ≠ j := by rintro rfl; have := hi.high; omega
  obtain ⟨a,c,hp,hac⟩ := l.same_colour hij hi hs
  obtain ⟨K,hk⟩ := l.blocked hij hi hp
  have hn : H ≠ K := by rintro rfl;exact (not_lt_of_ge hk.high) hs
  obtain ⟨D,ld,di,dj,_⟩ := (l.transfer hij hi hp.left hp.right hp.enter hp.leave hp.possible).2
  have nc := disjoint_left.mp (l.disj hij.symm) hp.right
  have na := disjoint_left.mp (l.disj hij) hp.left
  have hj' : A.Bad (D j) K := by rw [dj];exact hk.new_bad hp.right na
  have hs' : (D i ∩ K).card < A.cap K := by
    rw [di]
    have h₁ := hi.slack (l.size i) hk.mem hn
    have h₂ := sw_load K hp.left nc
    rw [ite_eq_left hk.enter,ite_eq_right hk.leave] at h₂
    omega
  have hp' : A.Candidate col (D j) (D i) K a c := by
    rw [di,dj]
    exact ⟨mem_insert_self _ _,mem_insert_self _ _,hk.enter,hk.leave,Or.inl hac⟩
  have hk' : A.Blocks (D i) H a c := by
    rw [di]
    have h₂ := sw_load H hp.left nc
    rw [ite_eq_left hp.enter,ite_eq_right hp.leave] at h₂
    have := hi.high
    exact ⟨hi.mem,by omega,hp.enter,hp.leave⟩
  let B := E.filter (fun x => col x = col c)
  have sub : B.erase c ⊆ H ∩ K := by
    intro d hd
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    obtain ⟨hdE,hcol⟩ := mem_filter.mp hd
    exact mem_inter.mpr ⟨Classical.byContradiction (fun h =>
      hne (l.unique_outsider hij hi hs hp hac hk hdE hcol.symm h)),
      Classical.byContradiction (fun h =>
        hne (ld.unique_outsider hij.symm hj' hs' hp' hac hk' hdE hcol.symm h))⟩
  have h₁ := card_le_card sub
  have h₂ : B.card = r := hc (col c)
  have h₃ := pred_card_le_card_erase (s:=B) (a:=c)
  have h₄ := A.link _ hi.mem _ hk.mem hn
  have h₅ := A.lt _ hi.mem
  have h₆ := A.lt _ hk.mem
  omega
end RotaSeries.P04.Cuts

namespace RotaSeries.P04
open Finset Matroid RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α] {m r : ℕ} {E : Finset α} {col : α → Fin m}

/-- An optimal rainbow layout has no violated split constraint. -/
theorem elementary_split (A : Cuts α r)
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (hrow : ∀ i, A.Good (E.filter (fun x => col x = i)))
    (init : ∃ C, Layout E col r C) :
    ∃ C, Layout E col r C ∧ ∀ i, A.Good (C i) := by
  classical
  let p := fun n => ∃ C, Layout E col r C ∧ A.total C = n
  obtain ⟨D,hd⟩ := init
  have h : ∃ n, p n := ⟨_,D,hd,rfl⟩
  obtain ⟨C,l,he⟩ := Nat.find_spec h
  have hl : A.Best E col C :=
    ⟨l,fun F hF => he.le.trans (Nat.find_min' h ⟨F,hF,rfl⟩)⟩
  exact ⟨C,l,hl.good hc hrow⟩

/-- Theorem 1.1, with split matroids expressed by their standard
component description on the union of the input bases. -/
theorem split_disjoint {M : Matroid α} [M.Finite] (hs : SplitStructure M)
    (he : M.E = (E : Set α)) (hr : rank M ≤ m) (col : α → Fin m)
    (hb : ∀ i, M.IsBase ((E.filter (fun x => col x = i) : Finset α) : Set α)) :
    ∃ C, Layout E col (rank M) C ∧ ∀ j, M.IsBase (C j : Set α) :=
  assemble_split (fun {_} _ {_} {_} A hc hrow init => elementary_split A hc hrow init)
    hs he hr col hb

#print axioms elementary_split
#print axioms split_disjoint
end RotaSeries.P04
