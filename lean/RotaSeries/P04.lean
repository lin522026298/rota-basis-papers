module
public import RotaSeries.P04.Parallel
public import RotaSeries.P03

/-! Paper 04. The overlap and blocker estimates in the split-matroid proof,
and an exact disjoint paving case via common colouring. -/
@[expose] public section
namespace RotaSeries.P04
open Finset RotaSeries.Common RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α]

/-- The shared upper bound on the intersections of a column with
two different rank constraints. -/
theorem overlap (S H K : Finset α) :
    (S ∩ H).card + (S ∩ K).card =
      (S ∩ (H ∪ K)).card + (S ∩ (H ∩ K)).card := by
  rw [← card_union_add_card_inter]
  congr 2 <;> ext x <;> simp only [mem_inter,mem_union] <;> tauto

theorem unique_violation {S H K : Finset α} {r s t : ℕ}
    (hr : S.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (h : s < (S ∩ H).card) : (S ∩ K).card < t := by
  have e := overlap S H K
  have b : (S ∩ (H ∪ K)).card ≤ S.card := card_le_card inter_subset_left
  have c : (S ∩ (H ∩ K)).card ≤ (H ∩ K).card := card_le_card inter_subset_right
  omega

theorem double_tight {S H K : Finset α} {r s t : ℕ}
    (hr : S.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (hs : (S ∩ H).card = s) (ht : (S ∩ K).card = t) :
    H ∩ K ⊆ S ∧ S ⊆ H ∪ K := by
  have e := overlap S H K
  have b : (S ∩ (H ∪ K)).card ≤ S.card := card_le_card inter_subset_left
  have c : (S ∩ (H ∩ K)).card ≤ (H ∩ K).card := card_le_card inter_subset_right
  have a : S ∩ (H ∩ K) = H ∩ K :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have d : S ∩ (H ∪ K) = S :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  exact ⟨inter_eq_right.mp a, inter_eq_left.mp d⟩

private lemma count_gap {A T B : Finset α}
    (ha : A ⊆ T) (hb : B ⊆ T) (hd : Disjoint A B) :
    A.card+B.card ≤ T.card := by
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset ha hb)

/-- Two charges for the same blocker. A counts incoming labels common
to both constraints, and B counts outgoing labels missing both. -/
theorem blocker_charges {Y H K A B : Finset α} {r s t d : ℕ}
    (hr : Y.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (hy : (Y ∩ H).card+d = s) (hk : t ≤ (Y ∩ K).card)
    (ha : A ⊆ (H ∩ K) \ Y) (hb : B ⊆ Y \ (H ∪ K)) :
    A.card + B.card ≤ d := by
  have h₁ : (Y ∩ (H ∪ K)).card + B.card ≤ Y.card :=
    count_gap inter_subset_left (hb.trans sdiff_subset)
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb h')).2 (mem_inter.mp h).2)
  have h₂ : (Y ∩ (H ∩ K)).card + A.card ≤ (H ∩ K).card :=
    count_gap inter_subset_right (ha.trans sdiff_subset)
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ha h')).2 (mem_inter.mp h).1)
  have e := overlap Y H K
  omega

/-- For pairs with distinct left and right labels the two charges are equal. -/
theorem blocker_bound {Y H K : Finset α} {r s t d : ℕ}
    (hr : Y.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (hy : (Y ∩ H).card+d = s) (hk : t ≤ (Y ∩ K).card)
    {ι : Type*} (I : Finset ι) (a b : ι → α)
    (ia : Set.InjOn a I) (ib : Set.InjOn b I)
    (ha : ∀ i ∈ I, a i ∈ (H ∩ K) \ Y)
    (hb : ∀ i ∈ I, b i ∈ Y \ (H ∪ K)) :
    I.card ≤ d/2 := by
  have h := blocker_charges hr hc hy hk (image_subset_iff.mpr ha) (image_subset_iff.mpr hb)
  rw [card_image_of_injOn ia,card_image_of_injOn ib] at h
  omega

/-- When the occurrence matroid is itself paving, the common colouring
theorem gives a complete rainbow decomposition for every m ≥ max(3,r).
A colour class has at most m elements. Its independence is unnecessary. -/
theorem paving_partition (M : Matroid α) [M.Finite] (E : Finset α)
    (hE : M.E = (E : Set α)) (hp : P03.IsPaving M)
    {m : ℕ} (hm : 3 ≤ m) (col : α → Fin m)
    (cnt : ∀ i, (E.filter (fun e => col e = i)).card ≤ m)
    (size : E.card = rank M * m)
    (pack : ∃ B : Fin m → Finset α, (∀ i, M.Indep (B i : Set α)) ∧
      univ.biUnion B = E) :
    ∃ C : Fin m → Finset α, (∀ j, M.IsBase (C j : Set α)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = E ∧
      (∀ i j, ((C j).filter fun e => col e = i).card ≤ 1) := by
  classical
  let N := partitionMatroid E col (fun _ => 1)
  have hn : ∃ B : Fin m → Finset α, (∀ j, N.Indep (B j : Set α)) ∧ univ.biUnion B = E := by
    have emb : ∀ i, Nonempty (↥(E.filter fun e => col e = i) ↪ Fin m) := by
      intro i
      apply Function.Embedding.nonempty_of_card_le
      simpa using cnt i
    let e := fun i => Classical.choice (emb i)
    let f : α → Fin m := fun x =>
      if h : x ∈ E then e (col x) ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩ else ⟨0,by omega⟩
    refine ⟨fun j => E.filter fun x => f x = j,?_,?_⟩
    · intro j
      rw [show N = partitionMatroid E col (fun _ => 1) from rfl,
          partitionMatroid_indep_finset_iff]
      refine ⟨filter_subset _ _,?_⟩
      intro i
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx',hxi⟩ := mem_filter.mp hx
      obtain ⟨hy',hyi⟩ := mem_filter.mp hy
      obtain ⟨hxE,hfx⟩ := mem_filter.mp hx'
      obtain ⟨hyE,hfy⟩ := mem_filter.mp hy'
      have formula : ∀ a, ∀ ha : a ∈ E, ∀ i', ∀ hi : col a = i',
          f a = e i' ⟨a,mem_filter.mpr ⟨ha,hi⟩⟩ := by
        intro a ha i' hi
        subst i'
        simp only [f,dite_eq_left ha]
      have eq := hfx.trans hfy.symm
      rw [formula x hxE i hxi, formula y hyE i hyi] at eq
      exact congrArg Subtype.val ((e i).injective eq)
    · ext x; simp
  obtain ⟨C,hC,hd,hU,hs⟩ := P03.thm_main (M:=M) (N:=N) E hE rfl hp hm pack hn
  refine ⟨C,?_,hd,hU,fun i j =>
    ((partitionMatroid_indep_finset_iff E col (fun _ => 1) _).mp (hC j).2).2 i⟩
  intro j
  refine (isBase_iff_indep_ncard (C j).finite_toSet).mpr ⟨(hC j).1,?_⟩
  rw [Set.ncard_coe_finset]
  have hpos : 0 < m := by omega
  have h := hs j
  rw [size,Nat.mul_div_cancel _ hpos,Nat.add_sub_assoc (by omega : 1 ≤ m),
    Nat.mul_comm (rank M) m,Nat.mul_add_div hpos,Nat.div_eq_of_lt (by omega : m-1<m)] at h
  omega

end RotaSeries.P04

