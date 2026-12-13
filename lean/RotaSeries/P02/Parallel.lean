module
public import RotaSeries.P02.Assemble
public import Mathlib.Combinatorics.Matroid.Loop

/-!
# Parallel classes and labelled rows

We index the parallel classes met by the input by their rank-one flats.
Occurrences in different rows remain distinct. Only the intermediate
array uses common representatives; we put each entry back in its own
row using the unique original element with that representative.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset Tripartite
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
universe u

variable {β : Type u} [DecidableEq β] {M : Matroid β} [M.Finite] {n : ℕ}
    {B : Fin n → Finset β} {X Y : Finset β} {x y : β}

noncomputable def line (M : Matroid β) (x : β) : Set β := M.closure {x}

/-- On the rows, equality of the class keys means literal equality
or a two-element circuit. In particular it never identifies two
distinct members of one base. -/
lemma line_iff {i j : Fin n} (hb : ∀ i, M.IsBase (B i : Set β))
    (hx : x ∈ B i) (hy : y ∈ B j) :
    line M x = line M y ↔ x = y ∨ M.IsCircuit {x,y} := by
  have hx' := (hb i).indep.isNonloop_of_mem hx
  have hy' := (hb j).indep.isNonloop_of_mem hy
  by_cases hxy : x = y
  · subst y; simp
  · rw [or_iff_right hxy]
    exact hx'.closure_eq_closure_iff_isCircuit_of_ne hxy

noncomputable def classRows (M : Matroid β) (B : Fin n → Finset β) (i : Fin n) :
    Finset (Set β) := (B i).image (line M)

noncomputable def classesMet (M : Matroid β) (B : Fin n → Finset β) : Finset (Set β) :=
  univ.biUnion (classRows M B)

/-- One representative for each occupied class. The default case
never occurs on a row of the input. -/
noncomputable def rep (M : Matroid β) (x : β) : β :=
  if h : ∃ y ∈ M.E, line M y = line M x then h.choose else x

lemma rep_spec (hx : x ∈ M.E) : rep M x ∈ M.E ∧ line M (rep M x) = line M x := by
  have h : ∃ y ∈ M.E, line M y = line M x := ⟨x,hx,rfl⟩
  unfold rep
  rw [dite_eq_left h]
  exact h.choose_spec

lemma rep_congr (hx : x ∈ M.E) (hxy : line M x = line M y) : rep M x = rep M y := by
  unfold rep
  rw [hxy]
  have h : ∃ z ∈ M.E, line M z = line M y := ⟨x,hx,hxy⟩
  simp only [dite_eq_left h]

/-- Transfer a base to a spanning collection of at most the same
cardinality. The witness for each entry has the same closure. -/
lemma transfer_base (hb : M.IsBase (X : Set β)) (hY : (Y : Set β) ⊆ M.E)
    (hc : Y.card ≤ rank M)
    (hmatch : ∀ x ∈ X, ∃ y ∈ Y, line M x = line M y) :
    M.IsBase (Y : Set β) := by
  have hs : (X : Set β) ⊆ M.closure (Y : Set β) := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hmatch _ hx
    have hmem : x ∈ M.closure {y} := by
      change x ∈ line M y
      rw [← he]
      exact M.mem_closure_self x (hb.subset_ground hx)
    exact M.closure_subset_closure (Set.singleton_subset_iff.mpr hy) hmem
  have h := rk_mono (M:=M) hs
  rw [rk_eq_card_of_indep hb.indep,card_eq_rank_of_isBase hb,rk_closure] at h
  have hle := rk_le_card (M:=M) Y
  rw [isBase_iff_indep_ncard Y.finite_toSet,indep_iff_rk_eq_ncard Y.finite_toSet hY,
    Set.ncard_coe_finset]
  constructor <;> omega

lemma rep_base (hb : M.IsBase (X : Set β)) : M.IsBase (X.image (rep M) : Set β) := by
  apply transfer_base hb
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (rep_spec (hb.subset_ground hx)).1
  · exact card_image_le.trans (card_eq_rank_of_isBase hb).le
  · exact fun x hx => ⟨_,mem_image_of_mem _ hx,(rep_spec (hb.subset_ground hx)).2.symm⟩

noncomputable def projected (M : Matroid β) (B : Fin n → Finset β) (i : Fin n) :
    Finset β := (B i).image (rep M)

noncomputable def support (M : Matroid β) (B : Fin n → Finset β) : Finset β :=
  univ.biUnion (projected M B)

lemma projected_sub (M : Matroid β) (B : Fin n → Finset β) (i : Fin n) :
    projected M B i ⊆ support M B := fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

lemma rep_fixed (hb : ∀ i, M.IsBase (B i : Set β)) (hx : x ∈ support M B) :
    x ∈ M.E ∧ rep M x = x := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  obtain ⟨hg,he⟩ := rep_spec ((hb i).subset_ground hy)
  exact ⟨hg,rep_congr hg he⟩

lemma line_inj (hb : ∀ i, M.IsBase (B i : Set β)) :
    Set.InjOn (line M) (support M B : Set β) := by
  intro x hx y hy he
  obtain ⟨hg,hxe⟩ := rep_fixed hb hx
  have hye := (rep_fixed hb hy).2
  exact hxe.symm.trans ((rep_congr hg he).trans hye)

lemma projected_class (hb : ∀ i, M.IsBase (B i : Set β))
    (hx : x ∈ support M B) (i : Fin n) :
    x ∈ projected M B i ↔ line M x ∈ classRows M B i := by
  constructor
  · intro hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨y,hy,(rep_spec ((hb i).subset_ground hy)).2.symm⟩
  · intro he
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    exact mem_image.mpr ⟨y,hy,(rep_congr ((hb i).subset_ground hy) he).trans (rep_fixed hb hx).2⟩

lemma support_card (hb : ∀ i, M.IsBase (B i : Set β)) :
    (support M B).card = (classesMet M B).card := by
  have he : (support M B).image (line M) = classesMet M B := by
    ext C
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,hi,(projected_class hb hx i).mp hxi⟩
    · intro h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨rep M x, projected_sub M B i (mem_image_of_mem _ hx),
        (rep_spec ((hb i).subset_ground hx)).2⟩
  rw [← he,card_image_of_injOn (line_inj hb)]

lemma low_class_count (hb : ∀ i, M.IsBase (B i : Set β)) :
    (low (projected M B) (support M B)).card ≤ (low (classRows M B) (classesMet M B)).card := by
  have hs : low (projected M B) (support M B) ⊆ support M B := filter_subset _ _
  rw [← card_image_of_injOn ((line_inj hb).mono (coe_subset.mpr hs))]
  apply card_le_card
  intro C h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have hx' := hs hx
  have he : frequency (projected M B) x = frequency (classRows M B) (line M x) := by
    unfold frequency
    congr 1
    ext i
    simp only [mem_filter,projected_class hb hx' i]
  apply mem_filter.mpr
  constructor
  · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx'
    exact mem_biUnion.mpr ⟨i,hi,(projected_class hb hx' i).mp hxi⟩
  · rw [← he]
    exact (mem_filter.mp hx).2

/-- Lifting is performed row by row. The representative array fixes
the order within each row, and the transfer lemma verifies each column
of the original matroid after restoring the labels. -/
theorem lift_array (hr : rank M = n) (hb : ∀ i, M.IsBase (B i : Set β))
    (h : ArrayBases M (projected M B)) : ArrayBases M B := by
  obtain ⟨x,hx,hc⟩ := h
  have hex (i j : Fin n) : ∃ y ∈ B i, rep M y = x i j := by
    have hm : x i j ∈ projected M B i := by
      rw [← (hx i).1]
      exact mem_image_of_mem _ (mem_univ j)
    exact mem_image.mp hm
  choose z hz heq using hex
  have hrow (i : Fin n) : Function.Injective (z i) := by
    intro j k he
    apply (hx i).2
    rw [← heq i j,← heq i k,he]
  have hcolumn (j : Fin n) : Function.Injective (fun i => z i j) := by
    intro i k he
    apply (hc j).2
    change x i j = x k j
    change z i j = z k j at he
    rw [← heq i j,← heq k j,he]
  refine ⟨z,fun i => ⟨?_,hrow i⟩,fun j => ⟨?_,hcolumn j⟩⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hz i j
    · rw [card_image_of_injective _ (hrow i),card_univ,Fintype.card_fin,
        card_eq_rank_of_isBase (hb i),hr]
  · apply transfer_base (hc j).1
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (hb i).subset_ground (hz i j)
    · rw [card_image_of_injective _ (hcolumn j),card_univ,Fintype.card_fin,hr]
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨z i j,mem_image.mpr ⟨i,hi,rfl⟩,
        (congrArg (line M) (heq i j).symm).trans
          (rep_spec ((hb i).subset_ground (hz i j))).2⟩

end RotaSeries.P02
