module
public import RotaSeries.P10.Slack
public import RotaSeries.P10.Components

/-! Componentwise choice of orientations and global rank constraints. -/
@[expose] public section
namespace RotaSeries.P10
open Finset Matroid RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
variable {A B D E P : Finset α}

def Coherent (M : Matroid α) [M.Finite] : Prop :=
  ∀ D ∈ components M, ∀ A ∈ cuts (M ↾ (D : Set α)) D,
    ∀ B ∈ cuts (M ↾ (D : Set α)) D, Compatible D A B

theorem nested_components (hc : Coherent M) :
    ∃ K : Finset (Finset α), Nested K ∧ ∀ D ∈ components M, D ∈ K ∧
      ∀ A ∈ cuts (M ↾ (D : Set α)) D, A ∈ K ∨ (D \ A) ∈ K := by
  classical
  have localK : ∀ D ∈ components M, ∃ K : Finset (Finset α), Nested K ∧
      (∀ U ∈ K, U ⊆ D) ∧ D ∈ K ∧
      ∀ A ∈ cuts (M ↾ (D : Set α)) D, A ∈ K ∨ (D \ A) ∈ K := by
    intro D hd
    obtain ⟨e,he⟩ := components_nonempty hd
    let K := insert D ((cuts (M ↾ (D : Set α)) D).image (side D e))
    have sub : ∀ U ∈ K, U ⊆ D := by
      intro U hu
      rcases mem_insert.mp hu with h|h
      · exact h.subset
      obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      unfold side
      split
      · exact sdiff_subset
      exact (mem_cuts.mp ha).1
    refine ⟨K,?_,sub,mem_insert_self _ _,?_⟩
    · intro U hu V hv
      rcases mem_insert.mp hu with h|h
      · exact Or.inr (Or.inl (h.symm ▸ sub _ hv))
      rcases mem_insert.mp hv with h'|h'
      · exact Or.inl (h'.symm ▸ sub _ hu)
      obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp h'
      exact orient (mem_cuts.mp ha).1 (mem_cuts.mp hb).1 he (hc D hd _ ha _ hb)
    · intro A ha
      have h : side D e A ∈ K := mem_insert_of_mem (mem_image_of_mem _ ha)
      unfold side at h
      split at h
      · exact Or.inr h
      exact Or.inl h
  choose! K hk hs hd ha using localK
  refine ⟨(components M).biUnion K,?_,?_⟩
  · intro U hu V hv
    obtain ⟨D,d,u⟩ := mem_biUnion.mp hu
    obtain ⟨D',d',v⟩ := mem_biUnion.mp hv
    by_cases e : D = D'
    · subst D'
      exact hk D d U u V v
    exact Or.inr (Or.inr ((components_pairwiseDisjoint (M:=M) d d' e).mono
      (hs D d U u) (hs D' d' V v)))
  intro D d
  refine ⟨mem_biUnion.mpr ⟨D,d,hd D d⟩,?_⟩
  intro A a
  exact (ha D d A a).imp (fun h => mem_biUnion.mpr ⟨D,d,h⟩)
    (fun h => mem_biUnion.mpr ⟨D,d,h⟩)

def both (E : Finset α) (K : Finset (Finset α)) := K ∪ K.image (fun A => E \ A)

lemma dual_compatible (hs : B ⊆ E) (h : Compatible E A B) : Compatible E (E \ A) B := by
  rcases h with d|d|d|d
  · exact Or.inr (Or.inr (Or.inl fun x hx => mem_sdiff.mpr ⟨hs hx,disjoint_left.mp d.symm hx⟩))
  · exact Or.inr (Or.inr (Or.inr fun x hx => mem_union.mpr (by
      by_cases w : x ∈ A
      · exact Or.inr (d w)
      exact Or.inl (mem_sdiff.mpr ⟨hx,w⟩))))
  · exact Or.inl (disjoint_left.mpr fun x hx hb => (mem_sdiff.mp hx).2 (d hb))
  exact Or.inr (Or.inl fun x hx =>
    (mem_union.mp (d (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2)

lemma good_both {K : Finset (Finset α)} (hn : Nested K) (hs : ∀ U ∈ K, U ⊆ E) :
    ∀ A ∈ both E K, ∀ B ∈ both E K, Compatible E A B := by
  have ok : ∀ A ∈ K, ∀ B ∈ K, Compatible E A B := by
    intro A a B b
    rcases hn _ a _ b with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    exact Or.inl h
  intro A a B b
  rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
  · exact ok _ a _ b
  · obtain ⟨B,b1,rfl⟩ := mem_image.mp b
    exact (dual_compatible (hs _ a) (ok _ b1 _ a)).symm
  · obtain ⟨A,a1,rfl⟩ := mem_image.mp a
    exact dual_compatible (hs _ b) (ok _ a1 _ b)
  obtain ⟨A,a1,rfl⟩ := mem_image.mp a
  obtain ⟨B,b1,rfl⟩ := mem_image.mp b
  exact dual_compatible sdiff_subset (dual_compatible (hs _ a1) (ok _ b1 _ a1)).symm


lemma global_presentation (he : (E : Set α) = M.E) (hc : Coherent M) :
    ∃ L : Finset (Finset α), (∀ A ∈ L, ∀ B ∈ L, Compatible E A B) ∧
       Presented E (fun T => M.IsBase (T : Set α)) (rank M) L (fun A => rk M A) := by
  classical
  obtain ⟨H,hn,hH⟩ := nested_components hc
  let K := H.filter (fun U => U ⊆ E)
  have nk : Nested K := fun A a B b => hn _ (mem_filter.mp a).1 _ (mem_filter.mp b).1
  refine ⟨both E K,good_both nk (fun _ h => (mem_filter.mp h).2),?_⟩
  intro P hp
  constructor
  · intro ht
    refine ⟨card_eq_rank_of_isBase ht,?_⟩
    intro U _
    have h := slack_nonneg ht U
    change (P ∩ U).card ≤ rk M U
    unfold slack at h
    omega
  rintro ⟨size,test⟩
  have ps : (P : Set α) ⊆ M.E := he ▸ coe_subset.mpr hp
  apply (isBase_iff_forall_component ps).mpr
  intro D hd
  have hs := components_isSeparator hd
  have de : D ⊆ E := coe_subset.mp (by rw [he];exact hs.1)
  have dd : D ∈ K := mem_filter.mpr ⟨(hH _ hd).1,de⟩
  have aa : (P ∩ D).card ≤ rk M D := test D (mem_union_left _ dd)
  have bb : (P ∩ (E \ D)).card ≤ rk M (E \ D : Finset α) :=
    test _ (mem_union_right K (mem_image_of_mem (fun t => E \ t) dd))
  have eq : P ∩ (E \ D) = P \ D := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hp h.1,h.2⟩⟩
  have plus := card_sdiff_add_card_inter P D
  rw [← eq] at plus
  have rkadd : rk M D + rk M (E \ D : Finset α) = rank M := by rw [coe_sdiff,he];exact hs.2
  let : (M ↾ (D : Set α)).Finite := finite_restrict _ D.finite_toSet
  have localTest := rank_presentation (M:= M ↾ (D : Set α)) (E:=D) rfl (component_no_sep hd)
  rw [← coe_inter]
  apply (localTest _ inter_subset_right).mpr
  refine ⟨by rw [rank_restrict]; omega,?_⟩
  intro A ha
  have ad := (mem_cuts.mp ha).1
  have ae := ad.trans de
  change (P ∩ D ∩ A).card ≤ rk (M ↾ (D : Set α)) A
  rw [rk_restrict_of_subset (coe_subset.mpr ad),inter_assoc,inter_eq_right.mpr ad]
  rcases (hH D hd).2 _ ha with direct|inv
  · exact test _ (mem_union_left _ (show A ∈ K from mem_filter.mpr ⟨direct,ae⟩))
  have hmem : D \ A ∈ K := mem_filter.mpr ⟨inv,sdiff_subset.trans de⟩
  have bound : (P ∩ (E \ (D \ A))).card ≤ rk M (E \ (D \ A) : Finset α) :=
    test _ (mem_union_right K (mem_image_of_mem (fun t => E \ t) hmem))
  have hu : E \ (D \ A) = A ∪ (E \ D) := by
    ext x
    simp only [mem_sdiff,mem_union]
    grind
  have dis : Disjoint (P ∩ A) (P ∩ (E \ D)) := by
    refine disjoint_left.mpr fun x a b => ?_
    exact (mem_sdiff.mp (mem_inter.mp b).2).2 (ad (mem_inter.mp a).2)
  rw [hu,inter_union_distrib_left,card_union_of_disjoint dis,coe_union] at bound
  have lim := bound.trans (rk_union_le (M:=M) _ _)
  omega

end RotaSeries.P10
