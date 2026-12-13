module
public import RotaSeries.P04.Alternating
public import RotaSeries.P04.Complements
public import RotaSeries.P04.Cube
public import RotaSeries.P04.Glue

/-! # The switching family of labelled occurrences -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

variable {β : Type*} [DecidableEq β] {v : α → β} {col : α → Fin m}

def directions (E : Finset α) (col : α → Fin m) (v : α → β) (r : ℕ) :
    Switching β m r where
  legal Y := ∃ C, Layout E col r C ∧ (∀ i, Set.InjOn v (C i : Set α)) ∧
    Y = fun i => (C i).image v
  size := by
    rintro Y ⟨C,hc,hv,rfl⟩ i
    rw [card_image_of_injOn (hv i),hc.size]
  switch := by
    rintro Y ⟨C,hc,hv,rfl⟩ i j hij
    obtain ⟨e,he⟩ := alternating_directions hc hv hij
    refine ⟨e,fun x => ?_⟩
    obtain ⟨D,hd,hv',dk,di,dj⟩ := he x
    exact ⟨_,⟨D,hd,hv',rfl⟩,fun k ki kj => congrArg (fun T => T.image v) (dk k ki kj),di,dj⟩

theorem direction_cube : Cube (directions E col v r) := by
  constructor
  rintro Y ⟨C,hc,hv,rfl⟩ i j hij
  obtain ⟨e,he⟩ := alternating_directions_all hc hv hij
  refine ⟨e,fun S => ?_⟩
  obtain ⟨D,hd,hv',dk,di,dj⟩ := he S
  exact ⟨_,⟨D,hd,hv',rfl⟩,fun k ki kj => congrArg (fun T => T.image v) (dk k ki kj),di,dj⟩

private lemma incidence_total (C : Fin m → Finset α) (hu : univ.biUnion C = E)
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hv : ∀ i, Set.InjOn v (C i : Set α))
    (H : Finset β) :
    ∑ i, ((C i).image v ∩ H).card = (E.filter (fun x => v x ∈ H)).card := by
  let D := fun i => (C i).filter (fun x => v x ∈ H)
  have he (i) : (C i).image v ∩ H = (D i).image v := by
    ext x
    simp only [D,mem_image,mem_filter,mem_inter]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩;exact ⟨y,⟨hy,hx⟩,rfl⟩
    · rintro ⟨y,⟨hy,hx⟩,rfl⟩;exact ⟨⟨y,hy,rfl⟩,hx⟩
  have hc (i) : ((C i).image v ∩ H).card = (D i).card := by
    rw [he,card_image_of_injOn ((hv i).mono (coe_subset.mpr (filter_subset _ _)))]
  have dis : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint D :=
    fun i _ j _ hij => ((hd hij).mono_left (filter_subset _ _)).mono_right (filter_subset _ _)
  simp_rw [hc]
  rw [← card_biUnion dis,← hu]
  apply congrArg Finset.card
  ext x;simp [D,exists_and_right]

theorem direction_balanced
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (hr : r ≤ m) (hv : ∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i)))) :
    Balanced (directions E col v r) (E.image v) (fun i =>
      (E.filter (fun x => col x = i)).image v) := by
  obtain ⟨C,l,h⟩ := initial_bimatching hc hr hv
  refine ⟨⟨_,C,l,h,rfl⟩,fun i => image_subset_image (filter_subset _ _),?_,?_⟩
  · rintro _ ⟨D,ld,_,rfl⟩ i
    exact image_subset_image (ld.inside i)
  · rintro _ ⟨D,ld,hd,rfl⟩ H
    let B := fun i => E.filter (fun x => col x = i)
    have dis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      exact disjoint_left.mpr (fun _ h h' => hij
        ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2))
    exact (incidence_total D ld.cover ld.disj hd H).trans
      (incidence_total B (by ext x;simp [B]) dis hv H).symm
end RotaSeries.P04
