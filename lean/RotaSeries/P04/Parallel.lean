module
public import RotaSeries.Common.FinMatroid

/-! # Lifting a rainbow decomposition of the direction matroid

In a rectangular array, S j is the set of colours used in column j.
For a fixed colour, the entries in its occupied cells list its prescribed
basis bijectively. This convention keeps distinct occurrences of a single
element even when two input bases overlap or coincide.
-/

@[expose] public section
open Matroid RotaSeries.Common.FinMatroid
namespace RotaSeries.P04

variable {α ι : Type*} {M : Matroid α} [M.Finite] {m : ℕ}

def RainbowLayout (M : Matroid α) (B : Fin m → Set α)
    (S : Fin m → Set (Fin m)) (f : Fin m → Fin m → α) : Prop :=
  (∀ i, Set.BijOn (fun j => f j i) {j | i ∈ S j} (B i)) ∧
  ∀ j, Set.InjOn (f j) (S j) ∧ M.IsBase (f j '' S j)

/-- Replacing an injective listing of a basis by parallel elements
preserves both the basis property and the injectivity of the listing. -/
lemma parallel_image {s : Set ι} (hs : s.Finite) {f g : ι → α}
    (hi : Set.InjOn f s) (hb : M.IsBase (f '' s))
    (h : ∀ i ∈ s, g i ∈ M.E ∧ M.closure {g i} = M.closure {f i}) :
    Set.InjOn g s ∧ M.IsBase (g '' s) := by
  have hc : f '' s ⊆ M.closure (g '' s) := by
    rintro _ ⟨i,his,rfl⟩
    apply M.closure_mono (show {g i} ⊆ g '' s from Set.singleton_subset_iff.mpr
      (Set.mem_image_of_mem _ his))
    rw [(h i his).2]
    exact M.mem_closure_of_mem' (Set.mem_singleton _) (hb.subset_ground (Set.mem_image_of_mem _ his))
  have hm := rk_mono (M := M) hc
  rw [rk_closure, rk_eq_ncard_of_indep hb.indep, ncard_eq_rank_of_isBase hb] at hm
  have hl := rk_le_ncard (M := M) (hs.image g)
  have hc' : s.ncard = rank M := hi.ncard_image.symm.trans (ncard_eq_rank_of_isBase hb)
  have he := le_antisymm (show (g '' s).ncard ≤ rank M by rw [← hc'];exact Set.ncard_image_le hs)
    (hm.trans hl)
  refine ⟨Set.injOn_of_ncard_image_eq (he.trans hc'.symm) hs,
    (isBase_iff_indep_ncard (hs.image g)).mpr ⟨?_,he⟩⟩
  apply (indep_iff_rk_eq_ncard (hs.image g) (Set.image_subset_iff.mpr
    (fun i hi => (h i hi).1))).mpr
  exact le_antisymm hl (he.le.trans hm)

lemma direction_rows {B : Fin m → Set α} (hB : ∀ i, M.IsBase (B i)) {π : α → α}
    (hπ : ∀ i x, x ∈ B i → π x ∈ M.E ∧ M.closure {π x} = M.closure {x}) (i : Fin m) :
    Set.InjOn π (B i) ∧ M.IsBase (π '' B i) := by
  exact parallel_image (M.ground_finite.subset (hB i).subset_ground)
    (f := id) (g := π) (Function.injective_id.injOn)
    (by simpa using hB i) (hπ i)

/-- Keep exactly the occupied cells of a solution on representatives.
The projection may be many-to-one on the union, but is injective
on every individual input row. -/
theorem lift_directions {B : Fin m → Set α} (hB : ∀ i, M.IsBase (B i)) {π : α → α}
    (hπ : ∀ i x, x ∈ B i → π x ∈ M.E ∧ M.closure {π x} = M.closure {x})
    {S : Fin m → Set (Fin m)} {f : Fin m → Fin m → α}
    (layout : RainbowLayout (M ↾ (⋃ i, π '' B i)) (fun i => π '' B i) S f) :
    ∃ g, RainbowLayout M B S g ∧ ∀ j i, i ∈ S j → π (g j i) = f j i := by
  classical
  let g := fun j i => if h : f j i ∈ π '' B i then h.choose else f j i
  have hg (j i) (hij : i ∈ S j) : g j i ∈ B i ∧ π (g j i) = f j i := by
    have hmem : f j i ∈ π '' B i := (layout.1 i).mapsTo (show j ∈ {k | i ∈ S k} from hij)
    dsimp [g]
    rw [dite_eq_left hmem]
    exact hmem.choose_spec
  have hground : (⋃ i, π '' B i) ⊆ M.E :=
    Set.iUnion_subset (fun i => (direction_rows hB hπ i).2.subset_ground)
  refine ⟨g,⟨fun i => ?_,fun j => ?_⟩, fun j i h => (hg j i h).2⟩
  · refine ⟨fun j h => (hg j i h).1, ?_, ?_⟩
    · intro j hj k hk he
      apply (layout.1 i).injOn hj hk
      exact (hg j i hj).2.symm.trans ((congrArg π he).trans (hg k i hk).2)
    · intro x hx
      obtain ⟨j,hj,e⟩ := (layout.1 i).surjOn (Set.mem_image_of_mem π hx)
      exact ⟨j,hj,(direction_rows hB hπ i).1 (hg j i hj).1 hx ((hg j i hj).2.trans e)⟩
  · have hs := (direction_rows hB hπ j).2.spanning_of_superset
      (Set.subset_iUnion (fun i => π '' B i) j) hground
    apply parallel_image (Set.toFinite _) (layout.2 j).1
      ((hs.isBase_restrict_iff.mp (layout.2 j).2).1)
    intro i hij
    obtain ⟨hi,he⟩ := hg j i hij
    rw [← he]
    exact ⟨(hB i).subset_ground hi,(hπ i _ hi).2.symm⟩

/-- Projecting every occupied cell onto its direction also preserves
the exact choice of colours in each column. -/
theorem project_directions {B : Fin m → Set α} (hB : ∀ i, M.IsBase (B i)) {π : α → α}
    (hπ : ∀ i x, x ∈ B i → π x ∈ M.E ∧ M.closure {π x} = M.closure {x})
    {S : Fin m → Set (Fin m)} {g : Fin m → Fin m → α}
    (layout : RainbowLayout M B S g) :
    RainbowLayout (M ↾ (⋃ i, π '' B i)) (fun i => π '' B i) S (fun j => π ∘ g j) := by
  have hground : (⋃ i, π '' B i) ⊆ M.E :=
    Set.iUnion_subset (fun i => (direction_rows hB hπ i).2.subset_ground)
  refine ⟨fun i => (direction_rows hB hπ i).1.bijOn_image.comp (layout.1 i),fun j => ?_⟩
  have hg (i) (hi : i ∈ S j) : g j i ∈ B i :=
    (layout.1 i).mapsTo (show j ∈ {k | i ∈ S k} from hi)
  have hs := (direction_rows hB hπ j).2.spanning_of_superset
    (Set.subset_iUnion (fun i => π '' B i) j) hground
  obtain ⟨hi,hb⟩ := parallel_image (g := π ∘ g j) (Set.toFinite _) (layout.2 j).1
    (layout.2 j).2 (fun i hi => hπ i _ (hg i hi))
  exact ⟨hi,hs.isBase_restrict_iff.mpr ⟨hb,Set.image_subset_iff.mpr
    (fun i hi => Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ (hg i hi)⟩)⟩⟩

/-- The reduction is an equivalence even for a prescribed pattern of
empty cells. For a map constant on each parallel class, the restricted
matroid on the right is the simplification on the elements used. -/
theorem directions_iff {B : Fin m → Set α} (hB : ∀ i, M.IsBase (B i)) {π : α → α}
    (hπ : ∀ i x, x ∈ B i → π x ∈ M.E ∧ M.closure {π x} = M.closure {x})
    (S : Fin m → Set (Fin m)) :
    (∃ g, RainbowLayout M B S g) ↔
    ∃ f, RainbowLayout (M ↾ (⋃ i, π '' B i)) (fun i => π '' B i) S f := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨_,project_directions hB hπ hg⟩
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,_⟩ := lift_directions hB hπ hf
    exact ⟨g,hg⟩

lemma RainbowLayout.counts {B : Fin m → Set α} (hB : ∀ i, M.IsBase (B i))
    {S : Fin m → Set (Fin m)} {g : Fin m → Fin m → α}
    (layout : RainbowLayout M B S g) :
    (∀ i, {j | i ∈ S j}.ncard = rank M) ∧ ∀ j, (S j).ncard = rank M :=
  ⟨fun i => (layout.1 i).ncard_eq.trans (ncard_eq_rank_of_isBase (hB i)),
    fun j => (layout.2 j).1.ncard_image.symm.trans (ncard_eq_rank_of_isBase (layout.2 j).2)⟩

/-- Choose actual representatives from the elements used in the input.
On these elements, two images coincide exactly when the elements have
the same singleton closure. No choice of representatives is assumed. -/
theorem simplify_rows {B : Fin m → Set α} (hB : ∀ i, M.IsBase (B i)) :
    ∃ π : α → α,
      (∀ x ∈ ⋃ i, B i, π x ∈ ⋃ i, B i ∧ M.closure {π x} = M.closure {x}) ∧
      (∀ x ∈ ⋃ i, B i, ∀ y ∈ ⋃ i, B i, π x = π y ↔ M.closure {x} = M.closure {y}) ∧
      (∀ i, (M ↾ (⋃ i, π '' B i)).IsBase (π '' B i)) ∧
      ∀ S, (∃ g, RainbowLayout M B S g) ↔
        ∃ f, RainbowLayout (M ↾ (⋃ i, π '' B i)) (fun i => π '' B i) S f := by
  classical
  let U := ⋃ i, B i
  let fibre (F : Set α) := {x | x ∈ U ∧ M.closure {x} = F}
  let π (x : α) := if h : (fibre (M.closure {x})).Nonempty then h.choose else x
  have hn (x) (hx : x ∈ U) : (fibre (M.closure {x})).Nonempty := ⟨x,hx,rfl⟩
  have hp (x) (hx : x ∈ U) : π x ∈ U ∧ M.closure {π x} = M.closure {x} := by
    unfold π
    rw [dite_eq_left (hn x hx)]
    exact (hn x hx).choose_spec
  have hE : U ⊆ M.E := Set.iUnion_subset (fun i => (hB i).subset_ground)
  have hπ (i x) (hx : x ∈ B i) : π x ∈ M.E ∧ M.closure {π x} = M.closure {x} := by
    have h := hp x (Set.mem_iUnion.mpr ⟨i,hx⟩)
    exact ⟨hE h.1,h.2⟩
  refine ⟨π,hp,?_,?_,directions_iff hB hπ⟩
  · intro x hx y hy
    constructor
    · intro h
      rw [← (hp x hx).2,← (hp y hy).2,h]
    · intro h
      unfold π
      rw [h,dite_eq_left (hn y hy),dite_eq_left (hn y hy)]
  · intro i
    have hi := (direction_rows hB hπ i).2
    have hs := Set.subset_iUnion (fun i => π '' B i) i
    have hs' := hi.spanning_of_superset hs
      (Set.iUnion_subset (fun j => (direction_rows hB hπ j).2.subset_ground))
    exact hs'.isBase_restrict_iff.mpr ⟨hi,hs⟩


end RotaSeries.P04
