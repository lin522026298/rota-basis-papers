module
public import RotaSeries.P10.Minors

/-! A separator inside a component would also separate the ambient matroid. -/

@[expose] public section
namespace RotaSeries.P10
open Matroid RotaSeries.Common.FinMatroid

variable {α : Type*} {M : Matroid α} [M.Finite]

/-- A rank separator of a restriction to a separator lifts to the full ground set. -/
theorem lift_separator {D X : Set α} (hd : IsSeparator M D)
    (hx : IsSeparator (M ↾ D) X) : IsSeparator M X := by
  have hxd : X ⊆ D := hx.1
  have hdx : (M.E \ X) ∩ D = D \ X := by
    ext i
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hd.1 h.1,h.2⟩,h.1⟩⟩
  have hdiff : (M.E \ X) \ D = M.E \ D := by
    ext i
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hi => h.2 (hxd hi)⟩,h.2⟩⟩
  have hsplit : rk (M ↾ D) X + rk (M ↾ D) (D \ X) = rank (M ↾ D) := hx.2
  rw [rk_restrict_of_subset hxd,rk_restrict_of_subset Set.sdiff_subset,rank_restrict] at hsplit
  refine ⟨hxd.trans hd.1,?_⟩
  rw [hd.rk_eq_add (Set.sdiff_subset (s := M.E) (t := X)),hdx,hdiff,← add_assoc,hsplit,hd.2]

/-- The restriction to any one component has only the two trivial separators. -/
theorem component_no_sep [DecidableEq α] {D : Finset α} (hd : D ∈ components M) :
    ∀ X : Set α, IsSeparator (M ↾ (D : Set α)) X → X = ∅ ∨ X = (M ↾ (D : Set α)).E := by
  intro X hx
  have h := lift_separator (components_isSeparator hd) hx
  have hxd : X ⊆ (D : Set α) := hx.1
  obtain ⟨e,_,he⟩ := mem_components_iff.mp hd
  have hD : (D : Set α) = comp M e := by rw [← he,coe_compFinset]
  have hcut := comp_not_split_by_separator (e := e) h
  rw [← hD] at hcut
  rcases hcut with hs|hs
  · exact Or.inr (Set.Subset.antisymm hxd hs)
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr
      (fun i hi => Set.disjoint_left.mp hs (hxd hi) hi))

end RotaSeries.P10
