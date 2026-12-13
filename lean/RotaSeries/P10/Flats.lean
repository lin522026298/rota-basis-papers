module
public import RotaSeries.P10.Slack

/-! A nonflat cut misses exactly one element, so it cannot cross any other cut. -/

@[expose] public section
namespace RotaSeries.P10
open Finset Matroid RotaSeries.Common.FinMatroid

variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
variable {E A B : Finset α}

/-- If x lies in the closure of A but outside A, contraction makes x
a loop. Its singleton is a separator, hence exhausts the contraction. -/
theorem cut_flat_or_single (he : (E : Set α) = M.E) (h : Cut M E A) :
    M.IsFlat (A : Set α) ∨ ∃ x, E \ A = {x} := by
  have ha : (A : Set α) ⊆ M.E := he ▸ coe_subset.mpr h.1
  by_cases hh : M.closure (A : Set α) ⊆ A
  · exact Or.inl (Matroid.isFlat_iff_closure_eq.mpr
      (Set.Subset.antisymm hh (M.subset_closure _ ha)))
  obtain ⟨x,hx,hxA⟩ := Set.not_subset.mp hh
  have hxE := M.closure_subset_ground _ hx
  have hs : ({x} : Set α) ⊆ (M ／ (A : Set α)).E := by
    rw [contract_ground]
    exact Set.singleton_subset_iff.mpr ⟨hxE,hxA⟩
  have hdis : Disjoint ({x} : Set α) (A : Set α) := Set.disjoint_singleton_left.mpr hxA
  have hz : rk (M ／ (A : Set α)) {x} = 0 := by
    have ht := rk_contract_add (M := M) hdis
    rw [Set.singleton_union,rk_insert_eq_of_mem_closure hx] at ht
    omega
  have sep : IsSeparator (M ／ (A : Set α)) {x} := by
    refine ⟨hs,le_antisymm ?_ (rk_add_rk_compl_ge hs)⟩
    rw [hz,zero_add]
    exact rk_le_rank _
  have hfull := (h.2.2.2.2 {x} sep).resolve_left (Set.singleton_ne_empty _)
  refine Or.inr ⟨x,coe_injective ?_⟩
  rw [coe_sdiff,he,coe_singleton,← contract_ground]
  exact hfull.symm

lemma compatible_of_single_complement (hb : B ⊆ E) {x : α} (h : E \ A = {x}) :
    Compatible E A B := by
  have miss (y) (hy : y ∈ E) (ha : y ∉ A) : y = x :=
    mem_singleton.mp (h ▸ (mem_sdiff.mpr ⟨hy,ha⟩ : y ∈ E \ A))
  by_cases hx : x ∈ B
  · refine Or.inr (Or.inr (Or.inr ?_))
    intro y hy
    by_cases ha : y ∈ A
    · exact mem_union.mpr (Or.inl ha)
    · exact mem_union.mpr (Or.inr ((miss y hy ha).symm ▸ hx))
  · refine Or.inr (Or.inr (Or.inl ?_))
    intro y hy
    by_contra ha
    exact hx (miss y (hb hy) ha ▸ hy)

/-- Compatibility can therefore be tested on just the flat cuts. -/
theorem flat_compatible (he : (E : Set α) = M.E)
    (h : ∀ A ∈ cuts M E, M.IsFlat (A : Set α) →
      ∀ B ∈ cuts M E, M.IsFlat (B : Set α) → Compatible E A B) :
    ∀ A ∈ cuts M E, ∀ B ∈ cuts M E, Compatible E A B := by
  intro A ha B hb
  have ca := mem_cuts.mp ha
  have cb := mem_cuts.mp hb
  rcases cut_flat_or_single he ca with fa|⟨x,hx⟩
  · rcases cut_flat_or_single he cb with fb|⟨y,hy⟩
    · exact h A ha fa B hb fb
    · exact (compatible_of_single_complement ca.1 hy).symm
  · exact compatible_of_single_complement cb.1 hx

end RotaSeries.P10
