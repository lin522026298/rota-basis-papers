module
public import RotaSeries.P04.SparseCases

/-! Direct input version. The occurrence (i,x) is the copy of x in
the i-th given basis, even if several rows coincide. -/
@[expose] public section
namespace RotaSeries.P04
open Finset Matroid RotaSeries.Common.FinMatroid
attribute [local instance] restrictedFinite
variable {α : Type*} [DecidableEq α] {m : ℕ} {M : Matroid α} [M.Finite]

def labels (B : Fin m → Finset α) : Finset (Fin m × α) :=
  univ.biUnion (fun i => (B i).image (Prod.mk i))

lemma mem_labels {B : Fin m → Finset α} {z : Fin m × α} :
    z ∈ labels B ↔ z.2 ∈ B z.1 := by
  rcases z with ⟨i,x⟩
  simp [labels]

lemma image_labels (B : Fin m → Finset α) (π : α → α) :
    (labels B).image (π ∘ Prod.snd) = (univ.biUnion B).image π := by
  ext x
  simp only [mem_image,Function.comp_apply,mem_labels,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,y⟩,b,e⟩
    exact ⟨y,⟨i,b⟩,e⟩
  rintro ⟨y,⟨i,b⟩,e⟩
  exact ⟨(i,y),b,e⟩

/-- For any choice of directions on the union of the inputs, paving
on the chosen representatives or their dual suffices. The output uses
each original pair (row, element) exactly once. -/
theorem repeated_rows (B : Fin m → Finset α)
    (hr : rank M ≤ m) (hb : ∀ i, M.IsBase (B i : Set α))
    (π : α → α)
    (hπ : ∀ x ∈ univ.biUnion B, π x ∈ M.E ∧ M.closure {π x} = M.closure {x})
    (hp : P03.IsPaving (M ↾ (↑((univ.biUnion B).image π) : Set α)) ∨
      P03.IsPaving (M ↾ (↑((univ.biUnion B).image π) : Set α))✶) :
    ∃ C : Fin m → Finset (Fin m × α), Layout (labels B) Prod.fst (rank M) C ∧
      ∀ j, M.IsBase ((C j).image Prod.snd : Set α) := by
  classical
  refine repeated_paving (π:=π) hr ?_ ?_ ?_ ?_
  · intro i x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  · intro i
    have eq : ((labels B).filter (fun z => z.1 = i)).image Prod.snd = B i := by
      ext x
      simp only [mem_image,mem_filter,mem_labels]
      constructor
      · rintro ⟨⟨j,y⟩,⟨a,e⟩,g⟩
        change j=i at e
        change y=x at g
        subst j;subst y;exact a
      exact fun h => ⟨(i,x),⟨h,rfl⟩,rfl⟩
    rw [eq]
    exact hb i
  · intro z h
    exact hπ z.2 (mem_biUnion.mpr ⟨_,mem_univ _,mem_labels.mp h⟩)
  rw [image_labels]
  exact hp
end RotaSeries.P04
