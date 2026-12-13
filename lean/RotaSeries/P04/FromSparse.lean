module
public import RotaSeries.P04.Reduction
public import RotaSeries.P04.SupportBases

/-! # Applying the sparse result to either the primal or dual geometry -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}

open Matroid RotaSeries.Common.FinMatroid
variable {B : Fin m → Finset α} {M : Matroid α} [M.Finite]

theorem SparseGoal.for_paving (g : SparseGoal F E B) (l : Balanced F E B) (cube : Cube F)
    (hp : P03.IsPaving M) (hE : M.E = (E : Set α)) (hr : rank M = r)
    (hb : ∀ i, M.IsBase (B i : Set α)) :
    ∃ C, F.legal C ∧ ∀ i, M.IsBase (C i : Set α) := by
  subst r
  obtain ⟨A,ha,hg⟩ := paving_cuts hp hE
  have hs (i) := card_eq_rank_of_isBase (hb i)
  obtain ⟨C,lc,hC⟩ := g.paving l cube hs ha
    (fun i => (hg _ (l.inB i) (hs i)).mpr (hb i))
  exact ⟨C,lc,fun i => (hg _ (l.inside lc i) (F.size lc i)).mp (hC i)⟩

/-- The complementary supports use only the primal number of columns.
No inequality between the dual rank and m is required. -/
theorem SparseGoal.either (g : SparseGoal F E B) (l : Balanced F E B) (cube : Cube F)
    (hp : P03.IsPaving M ∨ P03.IsPaving M✶) (hE : M.E = (E : Set α))
    (hr : rank M = r) (hb : ∀ i, M.IsBase (B i : Set α)) :
    ∃ C, F.legal C ∧ ∀ i, M.IsBase (C i : Set α) := by
  rcases hp with h|h
  · exact g.for_paving l cube h hE hr hb
  have hr' : rank M✶ = E.card - r := by rw [dual_rank_card hE,hr]
  obtain ⟨_,⟨D,hd,rfl⟩,hD⟩ := (g.dual l).for_paving l.dual (cube.dual l.inside)
    h hE hr' (fun i => (dual_complement hE (l.inB i)).mpr (hb i))
  exact ⟨D,hd,fun i => (dual_complement hE (l.inside hd i)).mp (hD i)⟩

#print axioms SparseGoal.either
end RotaSeries.P04
