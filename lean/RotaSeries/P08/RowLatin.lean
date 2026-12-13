module
public import RotaSeries.P08.RowGrid

/-! A four-block Latin schedule for the fixed rows.
The four special columns use the two opposite shifts 1 and 3. -/
@[expose] public section
namespace RotaSeries.P08.Rows
open scoped Classical
variable {X C : Type}
abbrev Leaf (C : Type) := Pos C × Fin 4
abbrev Slot (C : Type) := Leaf C ⊕ Bool
abbrev Panel (C : Type) := Slot C → Leaf C → Cell (Leaf C)

noncomputable def zone (F : Formula X C) (S : Cycles (label F))
    (mark : Pos C → Centre) (t x : Leaf C) : Centre :=
  if t.2 = 0 then
    if x.2 = 0 then link F S t.1 (.inl x.1)
    else if x.2 = 1 then link F S t.1 (.inr x.1) else none
  else if t.2 = 1 ∧ 2 ≤ x.2 then mark t.1 else none

def slotZone (f : Leaf C → Leaf C → Centre) : Slot C → Leaf C → Centre :=
  Sum.elim f (fun _ _ => none)

lemma Ready.forest {H : Panel C} {g : Leaf C → Leaf C → Centre}
    (h : Ready H g) (t : Slot C) : Forest (H t) (slotZone g t) := by
  cases t with
  | inl t => exact h.1 t
  | inr b => exact h.2.1 b

lemma latin_base {P : Type} [Fintype P] [Nonempty P] :
    ∃ f : P → Equiv.Perm P, ∀ t, Function.Bijective (fun i => f i t) := by
  let n := Fintype.card P
  letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : P ≃ Fin n := Fintype.equivFin _
  refine ⟨fun i => (e.trans (Equiv.addLeft (e i))).trans e.symm,?_⟩
  intro t
  exact ((e.trans (Equiv.addRight (e t))).trans e.symm).bijective

theorem schedule [Fintype C] [Nonempty C] (F : Formula X C)
    (S : Cycles (label F)) (mark : Pos C → Centre) (twist : Pos C → Bool)
    (h : ∀ a b : Bool, ∃ p, mark p = some a ∧ twist p = b) :
    ∃ H : Panel C, Ready H (zone F S mark) := by
  obtain ⟨f,hf⟩ := latin_base (P:=Pos C)
  let twists : ∀ p : Pos C, Equiv.Perm (Fin 4) :=
    fun p => if twist p then Equiv.swap 1 3 else Equiv.refl _
  let π : Equiv.Perm (Leaf C) := Equiv.prodCongrRight twists
  let row (i : Leaf C) : Equiv.Perm (Leaf C) :=
    π.trans (Equiv.prodCongr (f i.1) (Equiv.addLeft i.2))
  have latin (t : Leaf C) : Function.Bijective (fun i => row i t) := by
    exact (Equiv.prodCongr (Equiv.ofBijective _ (hf (π t).1)) (Equiv.addRight (π t).2)).bijective
  apply fixed_grid _ row latin
  intro i a
  have alt : ∀ j : Fin 4, 2 ≤ j + 1 ∨ 2 ≤ j + 3 := by decide
  rcases alt i.2 with u | u
  · obtain ⟨p,hp,ht⟩ := h a false
    refine ⟨(p,1),?_⟩
    have eq : (row i (p,1)).2 = i.2 + 1 := by
      change i.2 + twists p 1 = _
      simp [twists,ht]
    simp [zone,eq,u,hp]
  obtain ⟨p,hp,ht⟩ := h a true
  refine ⟨(p,1),?_⟩
  have eq : (row i (p,1)).2 = i.2 + 3 := by
    change i.2 + twists p 1 = _
    simp [twists,ht]
  simp [zone,eq,u,hp]

def badge : Pos (Clause X C) → Centre
  | (.mark,0) | (.mark,1) => some false
  | (.pad .y,0) | (.pad .y,1) => some true
  | _ => none

theorem panel_exists [Fintype X] [Fintype C] (F : Formula X C)
    (S : Cycles (label (encode F))) :
    ∃ H : Panel (Clause X C), Ready H (zone (encode F) S badge) := by
  letI : Nonempty (Clause X C) := ⟨.mark⟩
  refine schedule _ _ _ (fun p => decide (p.2 = 1)) ?_
  intro a b
  cases a <;> cases b
  · exact ⟨(.mark,0),rfl,rfl⟩
  · exact ⟨(.mark,1),rfl,rfl⟩
  · exact ⟨(.pad .y,0),rfl,rfl⟩
  · exact ⟨(.pad .y,1),rfl,rfl⟩
end RotaSeries.P08.Rows
