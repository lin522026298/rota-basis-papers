module

public import RotaSeries.P08.Graph
public import RotaSeries.P08.NAE

/-! The rainbow-tree equivalence, with the two exceptional colour classes. -/

@[expose] public section

namespace RotaSeries.P08.Columns

variable {X C : Type}

def label (F : C → Triple X) (p : Pos C) := (F p.1).get p.2

/-- Each positive and negative name appears in each copy of its negation constraint. -/
theorem repeated (F : Formula X C) : Repeated (label (encode F)) := by
  intro i
  obtain ⟨x,hx⟩ : ∃ x, label (encode F) i = x := ⟨_,rfl⟩
  obtain ⟨x,d⟩ := x
  let j : Bool → Pos (Clause X C) := fun b => (some (b,.inl x),if d then 2 else 0)
  have hj (b : Bool) : label (encode F) (j b) = label (encode F) i := by
    rw [hx]
    cases d <;> rfl
  by_cases h : i = j false
  · exact ⟨j true,hj _,by rw [h]; simp [j]⟩
  · exact ⟨j false,hj _,h⟩

namespace Split

def attach (A : Split C) (p : Pos C) : Bool :=
  (Triple.mk (A.link p.1).rv (A.link p.1).rw (A.link p.1).rz).get p.2

def arc (A : Split C) (p : Pos C) : Bool :=
  (Triple.mk (A.link p.1).vw (A.link p.1).wz (A.link p.1).vz).get p.2

variable {F : C → Triple X}

/-- The four colour pairs at position i, with variable successor S.next i. -/
def Proper (A : Split C) (S : Cycles (label F)) (i : Pos C) : Prop :=
  (A.box i).wz ≠ A.attach i ∧ (A.box i).vz ≠ (A.box (S.next i)).rv ∧
  (A.box i).rz ≠ (A.box i).vw ∧ (A.box i).rw ≠ A.arc i

def Rainbow (A : Split C) (S : Cycles (label F)) := ∀ i, A.Proper S i

/-- At a specified occurrence, the first pair lies wholly in one tree and
the last pair wholly in the other. All remaining colours are split. -/
def TwoDefects (A : Split C) (S : Cycles (label F)) (i : Pos C) : Prop :=
  (∀ j, j ≠ i → A.Proper S j) ∧
  (A.box i).wz = A.attach i ∧ (A.box i).rw = A.arc i ∧ A.attach i ≠ A.arc i ∧
  (A.box i).vz ≠ (A.box (S.next i)).rv ∧ (A.box i).rz ≠ (A.box i).vw

private theorem eqBit : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

theorem propagate [Fintype C] (A : Split C) (S : Cycles (label F))
    (ht : A.TwoTrees) (hr : A.Rainbow S) (i : Pos C) :
    A.attach i = A.attach (S.next i) := by
  have h (j) := ((A.box j).paths (hr j).2.2.1).1 ((A.twoTrees_iff.mp ht).1 j)
  have h₁ (j) : (A.box j).rv ≠ A.attach j := (h j).1.symm ▸ (hr j).1
  have h₂ : (A.box i).vz ≠ (A.box i).rv :=
    (h i).2.1 ▸ (h i).2.2.symm
  have e := eqBit _ _ _ h₂ (hr i).2.1
  exact eqBit _ _ _ (h₁ i) (e.symm ▸ h₁ (S.next i))

theorem colour [Fintype C] (A : Split C) (S : Cycles (label F))
    (ht : A.TwoTrees) (hr : A.Rainbow S) : Colourable F := by
  classical
  let v := fun x => decide (∃ i, label F i = x ∧ A.attach i = true)
  have hv (i : Pos C) : v (label F i) = A.attach i := by
    apply Bool.eq_iff_iff.mpr
    simp only [v,decide_eq_true_eq]
    constructor
    · rintro ⟨j,he,hj⟩
      exact S.propagate (fun k => A.attach k = true)
        (fun k h => (A.propagate S ht hr k).symm.trans h) he hj
    · exact fun h => ⟨i,rfl,h⟩
  refine ⟨v,fun j => ?_⟩
  change NAE (v (label F (j,0))) (v (label F (j,1))) (v (label F (j,2))) = true
  rw [hv,hv,hv]
  exact (A.link j).mixed ((A.twoTrees_iff.mp ht).2 j)

end Split

def fromColour (F : C → Triple X) (v : X → Bool) : Split C where
  box p := K4.localPath (v (label F p))
  link j := K4.triangle (v (F j).a) (v (F j).b) (v (F j).c)

theorem fromColour_rainbow (F : C → Triple X) (S : Cycles (label F)) (v : X → Bool) :
    (fromColour F v).Rainbow S := by
  intro i
  have h₁ : (fromColour F v).attach i = v (label F i) := by
    obtain ⟨j,k⟩ := i
    fin_cases k <;> rfl
  have h₂ : (fromColour F v).arc i = !v (label F i) := by
    obtain ⟨j,k⟩ := i
    fin_cases k <;> rfl
  unfold Split.Proper
  rw [h₁,h₂]
  simp [fromColour,K4.localPath,S.keep]

theorem nae_iff_trees [Fintype C] (F : C → Triple X) (S : Cycles (label F)) :
    Colourable F ↔ ∃ A : Split C, A.TwoTrees ∧ A.Rainbow S := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fromColour F v, ?_,fromColour_rainbow F S v⟩
    exact (Split.twoTrees_iff _).2 ⟨fun i => K4.localPath_both _,
      fun j => (K4.triangle_iff _ _ _).2 (hv j)⟩
  · rintro ⟨A,ht,hr⟩
    exact A.colour S ht hr

/-- Switch one attachment and its outgoing arc. -/
def repair [DecidableEq C] (F : C → Triple X) (v : X → Bool) (m : C) : Split C where
  box := (fromColour F v).box
  link j := if j = m then K4.triangle (!(v (F j).a)) (v (F j).b) (v (F j).c)
    else (fromColour F v).link j

theorem near_trees [Fintype C] (F : C → Triple X) (S : Cycles (label F))
    (v : X → Bool) (m : C) (hm : ¬ Good F v m) (h : ∀ j, j ≠ m → Good F v j) :
    ∃ A : Split C, A.TwoTrees ∧ A.TwoDefects S (m,0) := by
  classical
  have hr := fromColour_rainbow F S v
  refine ⟨repair F v m, ?_,?_⟩
  · refine (Split.twoTrees_iff _).2 ⟨fun i => K4.localPath_both _, fun j => ?_⟩
    by_cases hj : j = m
    · subst j
      have aux : ∀ a b c, NAE a b c ≠ true → NAE (!a) b c = true := by decide
      simp only [repair]
      exact (K4.triangle_iff _ _ _).2 (aux _ _ _ hm)
    · simp only [repair,if_neg hj]
      exact (K4.triangle_iff _ _ _).2 (h j hj)
  · refine ⟨?_,?_,?_,?_,(hr (m,0)).2.1,(hr (m,0)).2.2.1⟩
    · rintro ⟨j,k⟩ hne
      by_cases hj : j = m
      · subst j
        fin_cases k
        · exact (hne rfl).elim
        · simpa [Split.Proper,Split.attach,Split.arc,repair,Triple.get,fromColour,K4.triangle]
            using hr (m,1)
        · simpa [Split.Proper,Split.attach,Split.arc,repair,Triple.get,fromColour,K4.triangle]
            using hr (m,2)
      · simpa [Split.Proper,Split.attach,Split.arc,repair,hj] using hr (j,k)
    all_goals simp [Split.attach,Split.arc,repair,fromColour,K4.localPath,K4.triangle,label,Triple.get]

/-- The full unpadded two-tree gadget, composed with the Boolean reduction.
The near-rainbow partition exists for every input, satisfiable or not. -/
theorem reduction [Fintype X] [Fintype C] (F : Formula X C) :
    ∃ S : Cycles (label (encode F)),
      (SAT F ↔ ∃ A : Split (Clause X C), A.TwoTrees ∧ A.Rainbow S) ∧
      (∃ B : Split (Clause X C), B.TwoTrees ∧ B.TwoDefects S (none,0)) := by
  obtain ⟨S⟩ := Cycles.exists_of_repeated (repeated F)
  obtain ⟨v,hm,hv⟩ := near F
  refine ⟨S,(sat_iff F).trans (nae_iff_trees (encode F) S),near_trees (encode F) S v none hm ?_⟩
  rintro (_|i) hi
  · exact (hi rfl).elim
  · exact hv i

end RotaSeries.P08.Columns
