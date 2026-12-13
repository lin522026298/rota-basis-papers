module

public import RotaSeries.P08.K4
public import RotaSeries.P08.Cycles
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The two-tree graph before padding by the extra colours and star columns.
All copies have a common root. A rooted cut assigns zero to the root and
one bit to each of the four nonroot vertices of each occurrence.
-/

@[expose] public section

namespace RotaSeries.P08.Columns

variable {C : Type}

/-- The six bits in box i specify sides of the edges rv,rw,rz,vw,vz,wz.
The six bits in link j specify sides of three attachments z_i c_i and
the three triangle edges c₀c₁, c₀c₂, c₁c₂, in that order. -/
structure Split (C : Type) where
  box : Pos C → K4
  link : C → K4

namespace Split

def nilBits : Triple Bool := ⟨false,false,false⟩

def Inside (A : Split C) (s : Bool) (p : Pos C → Triple Bool) (i : Pos C) :=
  (A.box i).Respects s false false false (p i).a (p i).b (p i).c

def Across (A : Split C) (s : Bool) (p : Pos C → Triple Bool)
    (q : C → Triple Bool) (j : C) :=
  (A.link j).Respects s (p (j,0)).c (p (j,1)).c (p (j,2)).c (q j).a (q j).b (q j).c

def Spanning (A : Split C) (s : Bool) : Prop :=
  ∀ (p : Pos C → Triple Bool) (q : C → Triple Bool),
    (∀ i, A.Inside s p i) → (∀ j, A.Across s p q j) →
    (∀ i, K4.Zero (p i).a (p i).b (p i).c) ∧
    (∀ j, K4.Zero (q j).a (q j).b (q j).c)

def numEdges [Fintype C] (A : Split C) (s : Bool) : ℕ :=
  (∑ i, (A.box i).edgeCount s) + ∑ j, (A.link j).edgeCount s

/-- Connectedness by cuts, together with the edge count (vertices minus one). -/
def TwoTrees [Fintype C] (A : Split C) : Prop :=
  ∀ s, A.Spanning s ∧ A.numEdges s = 4 * Fintype.card (Pos C)

/-- The cuts supported on a single triangle see its attachments contracted to r. -/
theorem link_spans (A : Split C) (h : ∀ s, A.Spanning s) (j : C) : (A.link j).Both := by
  classical
  intro s x y z hr
  let p := fun _ : Pos C => nilBits
  let q := fun k : C => if k = j then Triple.mk x y z else nilBits
  have hi : ∀ i, A.Inside s p i := by simp [Inside,K4.Respects,p,nilBits]
  have ha (k) : A.Across s p q k := by
    by_cases hk : k = j
    · subst k
      simpa [Across,p,q,nilBits] using hr
    · simp [Across,p,q,hk,nilBits,K4.Respects]
  simpa [q] using (h s p q hi ha).2 j

/-- Conversely a cut on a local K4 extends through every triangle,
since both contracted sides of each triangle span. -/
theorem box_spans (A : Split C) (h : ∀ s, A.Spanning s) (i : Pos C) : (A.box i).Both := by
  classical
  intro s x y z hr
  let p := fun k : Pos C => if k = i then Triple.mk x y z else nilBits
  have hi (k) : A.Inside s p k := by
    by_cases hk : k = i
    · subst k
      simpa [Inside,p] using hr
    · simp [Inside,p,hk,nilBits,K4.Respects]
  have hl (j : C) := (A.link j).extend (A.link_spans h j) s
    (p (j,0)).c (p (j,1)).c (p (j,2)).c
  choose a b c habc using hl
  let q := fun j => Triple.mk (a j) (b j) (c j)
  simpa [p] using (h s p q hi habc).1 i

theorem twoTrees_iff [Fintype C] (A : Split C) :
    A.TwoTrees ↔ (∀ i, (A.box i).Both) ∧ (∀ j, (A.link j).Both) := by
  constructor
  · intro h
    exact ⟨A.box_spans (fun s => (h s).1),A.link_spans (fun s => (h s).1)⟩
  · rintro ⟨hb,hl⟩ s
    constructor
    · intro p q hi ha
      have hp (i) := hb i s _ _ _ (hi i)
      refine ⟨hp,fun j => hl j s _ _ _ ?_⟩
      have he (i) := (hp i).2.2
      simpa only [Across,he] using ha j
    · have h₁ (i) := K4.edgeCount_eq _ (hb i) s
      have h₂ (j) := K4.edgeCount_eq _ (hl j) s
      simp [numEdges,h₁,h₂,Pos,Fintype.card_prod]
      omega

end Split
end RotaSeries.P08.Columns
