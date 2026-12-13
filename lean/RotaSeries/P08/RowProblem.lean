module
public import RotaSeries.P08.RowReduction

/-! The two-row decision problem and its extra certificates.
For n vertices plus a root, an (n-1)-edge list is independent exactly
when one further edge can complete it to a spanning tree. -/
@[expose] public section
namespace RotaSeries.P08.Rows
open scoped Classical

structure Instance (L V : Type) where
  fixed : (L ⊕ Bool) → L → Arc V
  A : (L ⊕ Bool) → Arc V
  B : (L ⊕ Bool) → Arc V

namespace Instance
variable {L V : Type} (I : Instance L V)

def Complete : Prop :=
  ∃ σ τ : Equiv.Perm (L ⊕ Bool), ∀ t, TreePair (I.fixed t) (I.A (σ t)) (I.B (τ t))

def Pooled : Prop :=
  ∃ σ : Equiv.Perm ((L ⊕ Bool) ⊕ (L ⊕ Bool)),
    ∀ t, TreePair (I.fixed t) (Sum.elim I.A I.B (σ (.inl t))) (Sum.elim I.A I.B (σ (.inr t)))

def RankDropOne (t : L ⊕ Bool) : Prop :=
  ¬ TreePair (I.fixed t) (I.A t) (I.B t) ∧ ∃ e, TreePair (I.fixed t) e (I.B t)

structure Promised [Fintype V] [Fintype L] : Prop where
  size : Fintype.card V = Fintype.card L + 3
  frozen : ∀ i, crossesAll (fun t => I.fixed t i)
  rows : crossesAll I.A ∧ crossesAll I.B
  previous : ∃ t, I.RankDropOne t ∧ ∃ A₀, crossesAll A₀ ∧
    A₀ t ≠ I.A t ∧ (∀ u, u ≠ t → A₀ u = I.A u) ∧ ∀ u, TreePair (I.fixed u) (A₀ u) (I.B u)
  singles : ∀ t, (∃ b, TreePair (I.fixed t) (I.A t) b) ∧ (∃ a, TreePair (I.fixed t) a (I.B t))
  pooled : I.Pooled

lemma Promised.only_one [Fintype V] [Fintype L] {I : Instance L V} (h : I.Promised) :
    ∃! t, ¬ TreePair (I.fixed t) (I.A t) (I.B t) := by
  obtain ⟨t,b,A,_,_,fix,all⟩ := h.previous
  refine ⟨t,b.1,fun u hu => ?_⟩
  by_contra ne
  exact hu (by rw [← fix u ne];exact all u)

end Instance

variable {X C : Type} {F : Formula X C} {S : Cycles (label F)} {mark : Pos C → Centre}
variable {H : Panel C}

noncomputable def placed (H : Panel C) (A : Equiv.Perm (Pos C))
    (B : C → Equiv.Perm (Fin 3)) : Instance (Leaf C) (Vtx (Leaf C)) :=
  ⟨H,moveA C ∘ put A,moveB C ∘ put (Equiv.prodCongrRight B)⟩

lemma shuffled (p : Equiv.Perm (Slot C)) (m : Slot C → Cell (Leaf C))
    (h : crossesAll m) : crossesAll (m ∘ p) := by
  intro c e
  apply h c
  intro u
  obtain ⟨t,rfl⟩ := p.surjective u
  exact e t

theorem placed_iff [Fintype C] (h : Ready H (zone F S mark))
    (A : Equiv.Perm (Pos C)) (B : C → Equiv.Perm (Fin 3)) :
    (placed H A B).Complete ↔ ∃ v, Exact F v := by
  rw [exact_iff_fits _ S,← faithful h]
  constructor
  · rintro ⟨σ,τ,w⟩
    exact ⟨σ.trans (put A),τ.trans (put (Equiv.prodCongrRight B)),w⟩
  rintro ⟨σ,τ,w⟩
  refine ⟨σ.trans (put A).symm,τ.trans (put (Equiv.prodCongrRight B)).symm,fun t => ?_⟩
  simpa [placed,Function.comp_apply] using w t

lemma entry_l (A : Equiv.Perm (Pos C)) (B : C → Equiv.Perm (Fin 3)) (p : Pos C) :
    (placed H A B).A (occ p) = leafEdge (array A B (.inl p)) := by
  simp only [placed,Function.comp_apply,put_occ]
  rfl
lemma entry_r (A : Equiv.Perm (Pos C)) (B : C → Equiv.Perm (Fin 3)) (p : Pos C) :
    (placed H A B).B (occ p) = leafEdge (array A B (.inr p)) := by
  simp only [placed,Function.comp_apply,put_occ]
  rfl
lemma placed_rest (h : Ready H (zone F S mark))
    (A : Equiv.Perm (Pos C)) (B : C → Equiv.Perm (Fin 3))
    (t : Slot C) (nt : ∀ p, t ≠ occ p) :
    TreePair (H t) ((placed H A B).A t) ((placed H A B).B t) := by
  simp only [placed,Function.comp_apply,put_fix _ t nt]
  exact rest h _ nt

noncomputable def injectPos : Edge C → Slot C ⊕ Slot C := Sum.map occ occ

lemma pooled_lift {A : Equiv.Perm (Pos (Clause X C))} {B : Clause X C → Equiv.Perm (Fin 3)}
    {H : Panel (Clause X C)} {S : Cycles (label (encode F))}
    (h : Ready H (zone (encode F) S badge)) (ok : ∀ p, Solves (encode F) S (pooled (array A B)) p) :
    (placed H A B).Pooled := by
  let i := secondF X C
  let j := firstF X C
  let Q := Equiv.swap (Sum.inl (occ i)) (Sum.inr (occ j))
  let R := Equiv.swap (Sum.inl i) (Sum.inr j)
  let I := placed H A B
  have inj : Function.Injective (@injectPos (Clause X C)) := by
    rintro (x|x) (y|y) e <;> simp [injectPos,occ] at e ⊢ <;> exact e
  have commute (a : Edge (Clause X C)) : Q (injectPos a) = injectPos (R a) := by
    change Equiv.swap (injectPos (.inl i)) (injectPos (.inr j)) _ = _
    by_cases e : a = .inl i
    · rw [e,Equiv.swap_apply_left,show R (.inl i) = .inr j from Equiv.swap_apply_left _ _]
    by_cases e' : a = .inr j
    · rw [e',Equiv.swap_apply_right,show R (.inr j) = .inl i from Equiv.swap_apply_right _ _]
    rw [Equiv.swap_apply_of_ne_of_ne (inj.ne e) (inj.ne e'),show R a = a from
      Equiv.swap_apply_of_ne_of_ne e e']
  have lab (a : Edge (Clause X C)) : Sum.elim I.A I.B (Q (injectPos a)) =
      leafEdge (pooled (array A B) a) := by
    rw [commute]
    change _ = leafEdge (array A B (R a))
    cases R a with
    | inl p => exact entry_l A B p
    | inr p => exact entry_r A B p
  refine ⟨Q,fun t => ?_⟩
  by_cases ht : ∃ p, t = occ p
  · obtain ⟨p,rfl⟩ := ht
    change TreePair (H (occ p)) (Sum.elim I.A I.B (Q (injectPos (.inl p))))
      (Sum.elim I.A I.B (Q (injectPos (.inr p))))
    rw [lab,lab]
    exact (occurrence h p _ _).mpr (ok p)
  have nt := not_exists.mp ht
  have e1 : Q (.inl t) = .inl t := Equiv.swap_apply_of_ne_of_ne (by simp [nt i]) (by simp)
  have e2 : Q (.inr t) = .inr t := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [nt j])
  rw [e1,e2]
  exact placed_rest h A B t nt
end RotaSeries.P08.Rows
