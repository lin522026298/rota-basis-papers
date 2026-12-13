module
public import RotaSeries.P08.RowProblem

/-! The full two-row reduction, including both supplied repairs. -/
@[expose] public section
namespace RotaSeries.P08.Rows
open scoped Classical
variable {X C : Type}

lemma old_local : Pair (some true,some false) (none,some false) := by
  intro c h k x y
  have a : c (some true) = c (some false) := h
  have b : c none = c (some false) := k
  have z : ∀ u : Centre, c u = c (some false) := by
    rintro (_|r)
    · exact b
    cases r
    · rfl
    exact a
  exact (z x).trans (z y).symm

lemma old_at (i : Pos C) (A : Equiv.Perm (Pos C)) (hai : A i = i)
    (t : Slot C) (ne : t ≠ occ i) :
    movable false (some i) (put A t) = moveA C (put A t) := by
  have e : put A t ≠ occ i := by
    have fix : put A (occ i) = occ i := by rw [put_occ,hai]
    exact fun h => ne ((put A).injective (h.trans fix.symm))
  generalize put A t = z at e ⊢
  rcases z with ⟨p,k⟩|b
  · by_cases h : k=0
    · have pn : p ≠ i := by intro g;exact e (by rw [g,h];rfl)
      simp [moveA,movable,h,pn.symm]
    simp [moveA,movable,h]
  rfl

theorem row_promises [Fintype X] [Fintype C] {F : Formula X C}
    {S : Cycles (label (encode F))} {H : Panel (Clause X C)}
    (h : Ready H (zone (encode F) S badge))
    {A : Equiv.Perm (Pos (Clause X C))} {B : Clause X C → Equiv.Perm (Fin 3)}
    (hw : Witness F S A B) : (placed H A B).Promised := by
  let i := secondF X C
  let t := occ i
  let cf := zone (encode F) S badge (i,0)
  let I := placed H A B
  let A₀ := movable false (some i) ∘ put A
  obtain ⟨hai,away,xa,xb,pooled⟩ := hw
  have ac : push (proj cf) (I.A t) = (none,some false) := by
    rw [show I.A t = _ from entry_l A B i,project_occ,xa]
  have bc : push (proj cf) (I.B t) = (none,some false) := by
    rw [show I.B t = _ from entry_r A B i,project_occ,xb]
  have old : push (proj cf) (A₀ t) = (some true,some false) := by
    have fix : A i = i := hai
    have eq : link (encode F) S i (.inl i) = some false := by
      change link (encode F) S i (.inl (A i)) = some false at xa
      rwa [fix] at xa
    simp only [A₀,t,Function.comp_apply,put_occ,fix]
    simp [movable,occ,index,push,proj,cf,zone,eq]
  have hf : Forest (H t) cf := h.1 _
  have before : TreePair (H t) (A₀ t) (I.B t) := by
    rw [collapse hf,old,bc]
    exact old_local
  have bad : ¬TreePair (H t) (I.A t) (I.B t) := by
    rw [collapse hf,ac,bc,pair_none]
    simp [spans]
  have ok : ∀ u, u ≠ t → TreePair (H u) (I.A u) (I.B u) := by
    intro u ne
    by_cases hp : ∃ p, u = occ p
    · obtain ⟨p,rfl⟩ := hp
      rw [show I.A (occ p) = _ from entry_l A B p,show I.B (occ p) = _ from entry_r A B p]
      exact (occurrence h _ _ _).mpr (away p (fun e => ne (congrArg occ e)))
    exact placed_rest h _ _ _ (not_exists.mp hp)
  have oe : ∀ u, u ≠ t → A₀ u = I.A u := fun u hu => old_at i A hai u hu
  refine ⟨?_,h.2.2,⟨shuffled _ _ (moving_tree _ _),shuffled _ _ second_tree⟩,
    ⟨t,⟨bad,A₀ t,before⟩,A₀,shuffled _ _ (moving_tree _ _),?_,oe,?_⟩,?_,pooled_lift h pooled⟩
  · simp [Vtx,Centre,Nat.add_comm]
  · intro e
    apply bad
    rw [← show A₀ t = I.A t from e]
    exact before
  · intro u
    by_cases e : u = t
    · subst u; exact before
    change TreePair (H u) (A₀ u) (I.B u)
    rw [oe _ e]
    exact ok _ e
  intro u
  by_cases e : u = t
  · subst u
    refine ⟨⟨A₀ t,?_⟩,⟨A₀ t,before⟩⟩
    change TreePair (H t) (I.A t) (A₀ t)
    rw [collapse hf,ac,old]
    exact old_local.symm
  exact ⟨⟨I.B u,ok u e⟩,⟨I.A u,ok u e⟩⟩

/-- Every choice satisfying the elementary construction conditions
has the promised behaviour, independently of satisfiability. -/
theorem reduce_with_choices [Fintype X] [Fintype C] (F : Formula X C)
    {S : Cycles (label (encode F))} {H : Panel (Clause X C)}
    (h : Ready H (zone (encode F) S badge))
    {A : Equiv.Perm (Pos (Clause X C))} {B : Clause X C → Equiv.Perm (Fin 3)}
    (hw : Witness F S A B) :
    (placed H A B).Promised ∧ (SAT F ↔ (placed H A B).Complete) :=
  ⟨row_promises h hw,(sat_iff F).trans (placed_iff h A B).symm⟩

theorem two_rows [Fintype X] [Fintype C] (F : Formula X C) :
    ∃ I : Instance (Leaf (Clause X C)) (Vtx (Leaf (Clause X C))),
      I.Promised ∧ (SAT F ↔ I.Complete) := by
  obtain ⟨S,_,A,B,hw⟩ := reduction F
  obtain ⟨H,h⟩ := panel_exists F S
  exact ⟨_,reduce_with_choices F h hw⟩

def order (X C : Type) [Fintype X] [Fintype C] :=
  12*Fintype.card X + 180*Fintype.card C + 38

theorem dimensions (X C : Type) [Fintype X] [Fintype C] :
    Fintype.card (Vtx (Leaf (Clause X C))) = order X C + 1 ∧
    Fintype.card (Slot (Clause X C)) = order X C ∧
    Fintype.card (Leaf (Clause X C)) = order X C - 2 ∧
    Fintype.card (Slot (Clause X C) × Slot (Clause X C)) = (order X C)^2 := by
  have sz : Fintype.card (Leaf (Clause X C)) + 2 = order X C := by
    rw [show Fintype.card (Leaf (Clause X C)) = Fintype.card (Clause X C) * 3 * 4 by simp [Leaf,Pos],
      ← Fintype.card_congr (Clause.proxyTypeEquiv X C)]
    simp [Fintype.card_sum,← Fintype.card_congr (Var.proxyTypeEquiv X C),order]
    omega
  simp only [Vtx,Centre,Slot,Fintype.card_sum,Fintype.card_option,Fintype.card_bool,pow_two]
  exact ⟨by omega,sz,by omega,by rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,sz]⟩

theorem size_bound (X C : Type) [Fintype X] [Fintype C] :
    Fintype.card (Slot (Clause X C) × Slot (Clause X C)) ≤
      (180 * (Fintype.card X + Fintype.card C + 1))^2 := by
  rw [(dimensions X C).2.2.2,Nat.pow_two,Nat.pow_two]
  have h : order X C ≤ 180 * (Fintype.card X + Fintype.card C + 1) := by unfold order;omega
  exact Nat.mul_le_mul h h
end RotaSeries.P08.Rows
