module

public import RotaSeries.P08.Rows

/-! The supplied defective solution and its two repairs in the contracted columns. -/

@[expose] public section

namespace RotaSeries.P08

variable {X C P : Type}

theorem Cycles.with_step {label : P → X} (S : Cycles label)
    (j i : P) (he : label i = label j) (hne : j ≠ i) :
    ∃ T : Cycles label, T.next j = i := by
  classical
  let σ := Equiv.swap (S.next j) i
  have hs (k : P) : label (σ k) = label k := by
    unfold σ
    rw [Equiv.swap_apply_def]
    split
    · subst k
      exact he.trans (S.keep j).symm
    · split
      · subst k
        exact (S.keep j).trans he.symm
      · rfl
  have hh (x : X) : σ '' {p | label p = x} = {p | label p = x} := by
    ext p
    change (∃ k, label k = x ∧ σ k = p) ↔ label p = x
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact (hs _).trans hk
    · exact fun hp => ⟨σ.symm p,by rw [← hs (σ.symm p),σ.apply_symm_apply,hp],σ.apply_symm_apply p⟩
  have hc (x : X) := (S.cyc x).conj (g := σ)
  simp only [hh] at hc
  refine ⟨⟨fun x => σ * S.perm x * σ⁻¹,hc,S.repeated⟩,?_⟩
  have hj : σ⁻¹ j = j := by
    change (Equiv.swap _ _).symm j = _
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (S.moves j).symm hne
  change σ (S.perm (label j) (σ⁻¹ j)) = i
  rw [hj]
  exact Equiv.swap_apply_left _ _

namespace Rows

open scoped Classical

abbrev Edge (C : Type) := Pos C ⊕ Pos C

/-- The component of a leaf in an occurrence column, after contraction.
None denotes the central component z. The other two are alpha and beta. -/
noncomputable def link (F : Formula X C) (S : Cycles (label F)) (p : Pos C) :
    Edge C → Option Bool
  | .inl r =>
      if r = p ∨ r = S.next p then some (literal F p (decide (r = S.next p))) else none
  | .inr r => if r.1 = p.1 then some (decide (r.2 ≠ 0)) else none

def spans (a b : Option Bool) := ∃ x y, a = some x ∧ b = some y ∧ x ≠ y

def Solves (F : Formula X C) (S : Cycles (label F)) (E : Equiv.Perm (Edge C)) (p : Pos C) :=
  spans (link F S p (E (.inl p))) (link F S p (E (.inr p)))

def array (A : Equiv.Perm (Pos C)) (B : C → Equiv.Perm (Fin 3)) : Equiv.Perm (Edge C) :=
  Equiv.sumCongr A (Equiv.prodCongrRight B)

private theorem slot (b : Bool) (r : Fin 3) : b ≠ decide (r ≠ 0) ↔ (b = true ↔ r = 0) := by
  cases b <;> fin_cases r <;> decide

theorem solves_iff (F : Formula X C) (S : Cycles (label F))
    (A : Equiv.Perm (Pos C)) (B : C → Equiv.Perm (Fin 3)) (j : C) (k : Fin 3)
    (ha : A (j,k) = (j,k) ∨ A (j,k) = S.next (j,k)) :
    Solves F S (array A B) (j,k) ↔
      (literal F (j,k) (decide (A (j,k) = S.next (j,k))) = true ↔ B j k = 0) := by
  change spans (link F S (j,k) (.inl (A (j,k)))) (link F S (j,k) (.inr (j,B j k))) ↔ _
  simp only [link,ha, ↓reduceIte]
  have hh (x y : Bool) : spans (some x) (some y) ↔ x ≠ y := by simp [spans]
  rw [hh,slot]

def firstF (X C : Type) : Pos (Clause X C) := (.mark,1)
def secondF (X C : Type) : Pos (Clause X C) := (.mark,2)

noncomputable def pooled (E : Equiv.Perm (Edge (Clause X C))) : Equiv.Perm (Edge (Clause X C)) :=
  (Equiv.swap (Sum.inl (secondF X C)) (Sum.inr (firstF X C))).trans E

/-- The central edge beta-alpha, paired with z-alpha, crosses every
nonconstant rooted cut. It replaces the repeated z-alpha link. -/
theorem old_spans :
    ∀ a b : Bool, (b = a) → (false = a) → a = false ∧ b = false := by decide

def Witness (F : Formula X C) (S : Cycles (label (encode F)))
    (A : Equiv.Perm (Pos (Clause X C))) (B : Clause X C → Equiv.Perm (Fin 3)) :=
  let i := secondF X C
  let E := array A B
  A i = i ∧
  (∀ p, p ≠ i → Solves (encode F) S E p) ∧
  link (encode F) S i (E (.inl i)) = some false ∧
  link (encode F) S i (E (.inr i)) = some false ∧
  ∀ p, Solves (encode F) S (pooled E) p

theorem witness [Fintype X] [Fintype C] (F : Formula X C) (S : Cycles (label (encode F)))
    (hs : S.next (firstF X C) = secondF X C) : ∃ A B, Witness F S A B := by
  classical
  let i := secondF X C
  let j := firstF X C
  have hij : i ≠ j := by simp [i,j,secondF,firstF]
  obtain ⟨v,hy,hf,hv⟩ := near F
  let A := Equiv.ofBijective (S.pick v) (S.pick_bijective v)
  have hB (c : Clause X C) : ∃ b : Equiv.Perm (Fin 3),
      (c = .mark → b = Equiv.swap 2 0) ∧
      (c ≠ .mark → ∀ k, (values (encode F) v c).get k = true ↔ b k = 0) := by
    by_cases hc : c = .mark
    · exact ⟨Equiv.swap 2 0,fun _ => rfl,fun h => (h hc).elim⟩
    · obtain ⟨b,hb⟩ := (one_iff_permutation (values (encode F) v c)).mp (hv c hc)
      exact ⟨b,fun h => (hc h).elim,fun _ => hb⟩
  choose B hB using hB
  let E := array A B
  have eb := (hB .mark).1 rfl
  have good (p) (hp : p ≠ i) : Solves (encode F) S E p := by
    obtain ⟨c,k⟩ := p
    have ha : A (c,k) = (c,k) ∨ A (c,k) = S.next (c,k) := by
      change S.pick v (c,k) = (c,k) ∨ S.pick v (c,k) = S.next (c,k)
      unfold Cycles.pick
      split <;> simp
    rw [solves_iff _ _ A B c k ha, test _ S v A (fun _ => rfl)]
    by_cases hc : c = .mark
    · subst c
      rw [eb]
      fin_cases k
      · change v Var.y = true ↔ Equiv.swap (2 : Fin 3) 0 0 = 0
        rw [hy]
        decide
      · change v Var.f = true ↔ Equiv.swap (2 : Fin 3) 0 1 = 0
        rw [hf]
        decide
      · exact (hp rfl).elim
    · exact (hB c).2 hc k
  have ai : A i = i := by
    change (if v Var.f then S.next i else i) = i
    rw [hf]
    rfl
  have aj : A j = j := by
    change (if v Var.f then S.next j else j) = j
    rw [hf]
    rfl
  have ea : E (.inl i) = .inl i := congrArg Sum.inl ai
  have ec : E (.inl j) = .inl j := congrArg Sum.inl aj
  have eb₁ : E (.inr i) = .inr (.mark,0) := by
    change Sum.inr (α := Pos (Clause X C)) (Clause.mark,B .mark 2) = Sum.inr (Clause.mark,0)
    rw [eb]
    rfl
  have eb₂ : E (.inr j) = .inr j := by
    change Sum.inr (α := Pos (Clause X C)) (Clause.mark,B .mark 1) = Sum.inr (Clause.mark,1)
    rw [eb]
    rfl
  have li : link (encode F) S i (.inl i) = some false := by
    simp [link,(S.moves i).symm]
    rfl
  have lj : link (encode F) S j (.inl j) = some false := by
    simp [link,(S.moves j).symm]
    rfl
  have bi : link (encode F) S i (.inr (.mark,0)) = some false := by
    simp [link,i,secondF]
  refine ⟨A,B,ai,good,?_,?_,?_⟩
  · exact (congrArg (link (encode F) S i) ea).trans li
  · exact (congrArg (link (encode F) S i) eb₁).trans bi
  · intro p
    change Solves (encode F) S (pooled E) p
    unfold Solves
    by_cases hpi : p = i
    · subst p
      have bj : link (encode F) S i (.inr j) = some true := by
        simp [link,i,j,firstF,secondF]
      change spans (link _ _ i (E (Equiv.swap (.inl i) (.inr j) (.inl i))))
        (link _ _ i (E (Equiv.swap (.inl i) (.inr j) (.inr i))))
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hij]),eb₂,eb₁,bj,bi]
      exact ⟨true,false,rfl,rfl,by decide⟩
    by_cases hpj : p = j
    · subst p
      have la : link (encode F) S j (.inl i) = some true := by
        have e : S.next j = i := hs
        simp [link,e]
        rfl
      change spans (link _ _ j (E (Equiv.swap (.inl i) (.inr j) (.inl j))))
        (link _ _ j (E (Equiv.swap (.inl i) (.inr j) (.inr j))))
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (by simp [hij.symm]) (by simp),ec,ea,lj,la]
      exact ⟨false,true,rfl,rfl,by decide⟩
    change spans (link _ _ p (E (Equiv.swap (.inl i) (.inr j) (.inl p))))
      (link _ _ p (E (Equiv.swap (.inl i) (.inr j) (.inr p))))
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [hpi]) (by simp),
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hpj])]
    exact good p hpi

theorem reduction [Fintype X] [Fintype C] (F : Formula X C) :
    ∃ S : Cycles (label (encode F)),
      (SAT F ↔ ∃ A B, Fits (encode F) S A B) ∧ (∃ A B, Witness F S A B) := by
  obtain ⟨T⟩ := Cycles.exists_of_repeated (repeated F)
  obtain ⟨S,hs⟩ := T.with_step (firstF X C) (secondF X C) rfl
    (by simp [firstF,secondF])
  exact ⟨S,(sat_iff F).trans (exact_iff_fits _ S),witness F S hs⟩

end Rows
end RotaSeries.P08
