module

public import RotaSeries.P08.PaddingBridge

/-!
The actual array uses edge labels (colour, head). Each cell in a column
of the array selects one head for its given colour. Thus every column has
as many labelled edges as nonroot vertices, and its tree test is exactly
the rooted cut condition. Parallel occurrences retain separate labels.
-/

@[expose] public section

namespace RotaSeries.P08.Columns.Padded

open Shifts

variable {C J X : Type}

abbrev Square (C J : Type) := J → Head C → Head C

def ColumnTree (σ : Equiv.Perm (Pos C)) (f : Head C → Head C) :=
  ∀ b : Option (Head C) → Bool, b none = false →
    (∀ a, b (some (f a)) = b (tail σ a (f a))) → ∀ x, b (some x) = false

def Solution (σ : Equiv.Perm (Pos C)) (b : Square C J) :=
  (∀ a, Function.Bijective (fun j => b j a)) ∧ ∀ j, ColumnTree σ (b j)

abbrev Col (C : Type) [Fintype C] := Fixed C ⊕ Bool

variable [Fintype C] {σ : Equiv.Perm (Pos C)} {g : Fixed C → Equiv.Perm (Head C)}

theorem col_card : Fintype.card (Col C) = Fintype.card (Head C) := by
  simp [Col,Fixed,Fintype.card_sum]


/-- Filling the two unprescribed columns. -/
def fill (g : Fixed C → Equiv.Perm (Head C)) (f : Square C Bool) : Square C (Col C)
  | .inl j => g j
  | .inr s => f s

def Frozen (σ : Equiv.Perm (Pos C)) (g : Fixed C → Equiv.Perm (Head C)) :=
  ∃ b : Square C (Col C), Solution σ b ∧ ∀ j a, b (.inl j) a = g j a

theorem Stars.column (h : Stars σ g) (j : Fixed C) : ColumnTree σ (g j) := by
  intro b h0 hb x
  let a := (g j).symm x
  have e := (hb a).trans (congrArg b (h.star j a))
  simpa [a,h0] using e

theorem Stars.unused (h : Stars σ g) (a : Head C) (k : Bool) (j : Fixed C) :
    g j a ≠ leg σ a k := by
  have e := ((h a).2 _).mpr ⟨j,rfl⟩
  cases k
  · exact e.1
  · exact e.2

omit [Fintype C] in
theorem SplitPairs.bijective {d : Sides C} (hr : SplitPairs d) (a : Head C) :
    Function.Bijective (d a) := by
  apply Finite.injective_iff_bijective.mp
  rintro (_|_) (_|_) e
  · rfl
  · exact (hr a e).elim
  · exact ((hr a).symm e).elim
  · rfl

/-- A column choice is a legal row permutation exactly when the unused
label pairs are divided between the two free columns. -/
theorem rows_iff_pairs (hs : ∀ i, σ i ≠ i) (h : Stars σ g) (f : Square C Bool) :
    (∀ a, Function.Bijective (fun j => fill g f j a)) ↔
      ∃ d : Sides C, SplitPairs d ∧ ∀ a k, f (d a k) a = leg σ a k := by
  constructor
  · intro hr
    have hh (a k) : ∃ s, f s a = leg σ a k := by
      obtain ⟨j,he⟩ := (hr a).2 (leg σ a k)
      cases j with
      | inl j => exact (h.unused a k j he).elim
      | inr s => exact ⟨s,he⟩
    choose d hd using hh
    refine ⟨d,fun a e => ?_,hd⟩
    have e' := (hd a false).symm.trans ((congrArg (fun s => f s a) e).trans (hd a true))
    exact Bool.false_ne_true (leg_injective hs a e')
  · rintro ⟨d,hr,hd⟩ a
    have hf (s) : ∃ k, f s a = leg σ a k := by
      obtain ⟨k,rfl⟩ := (hr.bijective a).2 s
      exact ⟨k,hd a k⟩
    constructor
    · rintro (j|s) (l|t) he
      · exact congrArg Sum.inl ((h a).1 he)
      · obtain ⟨k,hk⟩ := hf t
        exact (h.unused a k j (he.trans hk)).elim
      · obtain ⟨k,hk⟩ := hf s
        exact (h.unused a k l (he.symm.trans hk)).elim
      · obtain ⟨k,rfl⟩ := (hr.bijective a).2 s
        obtain ⟨k',rfl⟩ := (hr.bijective a).2 t
        have eq := leg_injective hs a ((hd a k).symm.trans (he.trans (hd a k')))
        exact congrArg Sum.inr (congrArg (d a) eq)
    · intro x
      by_cases e : x = a
      · exact ⟨.inr (d a false),(hd a false).trans e.symm⟩
      by_cases e' : x = mate σ a
      · exact ⟨.inr (d a true),(hd a true).trans e'.symm⟩
      obtain ⟨j,hj⟩ := ((h a).2 x).mp ⟨e,e'⟩
      exact ⟨.inl j,hj⟩

omit [Fintype C] in
theorem tree_iff_connected {d : Sides C} (hr : SplitPairs d) {f : Square C Bool}
    (hd : ∀ a k, f (d a k) a = leg σ a k) (s : Bool) :
    ColumnTree σ (f s) ↔ Connected σ d s := by
  constructor
  · intro ht b h0 hb
    apply ht _ h0
    intro a
    obtain ⟨k,rfl⟩ := (hr.bijective a).2 s
    rw [hd]
    exact hb a k rfl
  · intro ht b h0 hb
    apply ht _ h0
    intro a k hk
    rw [← hd,hk]
    exact hb a

theorem frozen_iff_residual (hs : ∀ i, σ i ≠ i) (h : Stars σ g) :
    Frozen σ g ↔ ∃ d, SplitPairs d ∧ ∀ s, Connected σ d s := by
  constructor
  · rintro ⟨b,⟨hb,ht⟩,hfix⟩
    let f := fun s => b (.inr s)
    have he : fill g f = b := by
      funext j a
      cases j with
      | inl j => exact (hfix j a).symm
      | inr s => rfl
    obtain ⟨d,hr,hd⟩ := (rows_iff_pairs hs h f).mp (by rw [he]; exact hb)
    exact ⟨d,hr,fun s => (tree_iff_connected hr hd s).mp (ht (.inr s))⟩
  · rintro ⟨d,hr,ht⟩
    let f : Square C Bool := fun s a =>
      leg σ a ((Equiv.ofBijective (d a) (hr.bijective a)).symm s)
    have hd (a k) : f (d a k) a = leg σ a k := by
      let p := Equiv.ofBijective (d a) (hr.bijective a)
      exact congrArg (leg σ a) (p.symm_apply_apply k)
    refine ⟨fill g f,⟨(rows_iff_pairs hs h f).mpr ⟨d,hr,hd⟩,?_⟩,fun _ _ => rfl⟩
    rintro (j|s)
    · exact h.column j
    · exact (tree_iff_connected hr hd s).mpr (ht s)

theorem frozen_iff_nae {F : C → Triple X} (S : Cycles (label F))
    (h : Stars (succPerm S) g) : Frozen (succPerm S) g ↔ Colourable F :=
  (frozen_iff_residual (succPerm_moves S) h).trans (colour_iff_residual S).symm

/-- The same labels can always be arranged as a complete array when no
columns are frozen. The inverse of each head-indexed matching gives a
colour-indexed column. -/
theorem unrestricted_array (σ : Equiv.Perm (Pos C)) :
    ∃ b : Square C (Col C), Solution σ b := by
  obtain ⟨f,hf,ht⟩ := unrestricted _ (pattern σ)
  let p := (Fintype.equivFinOfCardEq (α := Col C) (col_card (C := C)))
  let b : Square C (Col C) := fun j => (f (p j)).symm
  refine ⟨b,?_,?_⟩
  · intro a
    constructor
    · intro i j e
      apply p.injective
      apply (hf (b i a)).1
      change f (p i) (b i a) = f (p j) (b i a)
      change b i a = b j a at e
      rw [show f (p i) (b i a) = a from (f (p i)).apply_symm_apply a,e]
      exact ((f (p j)).apply_symm_apply a).symm
    · intro x
      obtain ⟨j,he⟩ := (hf x).2 a
      refine ⟨p.symm j,?_⟩
      change (f (p (p.symm j))).symm a = x
      rw [p.apply_symm_apply]
      exact ((f j).eq_symm_apply.mpr he).symm
  · intro j c hc he
    apply ht (p j) c hc
    intro x
    have hh := he (f (p j) x)
    rwa [show b j (f (p j) x) = x from (f (p j)).symm_apply_apply x] at hh

end RotaSeries.P08.Columns.Padded
