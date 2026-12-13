module
public import RotaSeries.P08.RowForest
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Equiv.Basic

/-! Three-centre forests and the fixed subarray. -/
@[expose] public section
namespace RotaSeries.P08.Rows
open scoped Classical
variable {L I : Type}

abbrev Vtx (L : Type) := Centre ⊕ L
abbrev Cell (L : Type) := Arc (Vtx L)
def proj (f : L → Centre) : Vtx L → Centre := Sum.elim id f
def star (f : L → Centre) (l : L) : Cell L := (.inl (f l),.inr l)
def inner : Option L → Vtx L
  | none => .inl none
  | some l => .inr l

def Forest (H : I → Cell L) (f : L → Centre) : Prop :=
  ∀ c : Vtx L → Bool, (∀ i, joins c (H i)) ↔ ∀ l, c (.inr l) = c (.inl (f l))

def TreePair {V : Type} (H : I → Arc V) (a b : Arc V) : Prop :=
  ∀ c : V → Bool, (∀ i, joins c (H i)) → joins c a → joins c b → ∀ x y, c x = c y

def Pair (a b : Arc Centre) : Prop :=
  ∀ c : Centre → Bool, joins c a → joins c b → ∀ x y, c x = c y

theorem collapse {H : I → Cell L} {f : L → Centre} (hf : Forest H f) (a b : Cell L) :
    TreePair H a b ↔ Pair (push (proj f) a) (push (proj f) b) := by
  constructor
  · intro h c u v x y
    exact h (c ∘ proj f) ((hf _).mpr (fun _ => rfl)) u v (.inl x) (.inl y)
  intro h c g u v
  let k := fun x => c (.inl x)
  have eq (z) : k (proj f z) = c z := by
    cases z with
    | inl z => rfl
    | inr z => exact ((hf c).mp g z).symm
  have lift (e : Cell L) (he : joins c e) : joins k (push (proj f) e) :=
    (eq e.1).trans (he.trans (eq e.2).symm)
  intro x y
  exact (eq x).symm.trans ((h k (lift a u) (lift b v) _ _).trans (eq y))

lemma Pair.left {a b : Arc Centre} (h : Pair a b) : a.1 ≠ a.2 := by
  intro eq
  by_cases e : b.1 = none ∨ b.2 = none
  · have aux : ∀ x y : Centre, ∃ z : Centre, z ≠ x ∧ z ≠ y := by decide
    obtain ⟨z,hx,hy⟩ := aux b.1 b.2
    have w := h (fun i => decide (i=z)) (by simp [joins,eq])
      (by simp [joins,hx.symm,hy.symm]) z b.1
    simp [hx.symm] at w
  have t := h (fun i => decide (i=none)) (by simp [joins,eq])
    (by simp [joins,(not_or.mp e).1,(not_or.mp e).2]) none (some true)
  simp at t

lemma Pair.symm {a b : Arc Centre} (h : Pair a b) : Pair b a :=
  fun c x y => h c y x

lemma pair_none (a b : Centre) : Pair (none,a) (none,b) ↔ spans a b := by
  constructor
  · intro h
    have p : none ≠ a := h.left
    have q : none ≠ b := h.symm.left
    have ne : a ≠ b := by
      rintro rfl
      obtain ⟨z,hz⟩ : ∃ z : Bool, some z ≠ a := by cases a with
        | none => exact ⟨true,by simp⟩
        | some r => exact ⟨!r,by cases r <;>decide⟩
      have w := h (fun i => decide (i=some z)) (by simp [joins,hz.symm])
        (by simp [joins,hz.symm]) (some z) none
      simp at w
    cases a <;> cases b <;> simp_all [spans]
  rintro ⟨x,y,rfl,rfl,ne⟩ c h k i j
  have eq : ∀ l : Centre, c none = c l := by
    rintro (_|z)
    · rfl
    have : z=x ∨ z=y := by cases x <;> cases y <;> cases z <;> simp_all
    rcases this with rfl|rfl
    · exact h
    exact k
  exact (eq _).symm.trans (eq _)

lemma pair_good : Pair (some true,none) (some false,none) := by
  exact fun c h k => (pair_none (some true) (some false)).mpr
    ⟨true,false,rfl,rfl,by decide⟩ c (Eq.symm h) (Eq.symm k)

lemma tree_pair_permute {V : Type} {H : I → Arc V} {a b : Arc V}
    (h : TreePair H a b) (e : Equiv.Perm I) : TreePair (H ∘ e) a b := by
  intro c hc
  apply h c
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hc j

def Ready (H : (L ⊕ Bool) → L → Cell L) (g : L → L → Centre) : Prop :=
   (∀ t, Forest (H (.inl t)) (g t)) ∧
   (∀ b, Forest (H (.inr b)) (fun _ => none)) ∧
   ∀ i, crossesAll (fun t => H t i)

theorem fixed_grid [Fintype L] (g : L → L → Centre) (row : L → Equiv.Perm L)
    (latin : ∀ t, Function.Bijective (fun i => row i t))
    (supply : ∀ i b, ∃ t, g t (row i t) = some b) :
    ∃ H, Ready H g := by
  classical
  let r : L → Option L → Centre := fun i l => proj (fun x => g ((row i).symm x) x) (inner l)
  have surj (i : L) : Function.Surjective (r i) := by
    rintro (_|b)
    · exact ⟨none,rfl⟩
    obtain ⟨t,h⟩ := supply i b
    exact ⟨some (row i t),by simp [r,proj,inner,h]⟩
  obtain ⟨W,hW,ok⟩ := build_two r surj (by simp)
  let H : (L ⊕ Bool) → L → Cell L := Sum.elim (fun t i => star (g t) (row i t))
    (fun b i => push inner (W b i))
  refine ⟨H,?_,?_,?_⟩
  · intro t c
    constructor
    · intro h l
      obtain ⟨i,rfl⟩ := (latin t).surjective l
      exact (h i).symm
    intro h i
    exact (h _).symm
  · intro b c
    constructor
    · intro h l
      exact hW b (c ∘ inner) h (some l) none
    intro h i
    have w : ∀ x, c (inner x) = c (.inl none) := by rintro (_|x);exact rfl;exact h x
    exact (w _).trans (w _).symm
  intro i c h
  let k := fun x => c (.inl x)
  have eq (l) : c (.inr l) = k (g ((row i).symm l) l) := by
    have w : c (.inr (row i ((row i).symm l))) =
        c (.inl (g ((row i).symm l) (row i ((row i).symm l)))) := (h (.inl ((row i).symm l))).symm
    simpa [k] using w
  have z : ∀ x, c (inner x) = k (r i x) := by rintro (_|x);exact rfl;exact eq x
  have all := ok i k (fun b => (z _).symm.trans ((h (.inr b)).trans (z _)))
  have final : ∀ x, c x = k none := by
    rintro (x|x)
    · exact all x none
    exact (eq x).trans (all _ none)
  exact fun x y => (final x).trans (final y).symm
end RotaSeries.P08.Rows
