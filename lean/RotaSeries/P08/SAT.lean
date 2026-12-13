module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases

/-!
Boolean encodings used in both reductions. Clause indices are distinct even when
two triples have the same entries. All auxiliary variables have explicit names.
-/

@[expose] public section

namespace RotaSeries.P08

/-- A position-indexed triple. The entries need not be distinct. -/
structure Triple (X : Type) where
  a : X
  b : X
  c : X

def Triple.get {X : Type} (t : Triple X) : Fin 3 → X
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c

abbrev Lit (X : Type) := X × Bool
abbrev Formula (X C : Type) := C → Triple (Lit X)

/-- The second component is true for a negated variable. -/
def val {X : Type} (v : X → Bool) (l : Lit X) := if l.2 then !(v l.1) else v l.1

def SAT {X C : Type} (F : Formula X C) :=
  ∃ v : X → Bool, ∀ i, (val v (F i).a || val v (F i).b || val v (F i).c) = true

def one (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

def NAE (a b c : Bool) : Bool := (a != b) || (b != c)

def Exact {X C : Type} (F : Formula X C) (v : X → Bool) :=
  ∀ i, one (val v (F i).a) (val v (F i).b) (val v (F i).c) = true

def Good {X C : Type} (F : C → Triple X) (v : X → Bool) (i : C) :=
  NAE (v (F i).a) (v (F i).b) (v (F i).c) = true

def Colourable {X C : Type} (F : C → Triple X) := ∃ v : X → Bool, ∀ i, Good F v i

variable {X C : Type}

namespace Rows

inductive Var (X C : Type) where
  | orig (x : X)
  | y | f
  | p0 (i : C) | p1 (i : C) | p2 (i : C) | p3 (i : C)
  | u (i : C)
  | w0 (i : C) | w1 (i : C) | w2 (i : C) | w3 (i : C)
  deriving Fintype

inductive Clause (X C : Type) where
  | group (i : C) (k : Fin 6)
  | pad (x : Var X C)
  | mark
  deriving Fintype

open Var

def neg (l : Lit X) : Lit (Var X C) := (orig l.1, !l.2)

def encode (F : Formula X C) : Formula (Var X C) (Clause X C)
  | .mark => ⟨(y,false), (f,false), (f,false)⟩
  | .pad x => ⟨(x,false), (x,true), (f,false)⟩
  | .group i 0 => ⟨(p0 i,false), (p1 i,false), (u i,false)⟩
  | .group i 1 => ⟨(u i,true), (p2 i,false), (p3 i,false)⟩
  | .group i 2 => ⟨(p0 i,false), (y,false), (w0 i,false)⟩
  | .group i 3 => ⟨(p1 i,false), neg (F i).a, (w1 i,false)⟩
  | .group i 4 => ⟨(p2 i,false), neg (F i).b, (w2 i,false)⟩
  | .group i 5 => ⟨(p3 i,false), neg (F i).c, (w3 i,false)⟩

private theorem val_neg (v : Var X C → Bool) (l : Lit X) :
    val v (neg l) = !val (fun x => v (orig x)) l := by
  obtain ⟨x, b⟩ := l
  cases b <;> simp [val, neg]

private theorem force : ∀ a b, one a b b = true → a = true ∧ b = false := by decide

private theorem forbid : ∀ p a w, one p (!a) w = true → p = true → a = true := by decide

private theorem choose4 : ∀ p q r s t, one p q t = true → one (!t) r s = true →
    p = true ∨ q = true ∨ r = true ∨ s = true := by decide

theorem sound (F : Formula X C) (v : Var X C → Bool) (h : Exact (encode F) v) :
    SAT F := by
  have hy := (force _ _ (show one (v y) (v f) (v f) = true from h .mark)).1
  let z := fun x => v (orig x)
  refine ⟨z, fun i => ?_⟩
  have h0 : one (v (p0 i)) (v y) (v (w0 i)) = true := h (.group i 2)
  have h1 : one (v (p1 i)) (val v (neg (F i).a)) (v (w1 i)) = true := h (.group i 3)
  have h2 : one (v (p2 i)) (val v (neg (F i).b)) (v (w2 i)) = true := h (.group i 4)
  have h3 : one (v (p3 i)) (val v (neg (F i).c)) (v (w3 i)) = true := h (.group i 5)
  rw [val_neg] at h1 h2 h3
  simp only [Bool.or_eq_true]
  rcases choose4 (v (p0 i)) (v (p1 i)) (v (p2 i)) (v (p3 i)) (v (u i))
    (h (.group i 0)) (h (.group i 1)) with hp|hp|hp|hp
  · simp [one, hy, hp] at h0
  · exact Or.inl (Or.inl (forbid _ _ _ h1 hp))
  · exact Or.inl (Or.inr (forbid _ _ _ h2 hp))
  · exact Or.inr (forbid _ _ _ h3 hp)

/-- With y true select the first true input, with y false select p0. -/
def extend (F : Formula X C) (z : X → Bool) (sel : Bool) : Var X C → Bool
  | orig x => z x
  | y => sel
  | f => false
  | p0 _ => !sel
  | p1 i => sel && val z (F i).a
  | p2 i => sel && !val z (F i).a && val z (F i).b
  | p3 i => sel && !val z (F i).a && !val z (F i).b && val z (F i).c
  | u i => sel && !val z (F i).a
  | w0 _ => false
  | w1 i => !sel && val z (F i).a
  | w2 i => (!sel || val z (F i).a) && val z (F i).b
  | w3 i => (!sel || val z (F i).a || val z (F i).b) && val z (F i).c

private theorem groupTable : ∀ a b c t : Bool, (t = true → (a || b || c) = true) →
    one (!t) (t && a) (t && !a) = true ∧
    one (!(t && !a)) (t && !a && b) (t && !a && !b && c) = true ∧
    one (!t) t false = true ∧
    one (t && a) (!a) (!t && a) = true ∧
    one (t && !a && b) (!b) ((!t || a) && b) = true ∧
    one (t && !a && !b && c) (!c) ((!t || a || b) && c) = true := by decide

private theorem extend_group (F : Formula X C) (z : X → Bool) (sel : Bool) (i : C)
    (h : sel = true → (val z (F i).a || val z (F i).b || val z (F i).c) = true)
    (k : Fin 6) :
    let v := extend F z sel
    let t := encode F (.group i k)
    one (val v t.a) (val v t.b) (val v t.c) = true := by
  have hn (l : Lit X) : val (extend F z sel) (neg l) = !val z l := val_neg _ _
  have H := groupTable _ _ _ _ h
  fin_cases k
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · change one _ (val (extend F z sel) (neg (F i).a)) _ = true
    rw [hn]
    exact H.2.2.2.1
  · change one _ (val (extend F z sel) (neg (F i).b)) _ = true
    rw [hn]
    exact H.2.2.2.2.1
  · change one _ (val (extend F z sel) (neg (F i).c)) _ = true
    rw [hn]
    exact H.2.2.2.2.2




theorem complete (F : Formula X C) (h : SAT F) : ∃ v, Exact (encode F) v := by
  obtain ⟨z,hz⟩ := h
  refine ⟨extend F z true, ?_⟩
  intro j
  cases j with
  | mark => rfl
  | pad x =>
      change one (extend F z true x) (!(extend F z true x)) false = true
      cases extend F z true x <;> rfl
  | group i k => exact extend_group F z true i (fun _ => hz i) k

theorem sat_iff (F : Formula X C) : SAT F ↔ ∃ v, Exact (encode F) v :=
  ⟨complete F, fun ⟨v,h⟩ => sound F v h⟩

/-- One explicit defect, with all three of its positions false. -/
theorem near (F : Formula X C) :
    ∃ v : Var X C → Bool, v y = false ∧ v f = false ∧
      ∀ i, i ≠ .mark → let t := encode F i; one (val v t.a) (val v t.b) (val v t.c) = true := by

  let z := fun _ : X => false
  refine ⟨extend F z false, rfl, rfl, ?_⟩
  intro j hj
  cases j with
  | mark => exact (hj rfl).elim
  | pad x =>
      change one (extend F z false x) (!(extend F z false x)) false = true
      cases extend F z false x <;> rfl
  | group i k => exact extend_group F z false i (by simp) k

end Rows
end RotaSeries.P08
