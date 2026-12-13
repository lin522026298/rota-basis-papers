module

public import RotaSeries.P08.SAT

/-!
Unsigned NAE instances with a single known defect. A fresh name is assigned
to each negation, including negations of auxiliary variables.
-/

@[expose] public section

namespace RotaSeries.P08.Columns

variable {X C : Type}

inductive Var (X C : Type) where
  | orig (x : X)
  | s | f
  | y (i : C)
  | z₁ (i : C)
  | z₂ (i : C)
  deriving Fintype

open Var

/-- None indexes the marked triple. Bool duplicates each unmarked triple. -/
abbrev Clause (X C : Type) := Option (Bool × (Var X C ⊕ C × Fin 4))

def liftLit (l : Lit X) : Lit (Var X C) := (orig l.1, l.2)

def encode (F : Formula X C) : Clause X C → Triple (Lit (Var X C))
  | none => ⟨(s,true), (f,false), (f,false)⟩
  | some (_, .inl x) => ⟨(x,false), (x,false), (x,true)⟩
  | some (_, .inr (i,0)) => ⟨(s,false), liftLit (F i).a, (z₁ i,false)⟩
  | some (_, .inr (i,1)) => ⟨(z₁ i,true), (y i,false), (f,false)⟩
  | some (_, .inr (i,2)) => ⟨(y i,true), liftLit (F i).b, (z₂ i,false)⟩
  | some (_, .inr (i,3)) => ⟨(z₂ i,true), liftLit (F i).c, (f,false)⟩

private theorem refSwitch : ∀ a b c, NAE a b c = true → NAE (!a) (!b) (!c) = true :=
  by decide

private theorem forceNeg : ∀ a b, NAE a a b = true → b = !a := by decide

private theorem forceSel : ∀ a, NAE (!a) false false = true → a = false := by decide

private theorem decode : ∀ a b c u v w : Bool, NAE false a v = true →
    NAE (!v) u false = true → NAE (!u) b w = true → NAE (!w) c false = true →
    (a || b || c) = true := by decide

theorem sound (F : Formula X C) (hc : Colourable (encode F)) : SAT F := by
  obtain ⟨v,hv⟩ : ∃ v : Lit (Var X C) → Bool, (∀ j, Good (encode F) v j) ∧
      v (f,false) = false := by
    obtain ⟨w,hw⟩ := hc
    cases hf : w (f,false) with
    | false => exact ⟨w,hw,hf⟩
    | true =>
      refine ⟨fun x => !(w x), ?_, by simp [hf]⟩
      exact fun i => refSwitch _ _ _ (hw i)
  obtain ⟨hv,hf⟩ := hv
  have hn (x : Var X C) : v (x,true) = !v (x,false) :=
    forceNeg _ _ (show NAE (v (x,false)) (v (x,false)) (v (x,true)) = true
      from hv (some (false, .inl x)))
  have hs : NAE (v (s,true)) (v (f,false)) (v (f,false)) = true := hv none
  rw [hn,hf] at hs
  have hsel := forceSel _ hs
  let z := fun x => v (orig x,false)
  have hl (l : Lit X) : v (liftLit l) = val z l := by
    obtain ⟨x,b⟩ := l
    cases b
    · rfl
    · exact hn (orig x)
  refine ⟨z, fun i => ?_⟩
  have h0 : NAE (v (s,false)) (v (liftLit (F i).a)) (v (z₁ i,false)) = true :=
    hv (some (false, .inr (i,0)))
  have h1 : NAE (v (z₁ i,true)) (v (y i,false)) (v (f,false)) = true :=
    hv (some (false, .inr (i,1)))
  have h2 : NAE (v (y i,true)) (v (liftLit (F i).b)) (v (z₂ i,false)) = true :=
    hv (some (false, .inr (i,2)))
  have h3 : NAE (v (z₂ i,true)) (v (liftLit (F i).c)) (v (f,false)) = true :=
    hv (some (false, .inr (i,3)))
  rw [hsel,hl] at h0
  rw [hn,hf] at h1
  rw [hn,hl] at h2
  rw [hn,hl,hf] at h3
  exact decode _ _ _ _ _ _ h0 h1 h2 h3

def extend (F : Formula X C) (z : X → Bool) (sel : Bool) : Var X C → Bool
  | orig x => z x
  | s => sel
  | f => false
  | y i => !(sel || val z (F i).a)
  | z₁ i => !(sel || val z (F i).a)
  | z₂ i => !(sel || val z (F i).a || val z (F i).b)

private theorem table : ∀ a b c t : Bool, (t = false → (a || b || c) = true) →
    NAE t a (!(t || a)) = true ∧
    NAE (!!(t || a)) (!(t || a)) false = true ∧
    NAE (!!(t || a)) b (!(t || a || b)) = true ∧
    NAE (!!(t || a || b)) c false = true := by decide

private theorem unmarked (F : Formula X C) (z : X → Bool) (sel : Bool)
    (h : sel = false → ∀ i, (val z (F i).a || val z (F i).b || val z (F i).c) = true)
    (j) : Good (encode F) (val (extend F z sel)) (some j) := by
  obtain ⟨d,x|⟨i,k⟩⟩ := j
  · change NAE (extend F z sel x) (extend F z sel x) (!(extend F z sel x)) = true
    cases extend F z sel x <;> rfl
  · have H := table _ _ _ _ (fun ht => h ht i)
    fin_cases k
    · exact H.1
    · exact H.2.1
    · exact H.2.2.1
    · exact H.2.2.2

theorem sat_iff (F : Formula X C) : SAT F ↔ Colourable (encode F) := by
  refine ⟨?_,sound F⟩
  rintro ⟨z,hz⟩
  refine ⟨val (extend F z false), ?_⟩
  rintro (_|j)
  · rfl
  · exact unmarked F z false (fun _ => hz) j

/-- The marked triple is monochromatic. Every duplicated triple is satisfied. -/
theorem near (F : Formula X C) :
    ∃ v, (¬ Good (encode F) v none) ∧ ∀ j, Good (encode F) v (some j) := by
  let z := fun _ : X => false
  exact ⟨val (extend F z true), by change false ≠ true; decide, unmarked F z true (by simp)⟩

end RotaSeries.P08.Columns
