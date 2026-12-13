module

public import RotaSeries.P08.Shifts

/-!
Star padding and the unrestricted solution for the actual directed instance.
Index each short directed cycle by its heads. In each old colour the unique
triangle edge has that colour as its head index. The two special indices
represent r and p and their new colours.
-/

@[expose] public section

namespace RotaSeries.P08.Columns.Padded

open Shifts
open scoped Classical

variable {C X : Type}

/-- Index i' of the next position of the same triple. -/
def nxt : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

theorem prev_nxt (i : Fin 3) : prev (nxt i) = i := by fin_cases i <;> rfl

theorem nxt_prev (i : Fin 3) : nxt (prev i) = i := by fin_cases i <;> rfl

/-- Head x has two old colours, x itself and alt x. The three local slots
are z,v,w. A clause slot k indexes the incoming head c_{k+1}. -/
def alt (σ : Equiv.Perm (Pos C)) : Head C → Head C
  | .inl (.inl i,0) => cell (.inl i) 2
  | .inl (.inl i,1) => cell (.inl (σ.symm i)) 1
  | .inl (.inl i,2) => cell (.inr i.1) i.2
  | .inl (.inr j,k) => cell (.inl (j,nxt k)) 0
  | .inr b => .inr (!b)

/-- The second head hit by each colour. -/
def mate (σ : Equiv.Perm (Pos C)) : Head C → Head C
  | .inl (.inl i,0) => cell (.inr i.1) (prev i.2)
  | .inl (.inl i,1) => cell (.inl (σ i)) 1
  | .inl (.inl i,2) => cell (.inl i) 0
  | .inl (.inr j,k) => cell (.inl (j,k)) 2
  | .inr b => .inr (!b)

theorem mate_alt (σ : Equiv.Perm (Pos C)) (x : Head C) : mate σ (alt σ x) = x := by
  obtain (⟨i|j,k⟩|b) := x
  · fin_cases k <;> simp [alt,mate,cell]
  · simp [alt,mate,cell,prev_nxt]
  · simp [alt,mate]

theorem alt_mate (σ : Equiv.Perm (Pos C)) (x : Head C) : alt σ (mate σ x) = x := by
  obtain (⟨i|j,k⟩|b) := x
  · fin_cases k <;> simp [alt,mate,cell,nxt_prev]
  · simp [alt,mate,cell]
  · simp [alt,mate]

def other (σ : Equiv.Perm (Pos C)) : Equiv.Perm (Head C) :=
  ⟨alt σ,mate σ,mate_alt σ,alt_mate σ⟩

theorem alt_ne (σ : Equiv.Perm (Pos C)) (hs : ∀ i, σ i ≠ i) (x : Head C) : alt σ x ≠ x := by
  obtain (⟨i|j,k⟩|b) := x
  · have h : σ.symm i ≠ i := fun e => hs i ((congrArg σ e).symm.trans (σ.apply_symm_apply i))
    fin_cases k <;> simp [alt,cell,h]
  · simp [alt,cell]
  · simp [alt]

def mainTail : Head C → Option (Head C)
  | .inl (t,k) => some (cell t (prev k))
  | .inr false => none
  | .inr true => some (r C)

def otherTail : Head C → Option (Head C)
  | .inl (.inl _,_) => some (r C)
  | .inl (.inr j,k) => some (cell (.inl (j,nxt k)) 0)
  | .inr false => none
  | .inr true => some (r C)

noncomputable def tail (σ : Equiv.Perm (Pos C)) (a x : Head C) : Option (Head C) :=
  if a = x then mainTail x else if a = alt σ x then otherTail x else none

theorem pattern (σ : Equiv.Perm (Pos C)) : Admissible (tail σ) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a
    unfold tail
    split
    · rfl
    · split <;> rfl
  · intro a
    unfold tail
    split
    · right; rfl
    · split
      · right; rfl
      · left; rfl
  · intro t k
    simp [tail,cell,mainTail]
  · intro i k a h
    simp only [tail,h,↓reduceIte]
    split
    · right; rfl
    · left; rfl
  · intro j k a h
    simp only [tail,h,↓reduceIte]
    split
    · right; exact ⟨(j,nxt k),rfl⟩
    · left; rfl

/-- Each row is a tree. Only the two specified heads can receive an edge
not starting at h. -/
theorem input_rows (σ : Equiv.Perm (Pos C)) (a : Head C) :
    Tree (tail σ) (fun _ => a) ∧
    ∀ x, tail σ a x ≠ none → x = a ∨ x = mate σ a := by
  constructor
  · apply tree _ (pattern σ)
    intro t h
    have : cell t 0 = cell t 1 := h.1.symm.trans h.2
    simp [cell] at this
  · intro x hx
    unfold tail at hx
    split at hx
    · left; exact Eq.symm ‹a = x›
    · split at hx
      · right; rw [‹a = alt σ x›,mate_alt]
      · contradiction

/-- Row trees and an explicit existence theorem for an unrestricted solution
on the same padded, labelled instance, including its two new colours. -/
theorem unrestricted_gadget [Fintype C] {F : C → Triple X} (S : Cycles (label F)) :
    let σ := Equiv.ofBijective S.next (Finite.injective_iff_bijective.mp S.injective)
    (∀ x, alt σ x ≠ x) ∧
    (∀ a, Tree (tail σ) (fun _ => a) ∧ ∀ x, tail σ a x ≠ none → x = a ∨ x = mate σ a) ∧
    (∃ f : Fin (Fintype.card (Head C)) → Equiv.Perm (Head C),
      (∀ x, Function.Bijective (fun c => f c x)) ∧ ∀ c, Tree (tail σ) (f c)) := by
  intro σ
  exact ⟨alt_ne σ S.moves,input_rows σ,unrestricted _ (pattern σ)⟩

end RotaSeries.P08.Columns.Padded
