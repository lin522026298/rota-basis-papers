module

public import RotaSeries.P08.Columns
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
The unrestricted solution has a deterministic construction. Each old colour
occurs on just one triangle edge. Interchanging two shifts on a monochromatic
triangle separates it without affecting any other triangle.
-/

@[expose] public section

namespace RotaSeries.P08.Columns

namespace Shifts

variable {T G : Type} [AddCommGroup G]

/-- Three colours for each directed triangle and two extra colours. -/
abbrev Key (T : Type) := (T × Fin 3) ⊕ Bool

def cell (t : T) (k : Fin 3) : Key T := .inl (t,k)

def Separate (h σ : Key T ≃ G) :=
  ∀ t, σ (cell t 0) + h (cell t 0) ≠ σ (cell t 1) + h (cell t 1)

/-- Swapping the second and third shifts if the first two columns coincide
already suffices. No probabilistic argument is required. -/
theorem separates (h σ : Key T ≃ G) : ∃ τ : Key T ≃ G, Separate h τ := by
  classical
  let same (t : T) := σ (cell t 0) + h (cell t 0) = σ (cell t 1) + h (cell t 1)
  let ρ (t : T) := if same t then Equiv.swap (1 : Fin 3) 2 else Equiv.refl (Fin 3)
  let τ := (Equiv.sumCongr (Equiv.prodCongrRight ρ) (Equiv.refl Bool)).trans σ
  refine ⟨τ,fun t => ?_⟩
  change σ (cell t (ρ t 0)) + h (cell t 0) ≠ σ (cell t (ρ t 1)) + h (cell t 1)
  by_cases ht : same t
  · have ha : ρ t 0 = 0 := by simp [ρ,ht,Equiv.swap_apply_def]
    have hb : ρ t 1 = 2 := by simp [ρ,ht]
    rw [ha,hb,show σ (cell t 0) + h (cell t 0) = σ (cell t 1) + h (cell t 1) from ht]
    exact fun e => (show cell t 1 ≠ cell t 2 by simp [cell]) (σ.injective (add_right_cancel e))
  · simp only [ρ,ht,↓reduceIte,Equiv.refl_apply]
    exact ht

/-- A Latin arrangement of all labelled colour-head pairs. For each triangle
the edges with indices zero and one are always in different columns. -/
theorem latin (h : Key T ≃ G) :
    ∃ f : G → Equiv.Perm (Key T),
      (∀ x, Function.Bijective (fun c => f c x)) ∧
      ∀ c t, ¬(f c (cell t 0) = cell t 0 ∧ f c (cell t 1) = cell t 1) := by
  obtain ⟨τ,hτ⟩ := separates h h
  let f := fun c => (h.trans (Equiv.subLeft c)).trans τ.symm
  refine ⟨f,?_,?_⟩
  · intro x
    exact ((Equiv.subRight (h x)).trans τ.symm).bijective
  · intro c t ht
    have aux (x) (e : f c x = x) : τ x + h x = c := by
      have e' : τ.symm (c - h x) = x := e
      have e'' := congrArg τ e'
      rw [τ.apply_symm_apply] at e''
      exact (sub_eq_iff_eq_add.mp e'').symm
    exact hτ t ((aux _ ht.1).trans (aux _ ht.2).symm)

end Shifts

namespace Padded

open Shifts

variable {C : Type}

abbrev Triangles (C : Type) := Pos C ⊕ C
abbrev Head (C : Type) := Key (Triangles C)

theorem card [Fintype C] : Fintype.card (Head C) = 12 * Fintype.card C + 2 := by
  simp [Head,Key,Triangles,Pos,Fintype.card_sum,Fintype.card_prod]
  omega

def prev : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

def r (C : Type) : Head C := .inr false
def p (C : Type) : Head C := .inr true

/-- The tail of an edge, indexed by colour and head. None denotes h.
The three local indices are z,v,w, in that order. The clause index k
denotes the head of the edge c_k → c_{k+1}. In these coordinates each
triangle edge has the same colour and head index. -/
def Admissible (tail : Head C → Head C → Option (Head C)) :=
  (∀ a, tail a (r C) = none) ∧
  (∀ a, tail a (p C) = none ∨ tail a (p C) = some (r C)) ∧
  (∀ t k, tail (cell t k) (cell t k) = some (cell t (prev k))) ∧
  (∀ i k a, a ≠ cell (.inl i) k → tail a (cell (.inl i) k) = none ∨
    tail a (cell (.inl i) k) = some (r C)) ∧
  (∀ j k a, a ≠ cell (.inr j) k → tail a (cell (.inr j) k) = none ∨
    ∃ i : Pos C, tail a (cell (.inr j) k) = some (cell (.inl i) 0))

/-- A column has one edge at each head. This cut condition makes it a tree. -/
def Tree (tail : Head C → Head C → Option (Head C)) (g : Head C → Head C) :=
  ∀ b : Option (Head C) → Bool, b none = false →
    (∀ x, b (some x) = b (tail (g x) x)) → ∀ x, b (some x) = false

private theorem cyclic (b : Fin 3 → Bool)
    (hb : ∀ k, b k = true → b (prev k) = true)
    (hn : ¬ (b 0 = true ∧ b 1 = true)) : ∀ k, b k = false := by
  have h0 : b 0 ≠ true := fun h => hn ⟨h,hb 2 (hb 0 h)⟩
  have h1 : b 1 ≠ true := fun h => h0 (hb 1 h)
  have h2 : b 2 ≠ true := fun h => h1 (hb 2 h)
  intro k
  fin_cases k <;> simp_all

theorem tree (tail : Head C → Head C → Option (Head C)) (ht : Admissible tail)
    (g : Head C → Head C)
    (hg : ∀ t, ¬ (g (cell t 0) = cell t 0 ∧ g (cell t 1) = cell t 1)) :
    Tree tail g := by
  obtain ⟨hr,hp,he,hb,hc⟩ := ht
  intro b h0 hall
  have br : b (some (r C)) = false := by rw [hall,hr,h0]
  have bp : b (some (p C)) = false := by
    rw [hall]
    rcases hp (g (p C)) with h|h <;> rw [h] <;> assumption
  have tri (t : Triangles C) (hz : ∀ k, g (cell t k) ≠ cell t k →
      b (tail (g (cell t k)) (cell t k)) = false) :
      ∀ k, b (some (cell t k)) = false := by
    have aux (k) (h : b (some (cell t k)) = true) : g (cell t k) = cell t k := by
      by_contra hh
      rw [hall,hz k hh] at h
      contradiction
    apply cyclic (fun k => b (some (cell t k)))
    · intro k h
      have ee := aux k h
      rw [hall,ee,he] at h
      exact h
    · exact fun h => hg t ⟨aux _ h.1,aux _ h.2⟩
  have localBits (i) : ∀ k, b (some (cell (.inl i) k)) = false := by
    apply tri
    intro k hk
    rcases hb i k _ hk with h|h <;> rw [h] <;> assumption
  have clauseBits (j) : ∀ k, b (some (cell (.inr j) k)) = false := by
    apply tri
    intro k hk
    rcases hc j k _ hk with h|⟨i,h⟩
    · rw [h,h0]
    · rw [h,localBits]
  rintro (⟨i|j,k⟩|b')
  · exact localBits i k
  · exact clauseBits j k
  · cases b'
    · exact br
    · exact bp

/-- Given the directed-edge pattern, all rows have a simultaneous Latin
rearrangement into spanning trees. No assumption about SAT is needed. -/
theorem unrestricted [Fintype C] (tail : Head C → Head C → Option (Head C))
    (ht : Admissible tail) :
    ∃ f : Fin (Fintype.card (Head C)) → Equiv.Perm (Head C),
      (∀ x, Function.Bijective (fun c => f c x)) ∧ ∀ c, Tree tail (f c) := by
  have : NeZero (Fintype.card (Head C)) := ⟨by rw [card]; omega⟩
  obtain ⟨f,hf,hg⟩ := latin (Fintype.equivFin (Head C))
  exact ⟨f,hf,fun c => tree tail ht _ (hg c)⟩

end Padded
end RotaSeries.P08.Columns
