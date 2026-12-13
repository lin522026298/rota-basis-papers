module

public import RotaSeries.P08.Padded
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Perfect matchings in a regular bipartite graph, applied to the added star edges. -/

@[expose] public section

namespace RotaSeries.P08.Columns.Padded

open Finset
open scoped Classical

section Regular

variable {V : Type} [Fintype V] [DecidableEq V]

def Regular (A : V → Finset V) (d : ℕ) :=
  (∀ x, (A x).card = d) ∧
  (∀ y, (univ.filter (fun x => y ∈ A x)).card = d)

theorem Regular.matching {A : V → Finset V} {d : ℕ} (h : Regular A d) (hd : 0 < d) :
    ∃ f : Equiv.Perm V, ∀ x, f x ∈ A x := by
  have hall (s : Finset V) : s.card ≤ (s.biUnion A).card := by
    have hle : s.card * d ≤ (s.biUnion A).card * d := by
      let t := s.biUnion A
      have row (x) (hx : x ∈ s) : t.filter (fun y => y ∈ A x) = A x := by
        ext y
        exact ⟨fun e => (mem_filter.mp e).2,fun e =>
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,e⟩,e⟩⟩
      calc
        s.card * d = ∑ _ ∈ s, d := by simp
        _ = ∑ x ∈ s, (t.filter (fun y => y ∈ A x)).card :=
          sum_congr rfl (fun x hx => by rw [row x hx,h.1])
        _ = ∑ y ∈ t, (s.filter (fun x => y ∈ A x)).card := by
          simp_rw [card_eq_sum_ones,sum_filter]
          exact sum_comm
        _ ≤ ∑ _ ∈ t, d := by
          apply sum_le_sum
          intro y _
          rw [← h.2 y]
          exact card_le_card (filter_subset_filter _ (subset_univ s))
        _ = t.card * d := by simp
    exact Nat.le_of_mul_le_mul_right hle hd
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),hmem⟩

theorem Regular.remove {A : V → Finset V} {d : ℕ} (h : Regular A (d+1))
    (f : Equiv.Perm V) (hf : ∀ x, f x ∈ A x) :
    Regular (fun x => (A x).erase (f x)) d := by
  constructor
  · intro x
    rw [card_erase_of_mem (hf x),h.1]
    rfl
  · intro y
    let s := univ.filter (fun x => y ∈ A x)
    have hs : f.symm y ∈ s := mem_filter.mpr ⟨mem_univ _,by simpa using hf (f.symm y)⟩
    have he : univ.filter (fun x => y ∈ (A x).erase (f x)) = s.erase (f.symm y) := by
      ext x
      simp only [s,mem_erase,mem_filter,mem_univ,true_and]
      rw [ne_comm (a := y)]
      simp only [ne_eq, f.eq_symm_apply]
    rw [he,card_erase_of_mem hs,show s.card = d+1 from h.2 y]
    rfl

/-- The permutation matchings cover each allowed pair exactly once. -/
theorem Regular.factor {A : V → Finset V} {d : ℕ} (h : Regular A d) :
    ∃ f : Fin d → Equiv.Perm V, ∀ x,
      Function.Injective (fun j => f j x) ∧ ∀ y, y ∈ A x ↔ ∃ j, f j x = y := by
  induction d generalizing A with
  | zero =>
    refine ⟨Fin.elim0,fun x => ⟨fun j => Fin.elim0 j,?_⟩⟩
    simp [card_eq_zero.mp (h.1 x)]
  | succ d ih =>
    obtain ⟨p,hp⟩ := h.matching (Nat.succ_pos _)
    obtain ⟨f,hf⟩ := ih (h.remove p hp)
    have ne (x j) : f j x ≠ p x :=
      (mem_erase.mp (((hf x).2 _).mpr ⟨j,rfl⟩)).1
    let g : Fin (d+1) → Equiv.Perm V := Fin.cons p f
    refine ⟨g,fun x => ⟨?_,?_⟩⟩
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
      · exact fun _ => rfl
      · exact fun e => (ne x l e.symm).elim
      · exact fun e => (ne x k e).elim
      · exact fun e => congrArg Fin.succ ((hf x).1 e)
    · intro y
      constructor
      · intro hy
        by_cases e : y = p x
        · exact ⟨0,e.symm⟩
        obtain ⟨j,hj⟩ := ((hf x).2 y).mp (mem_erase.mpr ⟨e,hy⟩)
        exact ⟨j.succ,hj⟩
      · rintro ⟨j,rfl⟩
        refine Fin.cases (hp x) (fun k => ?_) j
        exact mem_of_mem_erase (((hf x).2 _).mpr ⟨k,rfl⟩)

private theorem erase_two (x y : V) (h : y ≠ x) :
    ((univ.erase x).erase y).card = Fintype.card V - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨h,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem permutation_complement (p : Equiv.Perm V) (hp : ∀ x, p x ≠ x) :
    ∃ f : Fin (Fintype.card V - 2) → Equiv.Perm V, ∀ x,
      Function.Injective (fun j => f j x) ∧
      ∀ y, (y ≠ x ∧ y ≠ p x) ↔ ∃ j, f j x = y := by
  let A := fun x => (univ.erase x).erase (p x)
  have reg : Regular A (Fintype.card V - 2) := by
    refine ⟨fun x => erase_two x _ (hp x), ?_⟩
    intro y
    have he : univ.filter (fun x => y ∈ A x) = (univ.erase y).erase (p.symm y) := by
      ext x
      simp only [mem_filter,A,mem_erase,mem_univ,true_and,and_true]
      rw [ne_comm (a := y) (b := p x), ne_comm (a := y) (b := x)]
      simp only [ne_eq, p.eq_symm_apply]
    rw [he]
    apply erase_two
    intro e
    exact hp y ((congrArg p e).symm.trans (p.apply_symm_apply y))
  obtain ⟨f,hf⟩ := reg.factor
  refine ⟨f,fun x => ⟨(hf x).1,fun y => ?_⟩⟩
  rw [← (hf x).2]
  simp [A,and_comm]

end Regular

variable {C : Type}

abbrev Fixed (C : Type) [Fintype C] := Fin (Fintype.card (Head C) - 2)

/-- Each fixed column is a permutation from colours to heads. The two
remaining labels of colour a are precisely its own head and mate σ a. -/
def Stars [Fintype C] (σ : Equiv.Perm (Pos C)) (g : Fixed C → Equiv.Perm (Head C)) :=
  ∀ a, Function.Injective (fun j => g j a) ∧
    ∀ x, (x ≠ a ∧ x ≠ mate σ a) ↔ ∃ j, g j a = x

theorem mate_ne (σ : Equiv.Perm (Pos C)) (hs : ∀ i, σ i ≠ i) (a : Head C) :
    mate σ a ≠ a := by
  intro e
  exact alt_ne σ hs a ((congrArg (alt σ) e).symm.trans (alt_mate σ a))

theorem stars_exist [Fintype C] (σ : Equiv.Perm (Pos C)) (hs : ∀ i, σ i ≠ i) :
    ∃ g, Stars σ g :=
  permutation_complement (other σ).symm (mate_ne σ hs)

theorem Stars.star [Fintype C] {σ : Equiv.Perm (Pos C)} {g : Fixed C → Equiv.Perm (Head C)}
    (h : Stars σ g) (j : Fixed C) (a : Head C) : tail σ a (g j a) = none := by
  obtain ⟨hx,hy⟩ := ((h a).2 _).mpr ⟨j,rfl⟩
  by_contra hn
  exact ((input_rows σ a).2 _ hn).elim hx hy

end RotaSeries.P08.Columns.Padded
