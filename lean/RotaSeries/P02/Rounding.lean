module

public import RotaSeries.P02.Mask

/-!
# Paper 02. Simultaneous rounding on the labelled occurrence matroid

A fractional reserve satisfying both systems of rank inequalities gives
a partition of the entire stock into bases. Every symbol meets its
floor and ceiling bounds simultaneously in the prescribed subcollection.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}

/-- Lift an amount to distinct labels in a fibre, using at most one
fractional coordinate. -/
lemma one_fibre (F : Finset α) (y : ℝ) (hy : 0 ≤ y) (hle : y ≤ F.card) :
    ∃ p : α → ℝ,
      (∀ x ∈ F, 0 ≤ p x ∧ p x ≤ 1) ∧
      (∑ x ∈ F, p x) = y ∧
      ⌊y⌋₊ ≤ (F.filter (fun x => p x = 1)).card ∧
      (F.filter (fun x => 0 < p x)).card ≤ ⌈y⌉₊ := by
  obtain ⟨C, hCF, hC⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hle)
  obtain ⟨A, hAC, hA⟩ := exists_subset_card_eq
    (show ⌊y⌋₊ ≤ C.card by rw [hC]; exact Nat.floor_le_ceil y)
  let p : α → ℝ := fun x => if x ∈ A then 1 else if x ∈ C then y - ⌊y⌋₊ else 0
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x _
    unfold p
    split_ifs
    · simp
    · exact ⟨sub_nonneg.mpr (Nat.floor_le hy), (Nat.self_sub_floor_lt_one y).le⟩
    · simp
  · have he : ∑ x ∈ C, p x = ∑ x ∈ F, p x := by
      apply sum_subset hCF
      intro x _ h
      simp [p, h, mt (@hAC x) h]
    rw [← he, ← sum_sdiff hAC]
    have hz : (∑ x ∈ A, p x) = (⌊y⌋₊ : ℝ) := by
      calc
        _ = ∑ _ ∈ A, (1 : ℝ) := sum_congr rfl (fun x hx => by simp [p,hx])
        _ = _ := by simp [hA]
    have hf : (∑ x ∈ C \ A, p x) = ((⌈y⌉₊ - ⌊y⌋₊ : ℕ) : ℝ) * (y - ⌊y⌋₊) := by
      calc
        _ = ∑ _ ∈ C \ A, (y - ⌊y⌋₊) := sum_congr rfl (fun x hx => by
          rcases mem_sdiff.mp hx with ⟨hc, ha⟩
          simp [p,hc,ha])
        _ = _ := by rw [sum_const, card_sdiff_of_subset hAC, hC, hA, nsmul_eq_mul]
    rw [hf,hz]
    have h1 := Nat.floor_le_ceil y
    have h2 := Nat.ceil_le_floor_add_one y
    by_cases eq : ⌈y⌉₊ = ⌊y⌋₊
    · rw [eq, Nat.sub_self, Nat.cast_zero,zero_mul,zero_add]
      exact le_antisymm (Nat.floor_le hy) (eq ▸ Nat.le_ceil y)
    · rw [show ⌈y⌉₊ - ⌊y⌋₊ = 1 by omega]
      push_cast
      ring
  · rw [← hA]
    exact card_le_card (fun x hx => mem_filter.mpr ⟨hCF (hAC hx), by simp [p,hx]⟩)
  · rw [← hC]
    apply card_le_card
    intro x hx
    by_contra hn
    have h := (mem_filter.mp hx).2
    simp [p, hn, mt (@hAC x) hn] at h

/-- Count all elements projecting to a given symbol. -/
def fibre (E : Finset α) (π : α → β) (e : β) : Finset α :=
  E.filter (fun x => π x = e)

/-- A nonnegative charge on labels is bounded on a subset by the
total charge of all fibres meeting that subset. -/
lemma charge_le_image (E : Finset α) (π : α → β) (w : α → ℝ)
    (hw : ∀ x ∈ E, 0 ≤ w x) {A : Finset α} (hA : A ⊆ E) :
    ∑ x ∈ A, w x ≤ ∑ e ∈ A.image π, ∑ x ∈ fibre E π e, w x := by
  rw [← sum_fiberwise_of_maps_to (s:=A) (t:=A.image π) (g:=π)
    (fun _ hx => mem_image_of_mem _ hx) w]
  apply sum_le_sum
  intro e _
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA)
    (fun x hx _ => hw x (mem_filter.mp hx).1)

/-- Two-sided rounding for any projected stock. For a parallel extension
the rank of each set below is the rank of its image in the simplification.
The two hypotheses on rank inequalities then follow directly from the
two scaled base-polytope constraints. -/
theorem simultaneous_rounding (M : Matroid α) [M.Finite] (E : Finset α)
    (he : E.card = n * rank M) (J : Finset (Fin n))
    (π : α → β) (y : β → ℝ)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ (fibre E π e).card)
    (hL : ∀ A ⊆ E, ∑ e ∈ A.image π, y e ≤ (J.card : ℝ) * rk M (A : Set α))
    (hR : ∀ A ⊆ E, ∑ e ∈ A.image π, ((fibre E π e).card - y e)
      ≤ ((n - J.card : ℕ) : ℝ) * rk M (A : Set α)) :
    ∃ C : Fin n → Finset α,
      (∀ i, M.IsBase (C i : Set α)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = E ∧
      (∀ e, ⌊y e⌋₊ ≤ (fibre (J.biUnion C) π e).card ∧
        (fibre (J.biUnion C) π e).card ≤ ⌈y e⌉₊) := by
  choose f hf hsum hlo hhi using fun e => one_fibre (fibre E π e) (y e) (hy e).1 (hy e).2
  let p (x : α) : ℝ := f (π x) x
  have hbound : ∀ x ∈ E, 0 ≤ p x ∧ p x ≤ 1 :=
    fun x hx => hf (π x) x (mem_filter.mpr ⟨hx,rfl⟩)
  have hp0 : ∀ x ∈ E, 0 ≤ p x := fun x hx => (hbound x hx).1
  have hp1 : ∀ x ∈ E, p x ≤ 1 := fun x hx => (hbound x hx).2
  have hsum' : ∀ e, ∑ x ∈ fibre E π e, p x = y e := by
    intro e
    rw [← hsum e]
    exact sum_congr rfl (fun x hx => by unfold p; rw [(mem_filter.mp hx).2])
  have hleft : ∀ A ⊆ E, ∑ x ∈ A, p x ≤ (J.card : ℝ) * rk M (A : Set α) := by
    intro A hA
    apply (charge_le_image E π p hp0 hA).trans
    simp_rw [hsum']
    exact hL _ hA
  have hright : ∀ A ⊆ E, ∑ x ∈ A, (1 - p x) ≤ ((n - J.card : ℕ) : ℝ) * rk M (A : Set α) := by
    intro A hA
    apply (charge_le_image E π (fun x => 1 - p x) (fun x hx => sub_nonneg.mpr (hp1 x hx)) hA).trans
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hsum']
    simpa only [sum_sub_distrib] using hR A hA
  obtain ⟨C,hC,hd,hu,hl,hr⟩ := round_masks M E he J p hp0 hp1 hleft hright
  refine ⟨C,hC,hd,hu,?_⟩
  intro e
  constructor
  · apply (hlo e).trans
    apply card_le_card
    intro x hx
    rcases mem_filter.mp hx with ⟨hxF, hx1⟩
    rcases mem_filter.mp hxF with ⟨hxE,hxe⟩
    rcases mem_biUnion.mp (hu.symm ▸ hxE : x ∈ univ.biUnion C) with ⟨i,_,hi⟩
    have hiJ : i ∈ J := by
      by_contra h
      have := hr i h x hi
      simp [p,hxe,hx1] at this
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hiJ,hi⟩,hxe⟩
  · apply le_trans _ (hhi e)
    apply card_le_card
    intro x hx
    rcases mem_filter.mp hx with ⟨hxJ,hxe⟩
    rcases mem_biUnion.mp hxJ with ⟨i,hiJ,hi⟩
    have hxE : x ∈ E := hu ▸ mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    have hpos := hl i hiJ x hi
    simp only [p,hxe] at hpos
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxE,hxe⟩,hpos⟩

end RotaSeries.P02