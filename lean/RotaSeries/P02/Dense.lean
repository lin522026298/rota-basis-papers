module
public import RotaSeries.P02.Reserve
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Auxiliary estimates for the dense completion stage

We derive the size bounds from the frequency hypothesis, and supply
the matching result used when eliminating a symbol or a vertex.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {D : Finset β} {n : ℕ} {B : Fin n → Finset β}

/-- Section 4, the support and density bounds in integer form. -/
theorem density_margin (hn : 0 < n) (hs : ∀ i, B i ⊆ D)
    (hc : ∀ i, (B i).card = n) (hf : 10000 * (low B D).card ≤ n) :
    let k := D.card - n
    let h := (low B D).card
    let q := n + k - max h k
    n ≤ D.card ∧ 1000000*k ≤ 10203*n ∧ n-h ≤ q ∧ q ≤ n ∧
      980000*n + 10203*n + 2000000*h < 1000000*q := by
  have lower : n ≤ D.card := (hc ⟨0,hn⟩).symm.le.trans (card_le_card (hs _))
  have hle : 99*n*(D \ low B D).card ≤ 100*(n*n) := by
    calc
      _ = ∑ _ ∈ D \ low B D, 99*n := by simp [mul_comm]
      _ ≤ ∑ e ∈ D \ low B D, 100*frequency B e := by
        apply sum_le_sum
        intro e he
        obtain ⟨hd,hnot⟩ := mem_sdiff.mp he
        exact le_of_not_gt (fun h => hnot (mem_filter.mpr ⟨hd,h⟩))
      _ ≤ ∑ e ∈ D, 100*frequency B e :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [← mul_sum,sum_frequency hs hc]
  have hsize : 99 * (D \ low B D).card ≤ 100*n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_right_comm,Nat.mul_assoc 100]
    exact hle
  rw [card_sdiff_of_subset (show low B D ⊆ D from filter_subset _ _)] at hsize
  dsimp only
  omega

/-- A balanced bipartite graph in which each vertex sees at least
half of the opposite part has a perfect matching. No ordering on the
vertices is needed. -/
theorem dense_matching (A : Finset α) (B : Finset β) (G : α → β → Prop)
    (hc : A.card = B.card)
    (hl : ∀ a ∈ A, B.card ≤ 2 * (B.filter (G a)).card)
    (hr : ∀ b ∈ B, A.card ≤ 2 * (A.filter (fun a => G a b)).card) :
    ∃ f : ↥A → β, Function.Injective f ∧
      univ.image f = B ∧ (∀ a : ↥A, G a.val (f a)) := by
  let N := fun a : ↥A => B.filter (G a.val)
  have hall : ∀ X : Finset ↥A, X.card ≤ (X.biUnion N).card := by
    intro X
    by_cases h : 2 * X.card ≤ B.card
    · by_cases hn : X.Nonempty
      · obtain ⟨a,ha⟩ := hn
        have hsub : N a ⊆ X.biUnion N := fun b hb => mem_biUnion.mpr ⟨a,ha,hb⟩
        have hd : B.card ≤ 2 * (N a).card := hl a.val a.property
        have hm := card_le_card hsub
        omega
      · rw [not_nonempty_iff_eq_empty.mp hn]
        simp
    · have hsub : B ⊆ X.biUnion N := by
        intro b hb
        by_contra hn
        have he := hr b hb
        have hd : Disjoint (X.image Subtype.val) (A.filter (fun a => G a b)) := by
          apply Finset.disjoint_left.mpr
          intro a ha hg
          obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
          exact hn (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hb,(mem_filter.mp hg).2⟩⟩)
        have hle : X.image Subtype.val ∪ (A.filter (fun a => G a b)) ⊆ A := by
          apply union_subset _ (filter_subset _ _)
          intro a ha
          obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
          exact i.property
        have hh := card_le_card hle
        rw [card_union_of_disjoint hd,card_image_of_injective _ Subtype.val_injective] at hh
        omega
      apply le_trans _ (card_le_card hsub)
      rw [← hc, ← Fintype.card_coe A]
      exact card_le_univ _
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  refine ⟨f,hi,?_,fun a => (mem_filter.mp (hf a)).2⟩
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp (hf a)).1
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,hc]

end RotaSeries.P02
