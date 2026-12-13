module
public import RotaSeries.Common.FinMatroid

/-! # Layouts and rank constraints in elementary split matroids -/
@[expose] public section
namespace RotaSeries.P04
open Finset RotaSeries.Common RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α] {m r : ℕ}

structure Layout (E : Finset α) (col : α → Fin m) (r : ℕ)
    (C : Fin m → Finset α) : Prop where
  size : ∀ i, (C i).card = r
  rainbow : ∀ i, Set.InjOn col (C i : Set α)
  disj : Pairwise (fun i j => Disjoint (C i) (C j))
  cover : univ.biUnion C = E

structure Cuts (α : Type*) [DecidableEq α] (r : ℕ) where
  sets : Finset (Finset α)
  cap : Finset α → ℕ
  lt : ∀ H ∈ sets, cap H < r
  link : ∀ H ∈ sets, ∀ K ∈ sets, H ≠ K → (H ∩ K).card + r ≤ cap H + cap K

def Cuts.Good (A : Cuts α r) (X : Finset α) : Prop :=
  ∀ H ∈ A.sets, (X ∩ H).card ≤ A.cap H

/-- The shared upper bound on the intersections of a column with
two different rank constraints. -/
theorem overlap (S H K : Finset α) :
    (S ∩ H).card + (S ∩ K).card =
      (S ∩ (H ∪ K)).card + (S ∩ (H ∩ K)).card := by
  rw [← card_union_add_card_inter]
  congr 2 <;> ext x <;> simp only [mem_inter,mem_union] <;> tauto

theorem unique_violation {S H K : Finset α} {r s t : ℕ}
    (hr : S.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (h : s < (S ∩ H).card) : (S ∩ K).card < t := by
  have e := overlap S H K
  have b : (S ∩ (H ∪ K)).card ≤ S.card := card_le_card inter_subset_left
  have c : (S ∩ (H ∩ K)).card ≤ (H ∩ K).card := card_le_card inter_subset_right
  omega

theorem double_tight {S H K : Finset α} {r s t : ℕ}
    (hr : S.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (hs : (S ∩ H).card = s) (ht : (S ∩ K).card = t) :
    H ∩ K ⊆ S ∧ S ⊆ H ∪ K := by
  have e := overlap S H K
  have b : (S ∩ (H ∪ K)).card ≤ S.card := card_le_card inter_subset_left
  have c : (S ∩ (H ∩ K)).card ≤ (H ∩ K).card := card_le_card inter_subset_right
  have a : S ∩ (H ∩ K) = H ∩ K :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have d : S ∩ (H ∪ K) = S :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  exact ⟨inter_eq_right.mp a, inter_eq_left.mp d⟩

private lemma count_gap {A T B : Finset α}
    (ha : A ⊆ T) (hb : B ⊆ T) (hd : Disjoint A B) :
    A.card+B.card ≤ T.card := by
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset ha hb)

/-- Two charges for the same blocker. A counts incoming labels common
to both constraints, and B counts outgoing labels missing both. -/
theorem blocker_charges {Y H K A B : Finset α} {r s t d : ℕ}
    (hr : Y.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (hy : (Y ∩ H).card+d = s) (hk : t ≤ (Y ∩ K).card)
    (ha : A ⊆ (H ∩ K) \ Y) (hb : B ⊆ Y \ (H ∪ K)) :
    A.card + B.card ≤ d := by
  have h₁ : (Y ∩ (H ∪ K)).card + B.card ≤ Y.card :=
    count_gap inter_subset_left (hb.trans sdiff_subset)
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb h')).2 (mem_inter.mp h).2)
  have h₂ : (Y ∩ (H ∩ K)).card + A.card ≤ (H ∩ K).card :=
    count_gap inter_subset_right (ha.trans sdiff_subset)
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ha h')).2 (mem_inter.mp h).1)
  have e := overlap Y H K
  omega

/-- For pairs with distinct left and right labels the two charges are equal. -/
theorem blocker_bound {Y H K : Finset α} {r s t d : ℕ}
    (hr : Y.card = r) (hc : (H ∩ K).card+r ≤ s+t)
    (hy : (Y ∩ H).card+d = s) (hk : t ≤ (Y ∩ K).card)
    {ι : Type*} (I : Finset ι) (a b : ι → α)
    (ia : Set.InjOn a I) (ib : Set.InjOn b I)
    (ha : ∀ i ∈ I, a i ∈ (H ∩ K) \ Y)
    (hb : ∀ i ∈ I, b i ∈ Y \ (H ∪ K)) :
    I.card ≤ d/2 := by
  have h := blocker_charges hr hc hy hk (image_subset_iff.mpr ha) (image_subset_iff.mpr hb)
  rw [card_image_of_injOn ia,card_image_of_injOn ib] at h
  omega

end RotaSeries.P04
