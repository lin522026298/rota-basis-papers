module
public import RotaSeries.P05.Matching
public import RotaSeries.Common.MatroidPolytope

/-! Paper 05, §1. The two matroid intersection tools for lists of candidate edges.
Labels remain distinct, so different copies of parallel edges need no special case.
These lemmas apply to arbitrary finite matroids after deletions and contractions. -/
@[expose] public section
namespace RotaSeries.P05
open Finset RotaSeries.Common RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α] {n : ℕ} (M : Matroid α) [M.Finite]
    (E : Finset α) (col : α → Fin n)

def Rainbow (B : Finset α) : Prop :=
  M.IsBase (B : Set α) ∧ ∀ i, (B.filter fun e => col e = i).card = 1

def coloursInside (A : Finset α) : Finset (Fin n) :=
  univ.filter fun i => ∀ e ∈ E, col e = i → e ∈ A

private lemma part_rank {A : Finset α} (ha : A ⊆ E) :
    rk (partitionMatroid E col (fun _ => 1)) (A : Set α) = (A.image col).card := by
  rw [partitionMatroid_rk E col _ ha]
  have hi : ∀ i, min 1 (A.filter (fun e => col e = i)).card =
      if i ∈ A.image col then 1 else 0 := by
    intro i
    by_cases h : i ∈ A.image col
    · obtain ⟨e,he,heq⟩ := mem_image.mp h
      have hpos := card_pos.mpr (show (A.filter (fun e => col e = i)).Nonempty from
        ⟨e,mem_filter.mpr ⟨he,heq⟩⟩)
      rw [ite_eq_left h];omega
    · have eq : A.filter (fun e => col e = i) = ∅ := not_nonempty_iff_eq_empty.mp
        (fun ⟨e,he⟩ => h (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩))
      simp [h,eq]
  simp_rw [hi]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (image_mono col ha)]
  simp

private lemma full_rank (hc : E.image col = univ) :
    rank (partitionMatroid E col (fun _ => 1)) = n := by
  rw [← rk_ground,partitionMatroid_ground, part_rank E col (Subset.refl _),hc,card_univ,Fintype.card_fin]

private lemma base_is_rainbow (hr : rank M = n) {B : Finset α}
    (hm : M.IsBase (B : Set α))
    (hp : (partitionMatroid E col (fun _ => 1)).IsBase (B : Set α)) :
    Rainbow M col B := by
  obtain ⟨hs,hu⟩ := (partitionMatroid_indep_finset_iff _ _ _ _).mp hp.indep
  have h := part_rank E col hs
  rw [rk_eq_card_of_indep hp.indep,card_eq_rank_of_isBase hm,hr] at h
  have he : B.image col = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin]; exact h.le)
  refine ⟨hm,fun i => ?_⟩
  have hi : i ∈ B.image col := he.symm ▸ mem_univ i
  obtain ⟨e,hb,hcol⟩ := mem_image.mp hi
  exact (hu i).antisymm (card_pos.mpr ⟨e,mem_filter.mpr ⟨hb,hcol⟩⟩)

private lemma close_set (hE : M.E = (E : Set α)) {X : Finset α} (h : X ⊆ E) :
    ∃ U ⊆ E, M.IsFlat (U : Set α) ∧ X ⊆ U ∧ rk M (U : Set α) = rk M (X : Set α) := by
  have h₁ := M.closure_subset_ground (X : Set α)
  rw [hE] at h₁
  let U := (E.finite_toSet.subset h₁).toFinset
  have he : (U : Set α) = M.closure (X : Set α) := Set.Finite.coe_toFinset _
  refine ⟨U,coe_subset.mp ?_,?_,coe_subset.mp ?_,?_⟩
  · rw [he];exact h₁
  · rw [he];simp
  · rw [he];exact M.subset_closure _ (by rw [hE];exact coe_subset.mpr h)
  · rw [he];simp only [rk,Matroid.eRk_closure_eq]

/-- Rado's condition for candidate lists, expressed in terms of the number of
whole lists contained in a subset. -/
theorem rainbow_of_contained_lists (hE : M.E = (E : Set α)) (hr : rank M = n)
    (hc : E.image col = univ)
    (hd : ∀ A ⊆ E, M.IsFlat (A : Set α) → (coloursInside E col A).card ≤ rk M (A : Set α)) :
    ∃ B, Rainbow M col B := by
  classical
  let N := partitionMatroid E col (fun _ => 1)
  have hN : N.E = (E : Set α) := rfl
  have hrN : rank M = rank N := hr.trans (full_rank E col hc).symm
  have cut : ∀ A ⊆ M.E, rank M ≤ rk M A + rk N (M.E \ A) := by
    rw [hE,hr]
    intro A ha
    let X := (E.finite_toSet.subset ha).toFinset
    have hx : (X : Set α) = A := Set.Finite.coe_toFinset _
    have hxe : X ⊆ E := coe_subset.mp (hx.symm ▸ ha)
    have hcover : (univ : Finset (Fin n)) ⊆
        coloursInside E col X ∪ (E \ X).image col := by
      intro i _
      apply mem_union.mpr
      by_cases h : ∀ e ∈ E, col e = i → e ∈ X
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
      push Not at h
      obtain ⟨e,he,heq,hnot⟩ := h
      exact Or.inr (mem_image.mpr ⟨e,mem_sdiff.mpr ⟨he,hnot⟩,heq⟩)
    have ht := (card_le_card hcover).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_fin] at ht
    rw [← hx, ← coe_sdiff, show rk N ((E \ X : Finset α) : Set α) =
      ((E \ X).image col).card from part_rank E col sdiff_subset]
    obtain ⟨U,hs,hf,hxu,hrk⟩ := close_set M E hE hxe
    have hsubset : coloursInside E col X ⊆ coloursInside E col U := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun e he hc => hxu ((mem_filter.mp hi).2 e he hc)⟩
    have hlim := (card_le_card hsubset).trans (hd U hs hf)
    rw [hrk] at hlim
    exact ht.trans (Nat.add_le_add_right hlim _)
  obtain ⟨T,hm,hp⟩ := (exists_common_isBase_iff M N (hE.trans hN.symm) hrN).mpr cut
  refine ⟨hm.finite.toFinset,base_is_rainbow M E col hr ?_ ?_⟩
  · simpa
  · simpa using hp

/-- Integral realization of fractional rainbow columns. This fixes the
marginal of every edge label, and bounds the size of the support. -/
theorem rainbow_distribution (hE : M.E = (E : Set α)) (hr : rank M = n)
    (hc : E.image col = univ)
    (x : α → ℝ) (hx : ∀ e ∈ E, 0 ≤ x e)
    (hmass : ∀ i, ∑ e ∈ E.filter (fun a => col a = i), x e = 1)
    (hrk : ∀ A ⊆ E, M.IsFlat (A : Set α) → ∑ e ∈ A, x e ≤ (rk M (A : Set α) : ℝ)) :
    ∃ (T : Finset (Finset α)) (w : Finset α → ℝ),
      T.card ≤ E.card+1 ∧ (∀ B ∈ T, Rainbow M col B) ∧
      (∀ B ∈ T, 0 ≤ w B) ∧ (∑ B ∈ T, w B = 1) ∧
      ∀ e ∈ E, x e = ∑ B ∈ T, w B * (if e ∈ B then 1 else 0) := by
  classical
  let N := partitionMatroid E col (fun _ => 1)
  have heq : ∀ A : Finset α, ∑ e ∈ A, x e =
       ∑ i ∈ A.image col, ∑ e ∈ A.filter (fun a => col a = i), x e :=
    fun A => (sum_fiberwise_of_maps_to (s := A) (t := A.image col) (g := col)
      (fun a ha => mem_image_of_mem col ha) x).symm
  have hp : ∀ A ⊆ E, ∑ e ∈ A, x e ≤ (rk N (A : Set α) : ℝ) := by
    intro A ha
    rw [heq,show rk N (A : Set α) = (A.image col).card from part_rank E col ha]
    calc
      _ ≤ ∑ _i ∈ A.image col, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        rw [← hmass i]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ha)
          (fun a ha _ => hx a (mem_filter.mp ha).1)
      _ = _ := by simp
  have htot : ∑ e ∈ E, x e = (rank M : ℝ) := by
    rw [heq,hc,hr];simp [hmass]
  have hmat : ∀ A ⊆ E, ∑ e ∈ A, x e ≤ (rk M (A : Set α) : ℝ) := by
    intro A ha
    obtain ⟨U,hs,hf,hau,he⟩ := close_set M E hE ha
    rw [← he]
    exact le_trans (sum_le_sum_of_subset_of_nonneg hau (fun e he _ => hx e (hs he)))
      (hrk U hs hf)
  obtain ⟨T,w,ht,hb,hw,hs,hx'⟩ := edmonds_intersection_caratheodory M N E hE rfl
    (hr.trans (full_rank E col hc).symm) x hmat hp htot
  exact ⟨T,w,ht,fun B hB => base_is_rainbow M E col hr (hb B hB).1 (hb B hB).2,hw,hs,hx'⟩

end RotaSeries.P05

