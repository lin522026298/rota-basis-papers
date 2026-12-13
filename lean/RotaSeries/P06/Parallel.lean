module
public import RotaSeries.P06.Overlap

/-! # Replacing entries by parallel copies and grouping at most three row types. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06

variable {α ι : Type*} {M : Matroid α} [M.Finite] [Fintype ι]

/-- We label a parallel class by its rank-one flat. Every entry of a
basis is a nonloop, and all rank-one flats contain the same loops. -/
def classes (M : Matroid α) (B : Set α) : Set (Set α) :=
  (fun e => M.closure {e}) '' B

/-- Replacing the entries of a basis independently by parallel elements
still lists a basis, with no two replacements coinciding. -/
lemma replace_parallel {f g : ι → α} (hc : Fintype.card ι = rank M)
    (hf : M.IsBase (Set.range f)) (hg : ∀ i, g i ∈ M.E)
    (h : ∀ i, M.closure {g i} = M.closure {f i}) :
    M.IsBase (Set.range g) ∧ Function.Injective g := by
  have hs : Set.range f ⊆ M.closure (Set.range g) := by
    rintro _ ⟨i,rfl⟩
    apply M.closure_mono (show {g i} ⊆ Set.range g from Set.singleton_subset_iff.mpr
      (Set.mem_range_self i))
    rw [h i]
    exact M.mem_closure_of_mem' (Set.mem_singleton _) (hf.subset_ground (Set.mem_range_self i))
  have hm := rk_mono (M := M) hs
  rw [rk_closure, rk_eq_ncard_of_indep hf.indep, ncard_eq_rank_of_isBase hf] at hm
  have hl := rk_le_ncard (M := M) (Set.finite_range g)
  have hu : (Set.range g).ncard ≤ rank M := by
    rw [← Set.image_univ, ← hc, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le
  have he := le_antisymm hu (hm.trans hl)
  constructor
  · apply (isBase_iff_indep_ncard (Set.finite_range g)).mpr
    refine ⟨?_,he⟩
    apply (indep_iff_rk_eq_ncard (Set.finite_range g) (Set.range_subset_iff.mpr hg)).mpr
    exact le_antisymm hl (hu.trans hm)
  · apply Set.injOn_univ.mp
    refine Set.injOn_of_ncard_image_eq ?_ Set.finite_univ
    rw [Set.image_univ,he,Set.ncard_univ,Nat.card_eq_fintype_card,hc]

lemma restore_parallel {B : Set α} {f : ι → α} (hc : Fintype.card ι = rank M)
    (hf : M.IsBase (Set.range f)) (hB : M.IsBase B)
    (h : classes M (Set.range f) = classes M B) :
    ∃ g : ι → α, Set.BijOn g Set.univ B ∧ ∀ i, M.closure {g i} = M.closure {f i} := by
  have hh (i : ι) : M.closure {f i} ∈ classes M B := by
    rw [← h]
    exact ⟨f i, Set.mem_range_self i, rfl⟩
  unfold classes at hh
  choose g hg hgf using hh
  obtain ⟨hb,hi⟩ := replace_parallel hc hf (fun i => hB.subset_ground (hg i)) hgf
  have he := Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hg)
    (by rw [ncard_eq_rank_of_isBase hB,ncard_eq_rank_of_isBase hb]) (M.ground_finite.subset hB.subset_ground)
  refine ⟨g,?_,hgf⟩
  rw [← he,← Set.image_univ]
  exact hi.bijOn_image

/-- A function with at most three values has three representatives.
If there are fewer than three values the representatives may repeat. -/
lemma representatives {β : Type*} [Nonempty ι] (t : ι → β)
    (h : (Set.range t).ncard ≤ 3) :
    ∃ i j k, ∀ l, t l = t i ∨ t l = t j ∨ t l = t k := by
  classical
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  by_cases hj : ∀ j, t j = t i
  · exact ⟨i,i,i,fun l => Or.inl (hj l)⟩
  push Not at hj
  obtain ⟨j,ji⟩ := hj
  by_cases hk : ∀ k, t k = t i ∨ t k = t j
  · exact ⟨i,j,j,fun l => (hk l).imp_right Or.inl⟩
  push Not at hk
  obtain ⟨k,ki,kj⟩ := hk
  refine ⟨i,j,k,fun l => ?_⟩
  by_contra! hn
  have he : ({t l,t k,t j,t i} : Set β) ⊆ Set.range t := by
    simp [Set.insert_subset_iff]
  have hr := (Set.ncard_le_ncard he (Set.finite_range t)).trans h
  rw [Set.ncard_insert_of_notMem (by simp [hn.1,hn.2.1,hn.2.2]),
      Set.ncard_insert_of_notMem (by simp [ki,kj]),
      Set.ncard_insert_of_notMem (by simp [ji]),Set.ncard_singleton] at hr
  omega

/-- Sort the rows by their values, keeping an explicit inverse labelling. -/
lemma group_three {β : Type*} (t : ι → β) {p q x : β}
    (h : ∀ l, t l = p ∨ t l = q ∨ t l = x) :
    ∃ (a b c : ℕ) (e : (Fin a ⊕ Fin b ⊕ Fin c) ≃ ι),
      (∀ r, t (e (.inl r)) = p) ∧ (∀ r, t (e (.inr (.inl r))) = q) ∧
      (∀ r, t (e (.inr (.inr r))) = x) := by
  classical
  let A := {i : ι // t i = p}
  let D := {i : ι // ¬t i = p}
  let B := {i : D // t i.val = q}
  let C := {i : D // ¬t i.val = q}
  let f := (Fintype.equivFin A).symm
  let g := (Fintype.equivFin B).symm
  let u := (Fintype.equivFin C).symm
  let bc := (Equiv.sumCongr g u).trans (Equiv.sumCompl (fun i : D => t i.val = q))
  let e := (Equiv.sumCongr f bc).trans (Equiv.sumCompl (fun i : ι => t i = p))
  exact ⟨_,_,_,e,fun r => (f r).property,fun r => (g r).property,fun r =>
    ((h (u r).val.val).resolve_left (u r).val.property).resolve_left (u r).property⟩

end RotaSeries.P06
