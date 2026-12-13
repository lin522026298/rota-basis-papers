module
public import RotaSeries.P04.EvenSwitch

/-! # Normal forms for zero and one common direction -/
@[expose] public section
namespace RotaSeries.P04.Peak
open Finset SparseContext
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {X Y Z E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k : Fin m}

/-- With disjoint extreme supports an even switch makes two of the
good columns identical as sets of directions. -/
theorem zero_case (p : Peak F good C i j) (ctx : SparseContext F E good)
    (hm : r ≤ m) (full : univ.biUnion C = E) (h : (C i ∩ C j).card = 0) :
    ∃ D, Peak F good D i j ∧ univ.biUnion D = E ∧ ∃ k, i ≠ k ∧ j ≠ k ∧
      Disjoint (D i) (D j) ∧ D k = D j := by
  have h₁ := p.far
  have h₂ := card_sdiff_add_card_inter (C i) (C j)
  rw [F.size p.solo.ok,h] at h₂
  have ht : ({i,j} : Finset (Fin m)).card < (univ : Finset (Fin m)).card := by
    rw [card_univ,Fintype.card_fin]
    have := card_le_two (a:=i) (b:=j)
    omega
  obtain ⟨k,_,hne⟩ := exists_mem_notMem_of_card_lt_card ht
  have hki : k ≠ i := fun he => hne (mem_insert.mpr (Or.inl he))
  have hkj : k ≠ j := fun he => hne (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))
  have hT := card_eq_zero.mp h
  have hdis := disjoint_iff_inter_eq_empty.mpr hT
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  let S := zeros (C i) (C j) (C k)
  have hs : S.card % 2 = 0 := by
    have h₃ := ctx.odd p.solo p.ne
    have h₄ := ctx.odd p.solo hki.symm
    have h₅ := card_sdiff_add_card_inter (C i) (C k)
    rw [F.size p.solo.ok] at h₅
    unfold S
    rw [zeros_count,sdiff_eq_self_of_disjoint hdis]
    omega
  obtain ⟨D,q,dk,di,_,inter,un,eq⟩ := p.switch_even ctx he hs
  refine ⟨D,q,eq.trans full,k,hki.symm,hkj.symm,
    disjoint_iff_inter_eq_empty.mpr (inter.trans hT),?_⟩
  have hu : C k ⊆ C i ∪ C j := by
    have hx := p.extra_size ctx k
    rw [missing,hT,empty_sdiff,card_empty] at hx
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hx)
  have hi : D i ∩ C k = ∅ := by
    have hal : Aligned (C k) S ∅ := by intro x;simp [S,zeros]
    rw [di,agreement (p.split ctx he k) hal,hT]
    simp
  apply eq_of_subset_of_card_le _ (by rw [F.size q.solo.ok,F.size q.solo.ok])
  rw [dk k hki hkj]
  intro z hz
  rw [← un] at hu
  exact (mem_union.mp (hu hz)).resolve_left (fun h =>
    notMem_empty _ (hi ▸ mem_inter.mpr ⟨h,hz⟩))

/-- When only t is shared, align the active choices of a third
column missing t with the offending support. -/
theorem one_case (p : Peak F good C i j) (ctx : SparseContext F E good)
    (absent : ∀ x ∈ E, ∃ k, x ∉ C k) (full : univ.biUnion C = E)
    (h : (C i ∩ C j).card = 1) :
    ∃ D, Peak F good D i j ∧ univ.biUnion D = E ∧ ∃ k t w, i ≠ k ∧ j ≠ k ∧
      D i ∩ D j = {t} ∧ w ∉ D i ∪ D j ∧ D k = sw (D i) t w := by
  obtain ⟨t,ht⟩ := card_eq_one.mp h
  obtain ⟨ti,tj⟩ := mem_inter.mp (show t ∈ C i ∩ C j by rw [ht];simp)
  obtain ⟨k,hk⟩ := absent t (ctx.inside p.solo.ok i ti)
  have hki : k ≠ i := fun he => hk (he.symm ▸ ti)
  have hkj : k ≠ j := fun he => hk (he.symm ▸ tj)
  have hmiss : missing (C i) (C j) (C k) = {t} := by
    ext z
    rw [missing,ht,mem_sdiff,mem_singleton]
    grind
  have hsz := p.extra_size ctx k
  rw [hmiss,card_singleton] at hsz
  obtain ⟨w,hw⟩ := card_eq_one.mp hsz
  have hwu := (mem_sdiff.mp (show w ∈ extra (C i) (C j) (C k) by rw [hw];simp)).2
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  have hs : (word (C i) (C j) (C k)).card % 2 = 0 := by
    have h₁ := distance_count (C i) (C j) (C k)
    rw [hmiss,card_singleton] at h₁
    have := ctx.odd p.solo hki.symm
    omega
  obtain ⟨D,q,dk,di,_,inter,un,eq⟩ := p.switch_even ctx he hs
  refine ⟨D,q,eq.trans full,k,t,w,hki.symm,hkj.symm,inter.trans ht,
    by rw [un];exact hwu,?_⟩
  rw [dk k hki hkj,di,left_word (p.split ctx he k)]
  ext z
  have ht' : z ∈ C i ∧ z ∈ C j ↔ z = t := by rw [← mem_inter,ht,mem_singleton]
  have hw' : z ∈ C k ∧ ¬(z ∈ C i ∨ z ∈ C j) ↔ z = w := by
    rw [← mem_union,← mem_sdiff,← mem_singleton,← hw];rfl
  have hnt : z = t → z ∉ C k := fun h => h.symm ▸ hk
  simp only [sw,active,mem_insert,mem_union,mem_erase,mem_sdiff,mem_inter]
  tauto

end RotaSeries.P04.Peak
