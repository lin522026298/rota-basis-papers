module
public import RotaSeries.P04.SparseExtra
public import RotaSeries.P04.EvenSwitch

/-!
# At least two common directions

If a column misses a common direction, its word differs in at most
one position from that of any third column. To prove this we align
the maximizing pair at the first discrepancy. A column missing a
different common direction rules out the second discrepancy.
-/

@[expose] public section
namespace RotaSeries.P04.Peak
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C : Fin m → Finset α} {i j k l : Fin m} {t : α}

lemma active_avoids {X Y : Finset α} {x : α} (h : x ∈ active X Y) : x ∉ X ∩ Y := by
  intro hm
  obtain ⟨hx,hy⟩ := mem_inter.mp hm
  rcases mem_union.mp h with h|h
  · exact (mem_sdiff.mp h).2 hy
  · exact (mem_sdiff.mp h).2 hx

lemma at_most_one_disagreement (p : Peak F good C i j) (ctx : SparseContext F E good)
    (absent : ∀ x ∈ E, ∃ a, x ∉ C a) (hb : 2 ≤ (C i ∩ C j).card)
    (ht : t ∈ missing (C i) (C j) (C k)) (hli : l ≠ i) (hlj : l ≠ j) :
    ((active (C i) (C j) ∩ C k) \ C l).card ≤ 1 := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((C i ∩ C j).erase t).card by
    have := card_erase_add_one (mem_sdiff.mp ht).1
    omega)
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  obtain ⟨n,hvn⟩ := absent v (ctx.inside p.solo.ok i (mem_inter.mp hv).1)
  have hvm : v ∈ missing (C i) (C j) (C n) := mem_sdiff.mpr ⟨hv,hvn⟩
  have hvk : v ∈ C k := by
    by_contra hn
    exact hne (card_le_one.mp (p.gap_bound ctx k).1 _ (mem_sdiff.mpr ⟨hv,hn⟩) _ ht)
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hx,hxl⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hyl⟩ := mem_sdiff.mp hy
  obtain ⟨hxm,hxk⟩ := mem_inter.mp hx
  obtain ⟨hym,hyk⟩ := mem_inter.mp hy
  obtain ⟨a,ha⟩ := pick_active (p.split ctx he k) hxm hxk
  obtain ⟨D,pd,dk,_,_,_,hint,_⟩ := p.align_one ctx he ⟨t,ht⟩ a
  obtain ⟨hki,hkj⟩ := missing_ne ht
  obtain ⟨hni,hnj⟩ := missing_ne hvm
  rw [ha] at hint
  have h₁ : x ∈ missing (D i) (D k) (D l) := by
    unfold missing
    rw [dk k hki hkj,dk l hli hlj,hint]
    exact mem_sdiff.mpr ⟨mem_insert_self _ _,hxl⟩
  have h₂ : v ∈ missing (D i) (D k) (D n) := by
    unfold missing
    rw [dk k hki hkj,dk n hni hnj,hint]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_inter.mpr ⟨hv,hvk⟩),hvn⟩
  have hxv : x ≠ v := fun h => active_avoids hxm (h.symm ▸ hv)
  have hy' : y ∈ active (D i) (D k) := by
    rw [dk k hki hkj]
    apply mem_union_right
    refine mem_sdiff.mpr ⟨hyk,?_⟩
    intro hiy
    have hi : y ∈ D i ∩ C k := mem_inter.mpr ⟨hiy,hyk⟩
    rw [hint] at hi
    rcases mem_insert.mp hi with h|h
    · exact hxy h.symm
    · exact active_avoids hym (mem_inter.mp h).1
  have ht' := pd.agree_distinct ctx h₁ h₂ hxv y hy'
  rw [dk l hli hlj,dk n hni hnj] at ht'
  exact hyl (ht'.mpr ((p.agree_distinct ctx ht hvm hne.symm y hym).mp hyk))

lemma near_agreeing_support (p : Peak F good C i j) (ctx : SparseContext F E good)
    (absent : ∀ x ∈ E, ∃ a, x ∉ C a) (hb : 2 ≤ (C i ∩ C j).card)
    (ht : t ∈ missing (C i) (C j) (C k)) (hli : l ≠ i) (hlj : l ≠ j) :
    (((C i ∩ C j) ∪ (active (C i) (C j) ∩ C k)) \ C l).card ≤ 1 := by
  by_cases hm : (missing (C i) (C j) (C l)).Nonempty
  · have hsub : ((C i ∩ C j) ∪ (active (C i) (C j) ∩ C k)) \ C l ⊆
        missing (C i) (C j) (C l) := by
      intro x hx
      obtain ⟨hx,hxl⟩ := mem_sdiff.mp hx
      rcases mem_union.mp hx with h|h
      · exact mem_sdiff.mpr ⟨h,hxl⟩
      obtain ⟨hx',hxk⟩ := mem_inter.mp h
      exact False.elim (hxl ((p.agree_missing ctx absent hb ⟨t,ht⟩ hm x hx').mp hxk))
    exact (card_le_card hsub).trans (p.gap_bound ctx l).1
  · apply le_trans _ (p.at_most_one_disagreement ctx absent hb ht hli hlj)
    apply card_le_card
    intro x hx
    obtain ⟨hx,hxl⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hx with h|h
    · exact False.elim (hm ⟨x,mem_sdiff.mpr ⟨h,hxl⟩⟩)
    exact mem_sdiff.mpr ⟨h,hxl⟩

/-- Normalize a maximizing pair when it has at least two common
directions. Except for the designated far column, every other column
is then at distance one from the bad support. An unused outside
direction exists for the subsequent exchange argument. -/
theorem many_case (p : Peak F good C i j) (ctx : SparseContext F E good)
    (absent : ∀ x ∈ E, ∃ k, x ∉ C k) (full : univ.biUnion C = E)
    (hb : 2 ≤ (C i ∩ C j).card) :
    ∃ D, Peak F good D i j ∧ univ.biUnion D = E ∧
      2 ≤ (D i ∩ D j).card ∧
      (∀ k, k ≠ i → k ≠ j → (D i \ D k).card = 1) ∧
      ∃ w ∈ E, w ∉ D i ∪ D j := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (C i ∩ C j).card by omega)
  obtain ⟨k,hk⟩ := absent t (ctx.inside p.solo.ok i (mem_inter.mp ht).1)
  have hm : t ∈ missing (C i) (C j) (C k) := mem_sdiff.mpr ⟨ht,hk⟩
  obtain ⟨w,⟨hw,hpartner⟩,_⟩ := p.extra_partner ctx absent ht
  have hwk : w ∈ C k := not_not.mp (mt (hpartner k).mpr hk)
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  have hword := ((p.gap_bound ctx k).2 ⟨t,hm⟩).2
  obtain ⟨D,pd,dk,di,_,hi,hu,hfull⟩ := p.switch_even ctx he hword
  refine ⟨D,pd,hfull.trans full,by rwa [hi],?_,w,ctx.inside p.solo.ok k hwk,by rwa [hu]⟩
  intro l hli hlj
  have hl := p.near_agreeing_support ctx absent hb hm hli hlj
  have hle : (D i \ D l).card ≤ 1 := by
    rw [dk l hli hlj,di,left_word (p.split ctx he k)]
    exact hl
  have ho := ctx.odd pd.solo hli.symm
  omega

end RotaSeries.P04.Peak
