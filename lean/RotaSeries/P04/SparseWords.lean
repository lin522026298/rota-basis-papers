module
public import RotaSeries.P04.SparseMax

/-!
# The words of a maximizing pair

For any third column, an even subset of the active pairs can be
switched so as to disagree with it everywhere except possibly at one
position. Thus it omits at most one common direction. If it omits one,
we can prescribe the unique position of agreement.
-/

@[expose] public section
namespace RotaSeries.P04.Peak
open Finset SparseContext
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {X Y Z E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k : Fin m}

def leftSet (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) :=
  change X Subtype.val (fun a => (e a).val) S

def rightSet (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) :=
  change Y (fun a => (e a).val) Subtype.val S

def pick (Z : Finset α) (e : ↥(X \ Y) ≃ ↥(Y \ X)) (a : ↥(X \ Y)) :=
  if a.val ∈ Z then a.val else (e a).val

lemma pick_mem {e : ↥(X \ Y) ≃ ↥(Y \ X)} (h : splits Z e) (p : ↥(X \ Y)) :
    pick Z e p ∈ Z ∧ pick Z e p ∈ active X Y := by
  unfold pick
  split
  · next hp => exact ⟨hp,mem_union_left _ p.property⟩
  · next hp => exact ⟨not_not.mp (mt (h p).mpr hp),mem_union_right _ (e p).property⟩

lemma pick_out (Z : Finset α) (e : ↥(X \ Y) ≃ ↥(Y \ X)) (p : ↥(X \ Y)) :
    pick Z e p ∉ X ∩ Y := by
  intro hm
  unfold pick at hm
  split at hm
  · exact (mem_sdiff.mp p.property).2 (mem_inter.mp hm).2
  · exact (mem_sdiff.mp (e p).property).2 (mem_inter.mp hm).1

lemma left_desc (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) :
    leftSet e S = X ∩ Y ∪ (univ \ S).image Subtype.val ∪ S.image (fun a => (e a).val) := by
  have h : Frame Y X (X ∩ Y) (Y \ X) (fun a : ↥(X \ Y) => a.val) :=
    ⟨Subtype.val_injective,by ext; simp,inter_comm _ _,rfl⟩
  rw [leftSet,change,h.remaining]

lemma left_cover (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) :
    X ∩ Y ⊆ leftSet e S ∧ leftSet e S ⊆ X ∪ Y := by
  constructor
  · rw [left_desc]
    exact subset_union_left.trans subset_union_left
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact mem_union_left _ (mem_sdiff.mp h).1
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_sdiff.mp (e p).property).1

lemma right_cover (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) :
    X ∩ Y ⊆ rightSet e S ∧ rightSet e S ⊆ X ∪ Y := by
  constructor
  · intro a ha
    obtain ⟨hx,hy⟩ := mem_inter.mp ha
    apply mem_union_left
    refine mem_sdiff.mpr ⟨hy,?_⟩
    intro hm
    obtain ⟨p,_,rfl⟩ := mem_image.mp hm
    exact (mem_sdiff.mp (e p).property).2 hx
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact mem_union_right _ (mem_sdiff.mp h).1
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_sdiff.mp p.property).1

def Aligned (Z : Finset α) (S R : Finset ↥(X \ Y)) :=
  ∀ x : ↥(X \ Y), (x ∈ S ↔ x.val ∈ Z) ↔ x ∉ R

lemma agreement {e : ↥(X \ Y) ≃ ↥(Y \ X)} (h : splits Z e)
    {S R : Finset ↥(X \ Y)} (hs : Aligned Z S R) :
    leftSet e S ∩ Z = (X ∩ Y) ∩ Z ∪ R.image (pick Z e) := by
  rw [left_desc]
  ext a
  constructor
  · intro ha
    obtain ⟨hm,hz⟩ := mem_inter.mp ha
    rcases mem_union.mp hm with hm|hm
    · rcases mem_union.mp hm with hm|hm
      · exact mem_union_left _ (mem_inter.mpr ⟨hm,hz⟩)
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      have hr : p ∈ R := by
        by_contra hn
        exact (mem_sdiff.mp hp).2 (((hs p).mpr hn).mpr hz)
      exact mem_union_right _ (mem_image.mpr ⟨p,hr,by simp [pick,hz]⟩)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      have hn : p.val ∉ Z := fun hpz => (h p).mp hpz hz
      have hr : p ∈ R := by
        by_contra hr
        exact hn (((hs p).mpr hr).mp hp)
      exact mem_union_right _ (mem_image.mpr ⟨p,hr,by simp [pick,hn]⟩)
  · intro ha
    rcases mem_union.mp ha with ha|ha
    · exact mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_inter.mp ha).1),
        (mem_inter.mp ha).2⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    refine mem_inter.mpr ⟨?_,(pick_mem h p).1⟩
    have hn : ¬ (p ∈ S ↔ p.val ∈ Z) := fun he => (hs p).mp he hp
    unfold pick
    split
    · next hz =>
      have hm : p ∉ S := fun hh => hn (iff_of_true hh hz)
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _
        (mem_sdiff.mpr ⟨mem_univ p,hm⟩)))
    · next hz =>
      have hm : p ∈ S := by by_contra hh; exact hn (iff_of_false hh hz)
      exact mem_union_right _ (mem_image_of_mem _ hm)

lemma even_changes (X Y Z : Finset α) (p : ↥(X \ Y)) :
    ∃ S R : Finset ↥(X \ Y), S.card % 2 = 0 ∧ Aligned Z S R ∧
      (if (zeros X Y Z).card % 2 = 0 then R = ∅ else R = {p}) := by
  let T := zeros X Y Z
  by_cases he : T.card % 2 = 0
  · refine ⟨T,∅,he,?_,?_⟩
    · intro a; simp [T,zeros]
    · change (if T.card % 2 = 0 then _ else _)
      rw [ite_eq_left he]
  by_cases hp : p ∈ T
  · refine ⟨T.erase p,{p},?_,?_,?_⟩
    · have h := card_erase_add_one hp
      omega
    · intro a
      by_cases h : a = p
      · subst a
        have h1 : p.val ∈ Z := (mem_filter.mp hp).2
        simp [h1]
      · simp [h,T,zeros]
    · change (if T.card % 2 = 0 then _ else _)
      rw [ite_eq_right he]
  · refine ⟨insert p T,{p},?_,?_,?_⟩
    · rw [card_insert_of_notMem hp];omega
    · intro a
      by_cases h : a = p
      · subst a
        have h1 : p.val ∉ Z := fun hh => hp (mem_filter.mpr ⟨mem_univ p,hh⟩)
        simp [h1]
      · simp [h,T,zeros]
    · change (if T.card % 2 = 0 then _ else _)
      rw [ite_eq_right he]

variable {e : ↥(C i \ C j) ≃ ↥(C j \ C i)}

lemma even_move (p : Peak F good C i j) (ctx : SparseContext F E good)
    (he : Coupled F C i j e) {S : Finset ↥(C i \ C j)} (hs : S.card % 2 = 0) :
    ∃ D, OneBad F good D i ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      D i = leftSet e S ∧ D j = rightSet e S := by
  obtain ⟨D,hd,dk,di,dj⟩ := he S
  obtain ⟨hi,hj⟩ := ((ctx.parity p.solo p.ne e he S).1 hs)
  refine ⟨D,⟨hd,by rw [di];exact hi,?_⟩,dk,di,dj⟩
  intro k hki
  by_cases hkj : k = j
  · rw [hkj,dj]; exact hj
  rw [dk k hki hkj]
  exact p.solo.rest k hki


lemma left_zero (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) (p : ↥(X \ Y)) :
    p.val ∈ leftSet e S ↔ p ∉ S := by
  have h1 := (mem_sdiff.mp p.property).1
  have h2 : p.val ∉ S.image (fun a => (e a).val) := by
    intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    exact (mem_sdiff.mp (e a).property).2 (ha.symm ▸ h1)
  have h3 : p.val ∈ S.image Subtype.val ↔ p ∈ S := by
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := mem_image.mp h
      exact Subtype.ext he ▸ ha
    · exact mem_image_of_mem _
  simp only [leftSet,change,mem_union,mem_sdiff,h1,h2,h3,true_and,or_false]

lemma left_one (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) (p : ↥(X \ Y)) :
    (e p).val ∈ leftSet e S ↔ p ∈ S := by
  have h1 := (mem_sdiff.mp (e p).property).2
  rw [leftSet,change,mem_union]
  constructor
  · rintro (ha|ha)
    · exact False.elim (h1 (mem_sdiff.mp ha).1)
    obtain ⟨a,ha,he⟩ := mem_image.mp ha
    exact e.injective (Subtype.ext he) ▸ ha
  · exact fun h => Or.inr (mem_image_of_mem _ h)

lemma left_split (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) : splits (leftSet e S) e :=
  fun a => by rw [left_zero,left_one]

lemma prescribe_agreement (p : Peak F good C i j) (ctx : SparseContext F E good)
    (he : Coupled F C i j e) (hki : k ≠ i) (hkj : k ≠ j) (a : ↥(C i \ C j)) :
    ∃ D, OneBad F good D i ∧ (∀ t, t ≠ i → t ≠ j → D t = C t) ∧
      (C i ∩ C j ⊆ D i ∧ D i ⊆ C i ∪ C j) ∧
      (C i ∩ C j ⊆ D j ∧ D j ⊆ C i ∪ C j) ∧ splits (D i) e ∧
      (if (zeros (C i) (C j) (C k)).card % 2 = 0 then
        D i ∩ C k = (C i ∩ C j) ∩ C k
       else D i ∩ C k = insert (pick (C k) e a) ((C i ∩ C j) ∩ C k)) := by
  obtain ⟨S,R,hs,hal,hr⟩ := even_changes (C i) (C j) (C k) a
  obtain ⟨D,l,dk,di,dj⟩ := p.even_move ctx he hs
  refine ⟨D,l,dk,by rw [di];exact left_cover _ _,by rw [dj];exact right_cover _ _,by rw [di];exact left_split _ _,?_⟩
  rw [di,agreement (p.split ctx he k) hal]
  split at hr
  · rename_i h
    rw [ite_eq_left h,hr,image_empty,union_empty]
  · rename_i h
    rw [ite_eq_right h,hr,image_singleton,union_singleton]

lemma gap_bound (p : Peak F good C i j) (ctx : SparseContext F E good)
    (k : Fin m) :
    (missing (C i) (C j) (C k)).card ≤ 1 ∧
    ((missing (C i) (C j) (C k)).Nonempty →
      (zeros (C i) (C j) (C k)).card % 2 = 1 ∧
      (word (C i) (C j) (C k)).card % 2 = 0) := by
  by_cases hki : k = i
  · subst k
    have he : missing (C i) (C j) (C i) = ∅ := sdiff_eq_empty_iff_subset.mpr inter_subset_left
    simp [he]
  by_cases hkj : k = j
  · subst k
    have he : missing (C i) (C j) (C j) = ∅ := sdiff_eq_empty_iff_subset.mpr inter_subset_right
    simp [he]
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  obtain ⟨x,hx⟩ := card_pos.mp (by have := p.far;omega : 0 < (C i \ C j).card)
  obtain ⟨D,l,dk,_,_,_,hd⟩ := p.prescribe_agreement ctx he hki hkj ⟨x,hx⟩
  have hmax := p.largest D i k l
  rw [dk k hki hkj] at hmax
  have ho := ctx.odd p.solo (Ne.symm hki)
  rw [distance_count (C i) (C j) (C k)] at ho
  have h1 := card_sdiff_add_card_inter (D i) (C k)
  have h2 := card_sdiff_add_card_inter (C i) (C j)
  have h3 := card_sdiff_add_card_inter (C i ∩ C j) (C k)
  rw [F.size l.ok] at h1
  rw [F.size p.solo.ok] at h2
  unfold missing at *
  split at hd
  · rw [hd] at h1
    exact ⟨by omega,fun he => by have := card_pos.mpr he;omega⟩
  · rename_i hn
    rw [hd,card_insert_of_notMem (fun hm => pick_out _ _ _ (mem_inter.mp hm).1)] at h1
    exact ⟨by omega,fun he => by have := card_pos.mpr he;omega⟩

lemma align_one (p : Peak F good C i j) (ctx : SparseContext F E good)
    (he : Coupled F C i j e)
    (hg : (missing (C i) (C j) (C k)).Nonempty) (a : ↥(C i \ C j)) :
    ∃ D, Peak F good D i k ∧ (∀ t, t ≠ i → t ≠ j → D t = C t) ∧
      (C i ∩ C j ⊆ D i ∧ D i ⊆ C i ∪ C j) ∧
      (C i ∩ C j ⊆ D j ∧ D j ⊆ C i ∪ C j) ∧ splits (D i) e ∧
      D i ∩ C k = insert (pick (C k) e a) ((C i ∩ C j) ∩ C k) ∧
      (D i \ C k).card = (C i \ C j).card := by
  have hki : k ≠ i := by
    rintro rfl
    obtain ⟨t,ht⟩ := hg
    exact (mem_sdiff.mp ht).2 (mem_inter.mp (mem_sdiff.mp ht).1).1
  have hkj : k ≠ j := by
    rintro rfl
    obtain ⟨t,ht⟩ := hg
    exact (mem_sdiff.mp ht).2 (mem_inter.mp (mem_sdiff.mp ht).1).2
  obtain ⟨D,l,dk,di,dj,sp,hd⟩ := p.prescribe_agreement ctx he hki hkj a
  have h := p.gap_bound ctx k
  have ho := (h.2 hg).1
  rw [ite_eq_right (by omega : ¬ (zeros (C i) (C j) (C k)).card % 2 = 0)] at hd
  have heq : (D i \ C k).card = (C i \ C j).card := by
    have h1 := card_sdiff_add_card_inter (D i) (C k)
    have h2 := card_sdiff_add_card_inter (C i) (C j)
    have h3 := card_sdiff_add_card_inter (C i ∩ C j) (C k)
    rw [F.size l.ok,hd,card_insert_of_notMem (fun hm => pick_out _ _ _ (mem_inter.mp hm).1)] at h1
    rw [F.size p.solo.ok] at h2
    have h4 := card_pos.mpr hg
    have h5 := h.1
    unfold missing at h4 h5
    omega
  refine ⟨D,⟨l,?_,?_⟩,dk,di,dj,sp,hd,heq⟩
  · rw [dk k hki hkj,heq]
    exact p.far
  · rw [dk k hki hkj,heq]
    exact p.largest

lemma split_counts (p : Peak F good C i j) (ctx : SparseContext F E good)
    (k : Fin m) : (active (C i) (C j) ∩ C k).card = (C i \ C j).card := by
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  exact split_count (p.split ctx he k)

lemma extra_size (p : Peak F good C i j) (ctx : SparseContext F E good)
    (k : Fin m) : (extra (C i) (C j) (C k)).card = (missing (C i) (C j) (C k)).card := by
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  exact extra_count (p.split ctx he k) ((F.size p.solo.ok k).trans (F.size p.solo.ok i).symm)

end RotaSeries.P04.Peak
