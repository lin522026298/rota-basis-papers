module
public import RotaSeries.P04.SparseWords

/-!
# The extra directions

In a new maximizing pair agreeing at one active position, the active
set loses exactly that pair and gains the missing common element and
its replacement. Counting the active directions in any column now
shows that it splits the new pair too.
-/

@[expose] public section
namespace RotaSeries.P04.Peak
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {X Y Z R T U W E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k l : Fin m} {t w : α}

lemma active_size (hx : X.card = r) (hy : Y.card = r) :
    (active X Y).card = 2*(X \ Y).card := by
  have hd : Disjoint (X \ Y) (Y \ X) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)
  rw [active,card_union_of_disjoint hd,card_sdiff,card_sdiff,inter_comm,hx,hy]
  omega

lemma active_diff (hd : X ∩ Y ⊆ R) (hu : R ⊆ X ∪ Y) :
    active R Z \ active X Y = missing X Y Z ∪ extra X Y Z := by
  ext x
  have h1 : x ∈ X → x ∈ Y → x ∈ R := fun hx hy => hd (mem_inter.mpr ⟨hx,hy⟩)
  have h2 : x ∈ R → x ∈ X ∨ x ∈ Y := fun hr => mem_union.mp (hu hr)
  simp only [active,missing,extra,mem_sdiff,mem_inter,mem_union]
  tauto

lemma active_lost {e : ↥(X \ Y) ≃ ↥(Y \ X)}
    (a : ↥(X \ Y)) (hz : splits Z e) (hr : splits R e) (hp : pick Z e a ∈ R)
    (he : (active X Y).card = (active R Z).card)
    (hnew : active R Z \ active X Y = {t,w}) :
    active X Y \ active R Z = {a.val,(e a).val} := by
  have h1 : a.val ∈ R ↔ a.val ∈ Z := by
    unfold pick at hp
    split at hp
    · next h => exact iff_of_true hp h
    · next h => exact iff_of_false (fun ha => (hr a).mp ha hp) h
  have h2 : (e a).val ∈ R ↔ (e a).val ∈ Z := by
    have := hr a
    have := hz a
    tauto
  have hne : a.val ≠ (e a).val := fun h => (mem_sdiff.mp a.property).2
    (h.symm ▸ (mem_sdiff.mp (e a).property).1)
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · apply insert_subset
    · refine mem_sdiff.mpr ⟨mem_union_left _ a.property,?_⟩
      simp only [active,mem_union,mem_sdiff,h1]
      tauto
    · apply singleton_subset_iff.mpr
      refine mem_sdiff.mpr ⟨mem_union_right _ (e a).property,?_⟩
      simp only [active,mem_union,mem_sdiff,h2]
      tauto
  · have hcard : (active X Y \ active R Z).card = (active R Z \ active X Y).card := by
      rw [card_sdiff,card_sdiff,inter_comm,he]
    rw [hcard,hnew,card_pair hne]
    exact (card_insert_le _ _).trans (by simp)

lemma split_transport {x y : α} (hl : X \ Y = {x,y}) (hr : Y \ X = {t,w})
    (hc : (X ∩ W).card = (Y ∩ W).card) (h : x ∈ W ↔ y ∉ W)
    (hne : t ≠ w) : t ∈ W ↔ w ∉ W := by
  have he : ((Y \ X) ∩ W).card = ((X \ Y) ∩ W).card := by
    rw [show (Y \ X) ∩ W = (Y ∩ W) \ (X ∩ W) by ext;simp only [mem_sdiff,mem_inter];tauto,
      show (X \ Y) ∩ W = (X ∩ W) \ (Y ∩ W) by ext;simp only [mem_sdiff,mem_inter];tauto,
      card_sdiff,card_sdiff,inter_comm (Y ∩ W) (X ∩ W),hc]
  rw [hl,hr] at he
  have h1 : ({x,y} ∩ W : Finset α).card = 1 := by
    by_cases hx : x ∈ W
    · have hy := h.mp hx
      rw [show ({x,y} ∩ W : Finset α) = {x} by ext;simp only [mem_insert,mem_inter,mem_singleton];grind]
      exact card_singleton _
    · have hy := not_not.mp (mt h.mpr hx)
      rw [show ({x,y} ∩ W : Finset α) = {y} by ext;simp only [mem_insert,mem_inter,mem_singleton];grind]
      exact card_singleton _
  have h2 := he.trans h1
  constructor
  · intro ht hw
    have hs : ({t,w} : Finset α) ⊆ W := insert_subset ht (singleton_subset_iff.mpr hw)
    rw [inter_eq_left.mpr hs,card_pair hne] at h2
    omega
  · intro hw
    obtain ⟨a,ha⟩ := card_pos.mp (h2.symm ▸ Nat.one_pos)
    obtain ⟨hm,haW⟩ := mem_inter.mp ha
    rcases mem_insert.mp hm with rfl | h'
    · exact haW
    · exact False.elim (hw (mem_singleton.mp h' ▸ haW))

lemma split_extra (p : Peak F good C i j) (ctx : SparseContext F E good)
    (ht : t ∈ missing (C i) (C j) (C k))
    (hw : w ∈ extra (C i) (C j) (C k)) :
    ∀ l, t ∈ C l ↔ w ∉ C l := by
  obtain ⟨htT,htk⟩ := mem_sdiff.mp ht
  obtain ⟨hwk,hwn⟩ := mem_sdiff.mp hw
  obtain ⟨hti,htj⟩ := mem_inter.mp htT
  have hne : t ≠ w := fun h => htk (h.symm ▸ hwk)
  have hki : k ≠ i := fun h => htk (h.symm ▸ hti)
  have hkj : k ≠ j := fun h => htk (h.symm ▸ htj)
  have hm : missing (C i) (C j) (C k) = {t} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr ht) (by rw [card_singleton];exact (p.gap_bound ctx k).1) |>.symm
  have hx : extra (C i) (C j) (C k) = {w} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [p.extra_size ctx k,hm,card_singleton,card_singleton]) |>.symm
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  obtain ⟨x,hx'⟩ := card_pos.mp (by have := p.far;omega : 0 < (C i \ C j).card)
  let a : ↥(C i \ C j) := ⟨x,hx'⟩
  obtain ⟨D,pd,dk,di,_,hd,hint,hcard⟩ := p.align_one ctx he ⟨t,ht⟩ a
  have hn : active (D i) (C k) \ active (C i) (C j) = {t,w} := by
    rw [active_diff di.1 di.2,hm,hx]
    simp
  have hsize : (active (C i) (C j)).card = (active (D i) (C k)).card := by
    rw [active_size (F.size p.solo.ok i) (F.size p.solo.ok j),
        active_size (F.size pd.solo.ok i) (F.size p.solo.ok k),hcard]
  have hp : pick (C k) e a ∈ D i :=
    (mem_inter.mp (show pick (C k) e a ∈ D i ∩ C k by rw [hint];simp)).1
  have hl := active_lost a (p.split ctx he k) hd hp hsize hn
  intro l
  by_cases hli : l = i
  · subst l; exact iff_of_true hti (fun h => hwn (mem_union_left _ h))
  by_cases hlj : l = j
  · subst l; exact iff_of_true htj (fun h => hwn (mem_union_right _ h))
  have hc := pd.split_counts ctx l
  rw [dk k hki hkj,dk l hli hlj,hcard] at hc
  exact split_transport hl hn ((p.split_counts ctx l).trans hc.symm) (p.split ctx he l a) hne

/-- A common direction has a unique substitute outside the two
supports, provided it is absent from at least one column. -/
theorem extra_partner (p : Peak F good C i j) (ctx : SparseContext F E good)
    (absent : ∀ x ∈ E, ∃ k, x ∉ C k) (ht : t ∈ C i ∩ C j) :
    ∃! w, w ∉ C i ∪ C j ∧ ∀ k, t ∈ C k ↔ w ∉ C k := by
  obtain ⟨k,hk⟩ := absent _ (ctx.inside p.solo.ok i (mem_inter.mp ht).1)
  have hm : t ∈ missing (C i) (C j) (C k) := mem_sdiff.mpr ⟨ht,hk⟩
  have hp : 0 < (extra (C i) (C j) (C k)).card := by
    rw [p.extra_size ctx k]
    exact card_pos.mpr ⟨t,hm⟩
  obtain ⟨w,hw⟩ := card_pos.mp hp
  refine ⟨w,⟨(mem_sdiff.mp hw).2,p.split_extra ctx hm hw⟩,?_⟩
  rintro y ⟨hy,he⟩
  have hy' : y ∈ C k := not_not.mp (mt (he k).mpr hk)
  exact card_le_one.mp ((p.extra_size ctx k).le.trans (p.gap_bound ctx k).1)
    _ (mem_sdiff.mpr ⟨hy',hy⟩) _ hw

lemma pick_active {e : ↥(X \ Y) ≃ ↥(Y \ X)} (h : splits Z e)
    {x : α} (hx : x ∈ active X Y) (hz : x ∈ Z) :
    ∃ a, pick Z e a = x := by
  rcases mem_union.mp hx with hx|hx
  · exact ⟨⟨x,hx⟩,by simp [pick,hz]⟩
  · obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
    have h1 : a.val ∉ Z := fun hm => (h a).mp hm (by rw [ha];exact hz)
    exact ⟨a,by simp [pick,h1,ha]⟩

lemma missing_ne {t : α} (ht : t ∈ missing (C i) (C j) (C k)) :
    k ≠ i ∧ k ≠ j := by
  obtain ⟨h,hk⟩ := mem_sdiff.mp ht
  obtain ⟨hi,hj⟩ := mem_inter.mp h
  exact ⟨fun he => hk (he.symm ▸ hi),fun he => hk (he.symm ▸ hj)⟩

def Agree (X Y Z W : Finset α) := ∀ x ∈ active X Y, x ∈ Z ↔ x ∈ W

lemma missing_inclusion (p : Peak F good C i j) (ctx : SparseContext F E good)
    {u : α} (ht : t ∈ missing (C i) (C j) (C k))
    (hu : u ∈ missing (C i) (C j) (C l)) (hne : t ≠ u)
    {x : α} (hx : x ∈ active (C i) (C j)) (hxk : x ∈ C k) : x ∈ C l := by
  obtain ⟨e,he⟩ := ctx.cube.pair p.solo.ok p.ne
  obtain ⟨a,hx'⟩ := pick_active (p.split ctx he k) hx hxk
  obtain ⟨D,pd,dk,di,_,_,hint,_⟩ := p.align_one ctx he ⟨t,ht⟩ a
  have huk : u ∈ C k := by
    by_contra hn
    have h : u ∈ missing (C i) (C j) (C k) := mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,hn⟩
    exact hne (card_le_one.mp (p.gap_bound ctx k).1 _ ht _ h)
  have h1 := (pd.gap_bound ctx l).1
  have hk := missing_ne ht
  have hl := missing_ne hu
  unfold missing at h1
  rw [dk k hk.1 hk.2,dk l hl.1 hl.2,hint,hx'] at h1
  by_contra hn
  obtain ⟨huT,hul⟩ := mem_sdiff.mp hu
  have heq : x = u := card_le_one.mp h1 _ (mem_sdiff.mpr ⟨mem_insert_self _ _,hn⟩)
    _ (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_inter.mpr ⟨huT,huk⟩),hul⟩)
  exact pick_out _ _ _ ((hx'.trans heq).symm ▸ huT)

lemma agree_distinct (p : Peak F good C i j) (ctx : SparseContext F E good)
    {u : α} (ht : t ∈ missing (C i) (C j) (C k))
    (hu : u ∈ missing (C i) (C j) (C l)) (hne : t ≠ u) :
    Agree (C i) (C j) (C k) (C l) :=
  fun _ hx => ⟨p.missing_inclusion ctx ht hu hne hx,
    p.missing_inclusion ctx hu ht hne.symm hx⟩

/-- The second assertion of the extra-direction lemma. Agreement
is stated on the full symmetric difference, hence on both endpoints
of every active pair. -/
theorem agree_missing (p : Peak F good C i j) (ctx : SparseContext F E good)
    (absent : ∀ x ∈ E, ∃ k, x ∉ C k) (hb : 2 ≤ (C i ∩ C j).card)
    (hk : (missing (C i) (C j) (C k)).Nonempty)
    (hl : (missing (C i) (C j) (C l)).Nonempty) :
    Agree (C i) (C j) (C k) (C l) := by
  obtain ⟨t,ht⟩ := hk
  obtain ⟨u,hu⟩ := hl
  by_cases he : t = u
  · subst u
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((C i ∩ C j).erase t).card by
      have := card_erase_add_one (mem_sdiff.mp ht).1
      omega)
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    obtain ⟨z,hz⟩ := absent v (ctx.inside p.solo.ok i (mem_inter.mp hv).1)
    have h : v ∈ missing (C i) (C j) (C z) := mem_sdiff.mpr ⟨hv,hz⟩
    exact fun x hx => (p.agree_distinct ctx ht h hne.symm x hx).trans
      (p.agree_distinct ctx h hu hne x hx)
  exact p.agree_distinct ctx ht hu he

end RotaSeries.P04.Peak
