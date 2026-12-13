module
public import RotaSeries.P04.Paths

/-!
# Simultaneous switches on arbitrary sets of paired endpoints
-/

@[expose] public section
namespace RotaSeries.P04
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E X Y U V : Finset α} {col : α → Fin m} {v : α → β}
    {C : Fin m → Finset α} {i j : Fin m}

namespace Alt

def Coherent (v : α → β) (X Y U V : Finset α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, v x = v y → (x ∈ U ↔ y ∈ V)

lemma Coherent.symm (h : Coherent v X Y U V) : Coherent v Y X V U :=
  fun y hy x hx he => (h x hx y hy he.symm).symm

lemma Coherent.inj (h : Coherent v X Y U V) (hv : V ⊆ Y)
    (ix : Set.InjOn v (X : Set α)) (iy : Set.InjOn v (Y : Set α)) :
    Set.InjOn v (↑(X \ U ∪ V)) := by
  intro a ha b hb he
  rcases mem_union.mp ha with ha'|ha' <;> rcases mem_union.mp hb with hb'|hb'
  · exact ix (mem_sdiff.mp ha').1 (mem_sdiff.mp hb').1 he
  · obtain ⟨hx,hu⟩ := mem_sdiff.mp ha'
    exact False.elim (hu ((h a hx b (hv hb') he).mpr hb'))
  · obtain ⟨hx,hu⟩ := mem_sdiff.mp hb'
    exact False.elim (hu ((h b hx a (hv ha') he.symm).mpr ha'))
  · exact iy (hv ha') (hv hb') he

lemma Pairing.select {f : α → α} (p : Pairing col v X Y f)
    {e : ↥(exclusive v X Y) ≃ ↥(exclusive v Y X)}
    (he : ∀ a, ∃ x ∈ X, Reach X v f a.val x ∧ f x = (e a).val)
    (cy : Set.InjOn col (Y : Set α)) {S : Finset α} (hS : S ⊆ exclusive v X Y) :
    ∃ U V : Finset α, U ⊆ X ∧ V ⊆ Y ∧ U.card = V.card ∧
      Coherent col X Y U V ∧ Coherent v X Y U V ∧
      ∀ a : ↥(exclusive v X Y), (a.val ∈ U ↔ a.val ∈ S) ∧ ((e a).val ∈ V ↔ a.val ∈ S) := by
  let U := X.filter (fun x => ∃ a ∈ S, Reach X v f a x)
  let V := U.image f
  have hu : U ⊆ X := filter_subset _ _
  have hv : V ⊆ Y := by rw [← p.image]; exact image_mono f hu
  have hmem {x : α} (hx : x ∈ X) : f x ∈ V ↔ x ∈ U := by
    refine ⟨?_,mem_image_of_mem f⟩
    intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact p.inj (hu hy) hx he ▸ hy
  refine ⟨U,V,hu,hv,(card_image_of_injOn (p.inj.mono (coe_subset.mpr hu))).symm,?_,?_,?_⟩
  · intro x hx y hy hxy
    have eq : f x = y := by
      rcases p.colours x hx with h | h
      · exact cy (p.maps hx) hy (h.symm.trans hxy)
      · exact False.elim (h.1 (mem_image.mpr ⟨y,hy,hxy.symm⟩))
    rw [← eq]
    exact (hmem hx).symm
  · intro x hx y hy hxy
    rw [← p.image] at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hstep : Step X v f z x := ⟨hz,hx,hxy.symm⟩
    rw [hmem hz]
    constructor
    · intro h
      obtain ⟨a,ha,hr⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨hz,a,ha,p.prev (hS ha) hr hstep⟩
    · intro h
      obtain ⟨a,ha,hr⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨hx,a,ha,hr.tail hstep⟩
  · intro a
    have hh : ∀ x ∈ X, Reach X v f a.val x → (x ∈ U ↔ a.val ∈ S) := by
      intro x hx hr
      constructor
      · intro h
        obtain ⟨b,hb,hb'⟩ := (mem_filter.mp h).2
        exact p.unique_start (hS hb) a.property hb' hr ▸ hb
      · exact fun h => mem_filter.mpr ⟨hx,a.val,h,hr⟩
    obtain ⟨z,hz,hr,he'⟩ := he a
    exact ⟨hh _ (mem_exclusive.mp a.property).1 .refl,by rw [← he',hmem hz]; exact hh z hz hr⟩

lemma move_size (hd : Disjoint X Y) (hu : U ⊆ X) (hv : V ⊆ Y)
    (hc : U.card = V.card) : (X \ U ∪ V).card = X.card := by
  rw [card_union_of_disjoint (hd.mono sdiff_subset hv),card_sdiff_of_subset hu,← hc]
  exact Nat.sub_add_cancel (card_le_card hu)

lemma replace_two (l : Layout E col r C)
    (hv : ∀ k, Set.InjOn v (C k : Set α)) (hij : i ≠ j)
    (hsizeX : X.card = r) (hsizeY : Y.card = r)
    (hd : Disjoint X Y) (hu : X ∪ Y = C i ∪ C j)
    (hcX : Set.InjOn col (X : Set α)) (hcY : Set.InjOn col (Y : Set α))
    (hvX : Set.InjOn v (X : Set α)) (hvY : Set.InjOn v (Y : Set α)) :
    ∃ D, Layout E col r D ∧ (∀ k, Set.InjOn v (D k : Set α)) ∧
      (∀ k, k ≠ i → k ≠ j → D k = C k) ∧ D i = X ∧ D j = Y := by
  let D := fun k => if k = i then X else if k = j then Y else C k
  have di : D i = X := by simp [D]
  have dj : D j = Y := by simp [D,hij.symm]
  have dk (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : D k = C k := by simp [D,ki,kj]
  have hn (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : Disjoint (C k) (X ∪ Y) := by
    rw [hu]
    exact disjoint_union_right.mpr ⟨l.disj ki,l.disj kj⟩
  refine ⟨D,⟨?_,?_,?_,?_⟩,?_,dk,di,dj⟩
  · intro k
    unfold D
    split_ifs
    · exact hsizeX
    · exact hsizeY
    · exact l.size k
  · intro k
    unfold D
    split_ifs
    · exact hcX
    · exact hcY
    · exact l.rainbow k
  · intro k w kw
    unfold D
    split_ifs <;> first
      | solve | subst_vars; contradiction
      | exact hd
      | exact hd.symm
      | exact (hn _ (by assumption) (by assumption)).mono_right subset_union_left
      | exact (hn _ (by assumption) (by assumption)).mono_right subset_union_right
      | exact ((hn _ (by assumption) (by assumption)).mono_right subset_union_left).symm
      | exact ((hn _ (by assumption) (by assumption)).mono_right subset_union_right).symm
      | exact l.disj kw
  · rw [← l.cover]
    ext x
    have hxy : x ∈ D i ∨ x ∈ D j ↔ x ∈ C i ∨ x ∈ C j := by
      rw [← mem_union,← mem_union,di,dj,hu]
    simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨k,hk⟩
      by_cases ki : k = i
      · subst k
        exact (hxy.mp (Or.inl hk)).elim (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)
      by_cases kj : k = j
      · subst k
        exact (hxy.mp (Or.inr hk)).elim (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)
      exact ⟨k,by rwa [dk k ki kj] at hk⟩
    · rintro ⟨k,hk⟩
      by_cases ki : k = i
      · subst k
        exact (hxy.mpr (Or.inl hk)).elim (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)
      by_cases kj : k = j
      · subst k
        exact (hxy.mpr (Or.inr hk)).elim (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)
      exact ⟨k,by rwa [dk k ki kj]⟩
  · intro k
    unfold D
    split_ifs
    · exact hvX
    · exact hvY
    · exact hv k

end Alt

open Alt

theorem alternating_switch (l : Layout E col r C)
    (hv : ∀ i, Set.InjOn v (C i : Set α)) (hij : i ≠ j) :
    ∃ e : ↥(exclusive v (C i) (C j)) ≃ ↥(exclusive v (C j) (C i)),
      ∀ S ⊆ exclusive v (C i) (C j), ∃ D, Layout E col r D ∧
        (∀ k, Set.InjOn v (D k : Set α)) ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
        D i ∪ D j = C i ∪ C j ∧
        ∀ x : ↥(exclusive v (C i) (C j)),
          (x.val ∈ D j ↔ x.val ∈ S) ∧ ((e x).val ∈ D i ↔ x.val ∈ S) := by
  obtain ⟨f,p⟩ := pairing_exists (l.size i) (l.size j) (l.rainbow i) (l.rainbow j) (hv i) (hv j)
  obtain ⟨e,he⟩ := p.endpoints
  refine ⟨e,?_⟩
  intro S hS
  obtain ⟨U,V,hu,hv',hc,hcol,hval,hpair⟩ := p.select he (l.rainbow j) hS
  have hdis := l.disj hij
  let X := C i \ U ∪ V
  let Y := C j \ V ∪ U
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with h1|h1 <;> rcases mem_union.mp hy with h2|h2
    · exact disjoint_left.mp hdis (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
    · exact (mem_sdiff.mp h1).2 h2
    · exact (mem_sdiff.mp h2).2 h1
    · exact disjoint_left.mp hdis (hu h2) (hv' h1)
  have hcup : X ∪ Y = C i ∪ C j := by
    ext x
    have h1 : x ∈ U → x ∈ C i := @hu x
    have h2 : x ∈ V → x ∈ C j := @hv' x
    simp only [X,Y,mem_union,mem_sdiff]
    tauto
  obtain ⟨D,ld,vd,dk,di,dj⟩ := replace_two l hv hij
    ((move_size hdis hu hv' hc).trans (l.size i))
    ((move_size hdis.symm hv' hu hc.symm).trans (l.size j))
    hd hcup (hcol.inj hv' (l.rainbow i) (l.rainbow j))
    (hcol.symm.inj hu (l.rainbow j) (l.rainbow i))
    (hval.inj hv' (hv i) (hv j)) (hval.symm.inj hu (hv j) (hv i))
  refine ⟨D,ld,vd,dk,by rwa [di,dj],?_⟩
  intro x
  have hi := disjoint_left.mp hdis (mem_exclusive.mp x.property).1
  have hj := disjoint_left.mp hdis.symm (mem_exclusive.mp (e x).property).1
  rw [di,dj]
  simpa only [X,Y,mem_union,mem_sdiff,hi,hj,false_and,false_or] using hpair x

end RotaSeries.P04
