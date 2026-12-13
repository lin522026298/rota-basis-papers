module
public import RotaSeries.P04.Incidence
public import RotaSeries.P04.Reduction

/-! # Removal and restoration of directions present in every row -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {β : Type*} [DecidableEq β] {v : α → β} {col : α → Fin m}

def rows (E : Finset α) (col : α → Fin m) (v : α → β) (i : Fin m) :=
  (E.filter (fun z => col z = i)).image v

/-- The sparse statement with no universal directions. -/
def ReducedSparse (α β : Type*) [DecidableEq α] [DecidableEq β] (m : ℕ) : Prop :=
  ∀ {E : Finset α} {col : α → Fin m} {v : α → β} {r : ℕ},
    (∀ i, (E.filter (fun x => col x = i)).card = r) → r ≤ m →
    (∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i)))) →
    (∀ x ∈ E.image v, ∃ i, x ∉ rows E col v i) →
    SparseGoal (directions E col v r) (E.image v) (rows E col v)

/-- Lifting one deleted direction uses one perfect matching between
vacant colour--column positions, even when the array is rectangular. -/
private lemma add_universal {T : Finset α} {a : β}
    (l : Layout E col r C)
    (hv : ∀ i, Set.InjOn v (C i : Set α))
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (ht : ∀ i, (T.filter (fun x => col x = i)).card = 1)
    (hr : r+1 ≤ m) (hd : Disjoint E T) (he : a ∉ E.image v)
    (ha : ∀ z ∈ T, v z = a) :
    (directions (E ∪ T) col v (r+1)).legal (fun i => insert a ((C i).image v)) := by
  obtain ⟨D,hD,eq⟩ := extend_uniform l hc ht hr hd
  have img (i) : (D i).image v = insert a ((C i).image v) := by
    have hT : (D i ∩ T).card = 1 := by
      have g : D i ∩ (E ∪ T) = D i := inter_eq_left.mpr (hD.inside i)
      rw [inter_union_distrib_left,eq] at g
      have h := congrArg Finset.card g
      rw [card_union_of_disjoint (hd.mono (l.inside _) inter_subset_right),l.size,hD.size] at h
      omega
    obtain ⟨z,hz⟩ := card_eq_one.mp hT
    have hzT : z ∈ T := (mem_inter.mp (show z ∈ D i ∩ T by rw [hz];simp)).2
    have g : D i ∩ (E ∪ T) = D i := inter_eq_left.mpr (hD.inside i)
    rw [inter_union_distrib_left,eq,hz,union_singleton] at g
    rw [← g,image_insert,ha _ hzT]
  refine ⟨D,hD,fun i => injOn_of_card_image_eq ?_, funext (fun i => (img i).symm)⟩
  have hnot : a ∉ (C i).image v := fun h => he (image_subset_image (l.inside i) h)
  rw [img,card_insert_of_notMem hnot,card_image_of_injOn (hv i),l.size,hD.size]

theorem reduce_universal (solve : ReducedSparse α β m)
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (hr : r ≤ m) (hv : ∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i)))) :
    SparseGoal (directions E col v r) (E.image v) (rows E col v) := by
  classical
  induction r generalizing E with
  | zero =>
    apply solve hc hr hv
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have h := card_pos.mpr (show (E.filter (fun x => col x = col z)).Nonempty from
      ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩)
    rw [hc] at h
    omega
  | succ r ih =>
    by_cases hfree : ∀ x ∈ E.image v, ∃ i, x ∉ rows E col v i
    · exact solve hc hr hv hfree
    push Not at hfree
    obtain ⟨a,haE,hall⟩ := hfree
    let T := E.filter (fun z => v z = a)
    let U := E \ T
    have ht : T ⊆ E := filter_subset _ _
    have hu : U ⊆ E := sdiff_subset
    have he : U ∪ T = E := sdiff_union_of_subset ht
    have hd : Disjoint U T := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
    have ha (z) (hz : z ∈ T) : v z = a := (mem_filter.mp hz).2
    have hnot : a ∉ U.image v := by
      intro h
      obtain ⟨z,hz,hza⟩ := mem_image.mp h
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hu hz,hza⟩)
    have hT (i) : (T.filter (fun x => col x = i)).card = 1 := by
      obtain ⟨z,hz,hza⟩ := mem_image.mp (hall i)
      obtain ⟨hzE,hzi⟩ := mem_filter.mp hz
      refine card_eq_one.mpr ⟨z,?_⟩
      ext x
      constructor
      · intro h
        obtain ⟨hx,hxi⟩ := mem_filter.mp h
        exact mem_singleton.mpr (hv i (mem_filter.mpr ⟨ht hx,hxi⟩) hz
          ((ha x hx).trans hza.symm))
      · intro h
        rw [mem_singleton.mp h]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzE,hza⟩,hzi⟩
    have hU (i) : (U.filter (fun x => col x = i)).card = r := by
      have h := hc i
      rw [← he,filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),hT] at h
      omega
    have hv' (i) : Set.InjOn v (↑(U.filter (fun x => col x = i))) :=
      (hv i).mono (coe_subset.mpr (filter_subset_filter _ hu))
    intro good hadj hg
    let good' (X : Finset β) := good (insert a X)
    have hold {X : Finset β} (hx : X ⊆ U.image v) : insert a X ⊆ E.image v :=
      insert_subset haE (hx.trans (image_subset_image hu))
    have na : Nonadj (U.image v) r good' := by
      intro X hx Y hy x y d
      have ax : a ∉ X := fun k => hnot (hx k)
      have ay : a ∉ Y := fun k => hnot (hy k)
      apply hadj _ (hold hx) _ (hold hy)
      · rw [card_insert_of_notMem ax,x]
      · rw [card_insert_of_notMem ay,y]
      · have e : insert a X \ insert a Y = X \ Y := by
          ext z;simp only [mem_sdiff,mem_insert];grind
        rw [e,d]
    have hg' (i) : good' (rows U col v i) := by
      have e : rows E col v i = insert a (rows U col v i) := by
        unfold rows
        rw [← he,filter_union,image_union]
        obtain ⟨z,hz⟩ := card_eq_one.mp (hT i)
        have hz' : z ∈ T := (mem_filter.mp (show z ∈ T.filter (fun x => col x = i) by rw [hz];simp)).1
        rw [hz,image_singleton,ha z hz',union_singleton]
      unfold good';rw [← e];exact hg i
    obtain ⟨_,⟨C,l,hvC,rfl⟩,hgood⟩ := ih hU (by omega) hv' good' na hg'
    have h := add_universal l hvC hU hT hr hd hnot ha
    rw [he] at h
    exact ⟨_,h,hgood⟩
end RotaSeries.P04
