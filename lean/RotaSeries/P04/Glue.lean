module
public import RotaSeries.P04.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Extending a partial layout by one perfect matching at a time. -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {m r d : ℕ}
    {E T : Finset α} {col : α → Fin m} {C : Fin m → Finset α}

lemma Layout.inside (h : Layout E col r C) (j) : C j ⊆ E := by
  intro x hx
  rw [← h.cover]
  exact mem_biUnion.mpr ⟨j,mem_univ _,hx⟩

lemma Layout.holes (h : Layout E col r C)
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r) (hr : r < m) :
    ∃ f : Equiv.Perm (Fin m), ∀ j, f j ∉ (C j).image col := by
  classical
  let N := fun j => (univ : Finset (Fin m)) \ (C j).image col
  have rows (i : Fin m) : (univ.filter (fun j => i ∈ (C j).image col)).card = r := by
    let D := fun j => (C j).filter (fun x => col x = i)
    have eq : univ.biUnion D = E.filter (fun x => col x = i) := by
      ext x
      rw [← h.cover]
      simp [D]
    have dis : Set.PairwiseDisjoint (univ : Finset (Fin m)) D :=
      fun j _ k _ ne => (h.disj ne).mono (filter_subset _ _) (filter_subset _ _)
    have one : ∀ j, (D j).card = if i ∈ (C j).image col then 1 else 0 := by
      intro j
      split
      next g =>
        obtain ⟨x,hx,rfl⟩ := mem_image.mp g
        refine card_eq_one.mpr ⟨x,?_⟩
        ext y
        exact ⟨fun hy => mem_singleton.mpr (h.rainbow j (mem_filter.mp hy).1 hx (mem_filter.mp hy).2),
          fun hy => (mem_singleton.mp hy).symm ▸ mem_filter.mpr ⟨hx,rfl⟩⟩
      next g =>
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
          fun ⟨x,hx⟩ => g (mem_image.mpr ⟨x,mem_filter.mp hx⟩))
    have z := congrArg card eq
    rw [card_biUnion dis,hc] at z
    simpa only [one,← sum_filter,sum_const,smul_eq_mul,mul_one] using z
  have l (j) : (N j).card = m-r := by
    rw [show N j = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_image_of_injOn (h.rainbow j),h.size]
  have b (i) : (univ.filter (fun j => i ∈ N j)).card = m-r := by
    rw [show univ.filter (fun j => i ∈ N j) =
      univ \ univ.filter (fun j => i ∈ (C j).image col) by ext; simp [N]]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,rows]
  have hall : ∀ X : Finset (Fin m), X.card ≤ (X.biUnion N).card := by
    intro X
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hr)
    calc X.card * (m-r) = ∑ j ∈ X, (N j).card := by simp [l]
         _ = ∑ j ∈ X, ∑ i ∈ X.biUnion N, if i ∈ N j then 1 else 0 := by
          refine sum_congr rfl fun j hj => ?_
          rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
          congr 1
          ext i
          exact ⟨fun hi => mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,hi⟩,hi⟩,fun hi => (mem_filter.mp hi).2⟩
         _ ≤ (X.biUnion N).card * (m-r) := by
          rw [sum_comm,← smul_eq_mul,← sum_const]
          refine sum_le_sum fun i _ => ?_
          rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← b i]
          exact card_le_card (filter_subset_filter _ (subset_univ _))
  obtain ⟨f,hin,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),fun j => (mem_sdiff.mp (hf j)).2⟩

/-- A single layer adds one new occurrence of every colour. -/
theorem extend_layer (h : Layout E col r C)
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r) (hr : r < m)
    (ht : ∀ i, (T.filter (fun x => col x = i)).Nonempty) (hd : Disjoint E T) :
    ∃ U ⊆ T, ∃ D, Layout (E ∪ U) col (r+1) D ∧
      (∀ i, (U.filter (fun x => col x = i)).card = 1) ∧ ∀ j, C j ⊆ D j := by
  classical
  obtain ⟨f,hf⟩ := h.holes hc hr
  choose a ha using ht
  have at' (i) := (mem_filter.mp (ha i)).1
  have colour (i) := (mem_filter.mp (ha i)).2
  let U := univ.image a
  have us : U ⊆ T := image_subset_iff.mpr fun i _ => at' i
  have outside (j i) : a i ∉ C j := fun g => disjoint_left.mp hd (h.inside j g) (at' i)
  refine ⟨U,us,fun j => insert (a (f j)) (C j),⟨?_,?_,?_,?_⟩,?_,fun j => subset_insert _ _⟩
  · intro j; rw [card_insert_of_notMem (outside _ _),h.size]
  · intro j x hx y hy e
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · rfl
    · exact False.elim (hf j (mem_image.mpr ⟨y,hy,e.symm.trans (colour _)⟩))
    · exact False.elim (hf j (mem_image.mpr ⟨x,hx,e.trans (colour _)⟩))
    exact h.rainbow j hx hy e
  · intro j k ne
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with he|hy
    · exact ne (f.injective (by simpa only [colour] using congrArg col he))
    · exact outside _ _ hy
    · exact outside _ _ (he ▸ hx)
    exact disjoint_left.mp (h.disj ne) hx hy
  · ext x
    rw [mem_union,← h.cover]
    simp only [mem_biUnion,mem_insert,U,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,e|g⟩
      · exact Or.inr ⟨_,e.symm⟩
      exact Or.inl ⟨_,g⟩
    rintro (⟨j,g⟩|⟨i,e⟩)
    · exact ⟨_,Or.inr g⟩
    exact ⟨f.symm i,Or.inl (by simpa using e.symm)⟩
  intro i
  refine card_eq_one.mpr ⟨a i,?_⟩
  ext x
  constructor
  · intro g
    obtain ⟨hx,e⟩ := mem_filter.mp g
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [colour] at e
    simp [e]
  intro g
  rw [mem_singleton.mp g]
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),colour i⟩


lemma add_counts (col : α → Fin m) (hd : Disjoint E T)
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (ht : ∀ i, (T.filter (fun x => col x = i)).card = d) :
    ∀ i, ((E ∪ T).filter (fun x => col x = i)).card = r+d := by
  intro i
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),hc,ht]

theorem extend_uniform (h : Layout E col r C)
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (ht : ∀ i, (T.filter (fun x => col x = i)).card = d)
    (hr : r+d ≤ m) (hd : Disjoint E T) :
    ∃ D, Layout (E ∪ T) col (r+d) D ∧ ∀ j, D j ∩ E = C j := by
  classical
  induction d generalizing E T r C with
  | zero =>
    have e : T = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨x,hx⟩ =>
      (show 0 < (T.filter (fun y => col y = col x)).card from card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩).ne' (ht (col x))
    subst T
    exact ⟨C, by simpa,fun j => inter_eq_left.mpr (h.inside j)⟩
  | succ d ih =>
    obtain ⟨U,ut,D,hD,hu,hcd⟩ :=
      extend_layer h hc (by omega) (fun i => card_pos.mp (by rw [ht];omega)) hd
    have td (i) : ((T \ U).filter (fun x => col x = i)).card = d := by
      rw [show ((T \ U).filter (fun x => col x = i)) =
        (T.filter fun x => col x = i) \ (U.filter fun x => col x = i) by
          ext; simp only [mem_sdiff,mem_filter];tauto,card_sdiff_of_subset (filter_subset_filter _ ut),ht,hu]
      omega
    have dis : Disjoint (E ∪ U) (T \ U) :=
      disjoint_union_left.mpr ⟨hd.mono_right sdiff_subset,disjoint_left.mpr fun _ hx h => (mem_sdiff.mp h).2 hx⟩
    obtain ⟨F,hF,hfd⟩ := ih hD (add_counts _ (hd.mono_right ut) hc hu) td (by omega) dis
    rw [union_assoc,show U ∪ (T \ U) = T by ext; simp only [mem_union,mem_sdiff];grind,
      show r+1+d = r+d.succ by omega] at hF
    refine ⟨F,hF,?_⟩
    intro j
    have be : D j ∩ E = C j := by
      refine Subset.antisymm ?_ (subset_inter (hcd j) (h.inside j))
      intro x hx
      obtain ⟨hj,he⟩ := mem_inter.mp hx
      rw [← h.cover] at he
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
      by_cases e : k = j
      · exact e ▸ hk
      exact False.elim (disjoint_left.mp (hD.disj e) (hcd k hk) hj)
    rw [← be,← hfd j,inter_assoc,inter_eq_right.mpr subset_union_left]

theorem initial_layout (E : Finset α) (col : α → Fin m) (hr : r ≤ m)
    (hc : ∀ i, (E.filter (fun x => col x = i)).card = r) : ∃ C, Layout E col r C := by
  have hz : Layout ∅ col 0 (fun _ => ∅) :=
    ⟨by simp,by simp,by intro i j _;simp,by ext; simp⟩
  obtain ⟨C,g,_⟩ := extend_uniform hz (by simp) hc (by simpa using hr) (by simp)
  exact ⟨C,by simpa using g⟩


theorem glue_layers {D : Finset (Finset α)} {k : Finset α → ℕ}
    (h : Layout E col r C) (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (dis : Set.PairwiseDisjoint (D : Set (Finset α)) id)
    (sep : ∀ U ∈ D, Disjoint E U)
    (cnt : ∀ U ∈ D, ∀ i, (U.filter (fun x => col x = i)).card = k U)
    (hr : r + ∑ U ∈ D, k U ≤ m) :
    ∃ F, Layout (E ∪ D.biUnion id) col (r + ∑ U ∈ D, k U) F ∧
      (∀ j, F j ∩ E = C j) ∧ ∀ U ∈ D, ∀ j, (F j ∩ U).card = k U := by
  classical
  induction D using Finset.induction_on generalizing E r C with
  | empty => exact ⟨C, by simpa, fun j => inter_eq_left.mpr (h.inside j),by simp⟩
  | @insert U D hu ih =>
    have p := mem_insert_self U D
    have c := cnt U p
    have d := sep U p
    rw [sum_insert hu, ← add_assoc] at hr
    obtain ⟨G,hg,ge⟩ := extend_uniform h hc c (by omega) d
    have sep' : ∀ V ∈ D, Disjoint (E ∪ U) V := by
      intro V v
      exact disjoint_union_left.mpr ⟨sep V (mem_insert_of_mem v),
        dis p (mem_insert_of_mem v) (fun e => hu (e.symm ▸ v))⟩
    obtain ⟨F,hf,gf,hk⟩ := ih hg (add_counts _ d hc c)
      (fun _ a _ b => dis (mem_insert_of_mem a) (mem_insert_of_mem b))
      sep' (fun _ v => cnt _ (mem_insert_of_mem v)) hr
    rw [biUnion_insert,sum_insert hu,← add_assoc,← union_assoc]
    refine ⟨F,hf,?_,?_⟩
    · intro j
      rw [← ge,← gf,inter_assoc,inter_eq_right.mpr subset_union_left]
    intro V v j
    rcases mem_insert.mp v with e|v
    · subst V
      have sz := hg.size j
      have eq : G j ∩ (E ∪ U) = G j := inter_eq_left.mpr (hg.inside j)
      rw [inter_union_distrib_left,ge] at eq
      have card := congrArg Finset.card eq
      rw [card_union_of_disjoint (d.mono (h.inside j) inter_subset_right),h.size] at card
      have ee : F j ∩ U = G j ∩ U := by
        rw [← gf,inter_assoc,inter_eq_right.mpr subset_union_right]
      rw [ee]
      omega
    exact hk V v j

end RotaSeries.P04
