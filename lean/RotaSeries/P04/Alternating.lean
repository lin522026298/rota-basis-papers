module
public import RotaSeries.P04.Switching

/-!
# Switching sets of directions

Shared directions remain in both columns by injectivity and conservation
of the two edge sets. For each exclusive direction there is just one
edge carrying it, so its new column is known exactly.
-/

@[expose] public section
namespace RotaSeries.P04
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E X Y A B : Finset α} {col : α → Fin m} {v : α → β}
    {C : Fin m → Finset α} {i j : Fin m}

namespace Alt

lemma switched_image (hd : Disjoint X Y) (hd' : Disjoint A B)
    (hi : Set.InjOn v (B : Set α)) (hu : A ∪ B = X ∪ Y)
    {S T : Finset β} (hs : S ⊆ X.image v \ Y.image v) (ht : T ⊆ Y.image v \ X.image v)
    (hX : ∀ x ∈ exclusive v X Y, x ∈ B ↔ v x ∈ S)
    (hY : ∀ y ∈ exclusive v Y X, y ∈ A ↔ v y ∈ T) :
    A.image v = X.image v \ S ∪ T := by
  have fromX {x : α} (hx : x ∈ X) : x ∈ A ∨ x ∈ B :=
    mem_union.mp (hu.symm ▸ (mem_union_left Y hx : x ∈ X ∪ Y))
  have fromY {y : α} (hy : y ∈ Y) : y ∈ A ∨ y ∈ B :=
    mem_union.mp (hu.symm ▸ (mem_union_right X hy : y ∈ X ∪ Y))
  ext e
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hm : x ∈ X ∪ Y := hu ▸ (mem_union_left B hx : x ∈ A ∪ B)
    rcases mem_union.mp hm with h1|h2
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ h1,?_⟩
      intro he
      have hx' := mem_exclusive.mpr ⟨h1,(mem_sdiff.mp (hs he)).2⟩
      exact disjoint_left.mp hd' hx ((hX _ hx').mpr he)
    · by_cases h : v x ∈ X.image v
      · apply mem_union_left
        exact mem_sdiff.mpr ⟨h,fun he => (mem_sdiff.mp (hs he)).2 (mem_image_of_mem _ h2)⟩
      exact mem_union_right _ ((hY x (mem_exclusive.mpr ⟨h2,h⟩)).mp hx)
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨he,hS⟩ := mem_sdiff.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      rcases fromX hx with hA|hB
      · exact mem_image_of_mem _ hA
      by_cases hy : v x ∈ Y.image v
      · obtain ⟨y,hy,heq⟩ := mem_image.mp hy
        rcases fromY hy with hy'|hy'
        · exact mem_image.mpr ⟨y,hy',heq⟩
        · exact False.elim (disjoint_left.mp hd hx ((hi hy' hB heq) ▸ hy))
      exact False.elim (hS ((hX x (mem_exclusive.mpr ⟨hx,hy⟩)).mp hB))
    · obtain ⟨he,hX'⟩ := mem_sdiff.mp (ht h)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact mem_image_of_mem _ ((hY y (mem_exclusive.mpr ⟨hy,hX'⟩)).mpr h)

/-- Restrict the direction map to the exclusive endpoints. -/
noncomputable def dirEquiv (X Y : Finset α) (h : Set.InjOn v (X : Set α)) :
    ↥(exclusive v X Y) ≃ ↥(X.image v \ Y.image v) := by
  let g := fun a : ↥(exclusive v X Y) =>
    (⟨v a.val,mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_exclusive.mp a.property).1,
      (mem_exclusive.mp a.property).2⟩⟩ : ↥(X.image v \ Y.image v))
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (h (mem_exclusive.mp a.property).1
      (mem_exclusive.mp b.property).1 (congrArg Subtype.val he))
  · intro y
    obtain ⟨he,hn⟩ := mem_sdiff.mp y.property
    obtain ⟨x,hx,he⟩ := mem_image.mp he
    exact ⟨⟨x,mem_exclusive.mpr ⟨hx,he.symm ▸ hn⟩⟩,Subtype.ext he⟩

@[simp] lemma dirEquiv_apply (X Y : Finset α) (h : Set.InjOn v (X : Set α))
    (x : ↥(exclusive v X Y)) : (dirEquiv X Y h x).val = v x.val := rfl

lemma endpoints_directions (l : Layout E col r C)
    (hv : ∀ i, Set.InjOn v (C i : Set α)) (hij : i ≠ j) :
    ∃ e : ↥(exclusive v (C i) (C j)) ≃ ↥(exclusive v (C j) (C i)),
      ∀ S : Finset ↥(exclusive v (C i) (C j)), ∃ D,
      Layout E col r D ∧ (∀ k, Set.InjOn v (D k : Set α)) ∧
      (∀ k, k ≠ i → k ≠ j → D k = C k) ∧ D i ∪ D j = C i ∪ C j ∧
      (∀ x ∈ S, x.val ∈ D j ∧ (e x).val ∈ D i) ∧
      (D i).image v = ((C i).image v \ S.image (fun x => v x.val)) ∪ S.image (fun x => v (e x).val) ∧
      (D j).image v = ((C j).image v \ S.image (fun x => v (e x).val)) ∪ S.image (fun x => v x.val) := by
  obtain ⟨e,he⟩ := alternating_switch l hv hij
  refine ⟨e,?_⟩
  intro S
  have hsub : S.image Subtype.val ⊆ exclusive v (C i) (C j) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  obtain ⟨D,ld,vd,dk,du,hpair⟩ := he _ hsub
  let L := S.image (fun x => v x.val)
  let R := S.image (fun x => v (e x).val)
  have hl : L ⊆ (C i).image v \ (C j).image v := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact (dirEquiv _ _ (hv i) x).property
  have hr : R ⊆ (C j).image v \ (C i).image v := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact (dirEquiv _ _ (hv j) (e x)).property
  have hX (a : α) (ha : a ∈ exclusive v (C i) (C j)) : a ∈ D j ↔ v a ∈ L := by
    rw [(hpair ⟨a,ha⟩).1]
    constructor
    · intro h
      obtain ⟨x,hx,heq⟩ := mem_image.mp h
      exact mem_image.mpr ⟨x,hx,congrArg v heq⟩
    · intro h
      obtain ⟨x,hx,heq⟩ := mem_image.mp h
      exact mem_image.mpr ⟨x,hx,hv i (mem_exclusive.mp x.property).1 (mem_exclusive.mp ha).1 heq⟩
  have hY (a : α) (ha : a ∈ exclusive v (C j) (C i)) : a ∈ D i ↔ v a ∈ R := by
    obtain ⟨y,hy⟩ := e.surjective ⟨a,ha⟩
    have hvy : (e y).val = a := congrArg Subtype.val hy
    rw [← hvy,(hpair y).2]
    constructor
    · intro h
      obtain ⟨x,hx,heq⟩ := mem_image.mp h
      have hxy : x = y := Subtype.ext heq
      exact mem_image.mpr ⟨x,hx,by rw [hxy]⟩
    · intro h
      obtain ⟨x,hx,heq⟩ := mem_image.mp h
      have he' : (e x).val = (e y).val := hv j (mem_exclusive.mp (e x).property).1
        (mem_exclusive.mp (e y).property).1 heq
      exact mem_image.mpr ⟨x,hx,congrArg Subtype.val (e.injective (Subtype.ext he'))⟩
  have du' : D j ∪ D i = C j ∪ C i := by rw [union_comm,du,union_comm]
  refine ⟨D,ld,vd,dk,du,?_,switched_image (l.disj hij) (ld.disj hij) (vd j) du hl hr hX hY,
    switched_image (l.disj hij.symm) (ld.disj hij.symm) (vd i) du' hr hl hY hX⟩
  intro x hx
  have hm := mem_image_of_mem Subtype.val hx
  exact ⟨(hpair x).1.mpr hm,(hpair x).2.mpr hm⟩

end Alt
open Alt

theorem alternating_single (l : Layout E col r C)
    (hv : ∀ i, Set.InjOn v (C i : Set α)) (hij : i ≠ j) :
    ∃ e : ↥(exclusive v (C i) (C j)) ≃ ↥(exclusive v (C j) (C i)),
      ∀ x, ∃ D, Layout E col r D ∧ (∀ k, Set.InjOn v (D k : Set α)) ∧
      (∀ k, k ≠ i → k ≠ j → D k = C k) ∧ D i ∪ D j = C i ∪ C j ∧
      x.val ∈ D j ∧ (e x).val ∈ D i ∧
      (D i).image v = insert (v (e x).val) (((C i).image v).erase (v x.val)) ∧
      (D j).image v = insert (v x.val) (((C j).image v).erase (v (e x).val)) := by
  obtain ⟨e,he⟩ := endpoints_directions l hv hij
  refine ⟨e,?_⟩
  intro x
  obtain ⟨D,ld,vd,dk,du,hm,di,dj⟩ := he {x}
  obtain ⟨h1,h2⟩ := hm x (mem_singleton_self _)
  exact ⟨D,ld,vd,dk,du,h1,h2,by simpa [sdiff_singleton_eq_erase,union_comm] using di,
    by simpa [sdiff_singleton_eq_erase,union_comm] using dj⟩

theorem alternating_directions_all (l : Layout E col r C)
    (hv : ∀ i, Set.InjOn v (C i : Set α)) (hij : i ≠ j) :
    ∃ e : ↥((C i).image v \ (C j).image v) ≃ ↥((C j).image v \ (C i).image v),
      ∀ S : Finset ↥((C i).image v \ (C j).image v), ∃ D, Layout E col r D ∧
      (∀ k, Set.InjOn v (D k : Set α)) ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      (D i).image v = ((C i).image v \ S.image Subtype.val) ∪ S.image (fun x => (e x).val) ∧
      (D j).image v = ((C j).image v \ S.image (fun x => (e x).val)) ∪ S.image Subtype.val := by
  obtain ⟨e,he⟩ := endpoints_directions l hv hij
  let u := dirEquiv (C i) (C j) (hv i)
  let w := dirEquiv (C j) (C i) (hv j)
  let p := u.symm.trans (e.trans w)
  refine ⟨p,?_⟩
  intro S
  obtain ⟨D,ld,vd,dk,_,_,di,dj⟩ := he (S.image u.symm)
  have hl : (S.image u.symm).image (fun x => v x.val) = S.image Subtype.val := by
    rw [image_image]
    apply image_congr
    intro x _
    exact congrArg Subtype.val (u.apply_symm_apply x)
  have hr : (S.image u.symm).image (fun x => v (e x).val) = S.image (fun x => (p x).val) := by
    rw [image_image]
    rfl
  rw [hl,hr] at di dj
  exact ⟨D,ld,vd,dk,di,dj⟩

theorem alternating_directions (l : Layout E col r C)
    (hv : ∀ i, Set.InjOn v (C i : Set α)) (hij : i ≠ j) :
    ∃ e : ↥((C i).image v \ (C j).image v) ≃ ↥((C j).image v \ (C i).image v),
      ∀ x, ∃ D, Layout E col r D ∧ (∀ k, Set.InjOn v (D k : Set α)) ∧
      (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      (D i).image v = insert (e x).val (((C i).image v).erase x.val) ∧
      (D j).image v = insert x.val (((C j).image v).erase (e x).val) := by
  obtain ⟨e,he⟩ := alternating_directions_all l hv hij
  refine ⟨e,?_⟩
  intro x
  obtain ⟨D,ld,vd,dk,di,dj⟩ := he {x}
  exact ⟨D,ld,vd,dk,by simpa [sdiff_singleton_eq_erase,union_comm] using di,
    by simpa [sdiff_singleton_eq_erase,union_comm] using dj⟩

end RotaSeries.P04
