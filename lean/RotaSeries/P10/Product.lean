module
public import RotaSeries.P10.Criterion

/-! # The width-two test passes to any union of components

Complete both sides of a local packing by the same complementary basis,
with different tags. During an exchange the added basis in the two
candidate removable sets is identical. The exchanged element must
therefore come from the component under consideration.
-/

@[expose] public section
namespace RotaSeries.P10
open Finset Matroid RotaSeries.Common.FinMatroid

variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
    {D C : Finset α} {S T P : Finset (α × Bool)}

private lemma one_pack_iff {β : Type*} [DecidableEq β] {F : Finset β → Prop}
    {U : Finset β} : Packs F 1 U ↔ F U := by
  constructor
  · rintro ⟨V,hv,hf,hr⟩
    change U \ V = ∅ at hr
    exact (Finset.Subset.antisymm hv (sdiff_eq_empty_iff_subset.mp hr)) ▸ hf
  · intro h
    exact ⟨U,Subset.rfl,h,show U \ U = ∅ from by simp⟩

private lemma extend_lift_iff (hd : IsSeparator M (D : Set α))
    (hs : ∀ x ∈ S, x.1 ∈ D)
    (hc : (M ↾ (M.E \ (D : Set α))).IsBase (C : Set α))
    (b : Bool) (hp : P ⊆ S) (hu : P ∪ tag b C ⊆ T) :
    Lift S Prod.fst (fun B => (M ↾ (D : Set α)).IsBase (B : Set α)) P ↔
      Lift T Prod.fst (fun B => M.IsBase (B : Set α)) (P ∪ tag b C) := by
  have hC : (C : Set α) ⊆ M.E \ (D : Set α) := hc.subset_ground
  have hP : (↑(P.image Prod.fst) : Set α) ⊆ (D : Set α) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hs _ (hp hy)
  have hb : M.IsBase (↑((P ∪ tag b C).image Prod.fst) : Set α) ↔
      (M ↾ (D : Set α)).IsBase (↑(P.image Prod.fst) : Set α) := by
    rw [image_union,tag_image,coe_union,hd.isBase_iff
      (Set.union_subset (hP.trans hd.1) (hC.trans Set.sdiff_subset))]
    have e : ((↑(P.image Prod.fst) : Set α) ∪ C) ∩ (D : Set α) =
        (↑(P.image Prod.fst) : Set α) := by
      ext x
      exact ⟨fun h => h.1.resolve_right (fun hc => (hC hc).2 h.2),
        fun h => ⟨Or.inl h,hP h⟩⟩
    have f : ((↑(P.image Prod.fst) : Set α) ∪ C) \ (D : Set α) = (C : Set α) := by
      ext x
      exact ⟨fun h => h.1.resolve_left (fun hp => h.2 (hP hp)),
        fun h => ⟨Or.inr h,(hC h).2⟩⟩
    rw [e,f,and_iff_left hc]
  have hd' : ∀ x ∈ P, ∀ y ∈ tag b C, x.1 ≠ y.1 := by
    intro x hx y hy he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    change x.1 = z at he
    have h := hs x (hp hx)
    rw [he] at h
    exact (hC hz).2 h
  constructor
  · rintro ⟨_,hi,hb'⟩
    refine ⟨hu,?_,hb.mpr hb'⟩
    intro x hx y hy he
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hi hx hy he
    · exact False.elim (hd' x hx y hy he)
    · exact False.elim (hd' y hy x hx he.symm)
    · exact tag_inj b C hx hy he
  · rintro ⟨_,hi,hb'⟩
    exact ⟨hp,hi.mono (coe_subset.mpr subset_union_left),hb.mp hb'⟩

omit [M.Finite] in
private lemma off_tag (hs : ∀ x ∈ S, x.1 ∈ D)
    (hc : (C : Set α) ⊆ M.E \ (D : Set α)) (b : Bool) :
    Disjoint S (tag b C) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨y,hyC,rfl⟩ := mem_image.mp hy
  exact (hc hyC).2 (hs _ hx)

/-- The complementary basis has two disjoint labelled copies. -/
private lemma extend_removable_iff (hd : IsSeparator M (D : Set α))
    (hs : ∀ x ∈ S, x.1 ∈ D)
    (hc : (M ↾ (M.E \ (D : Set α))).IsBase (C : Set α)) (hp : P ⊆ S) :
    Removable (Lift S Prod.fst (fun B => (M ↾ (D : Set α)).IsBase (B : Set α))) 1 S P ↔
      Removable (Lift (S ∪ tag false C ∪ tag true C) Prod.fst
        (fun B => M.IsBase (B : Set α))) 1
        (S ∪ tag false C ∪ tag true C) (P ∪ tag false C) := by
  have hC : (C : Set α) ⊆ M.E \ (D : Set α) := hc.subset_ground
  have ht : Disjoint (tag false C) (tag true C) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    cases he
  have e : (S ∪ tag false C ∪ tag true C) \ (P ∪ tag false C) =
      (S \ P) ∪ tag true C := by
    ext x
    have h1 : x ∈ S → x ∉ tag false C := fun hx => disjoint_left.mp (off_tag hs hC false) hx
    have h2 : x ∈ S → x ∉ tag true C := fun hx => disjoint_left.mp (off_tag hs hC true) hx
    have h3 : x ∈ tag false C → x ∉ tag true C := fun hx => disjoint_left.mp ht hx
    have h4 : x ∈ P → x ∈ S := fun h => hp h
    simp only [mem_sdiff,mem_union]
    tauto
  have hs' : P ∪ tag false C ⊆ S ∪ tag false C ∪ tag true C :=
    (union_subset_union hp (Subset.refl _)).trans subset_union_left
  have hs'' : (S \ P) ∪ tag true C ⊆ S ∪ tag false C ∪ tag true C :=
    union_subset_union (sdiff_subset.trans subset_union_left) Subset.rfl
  unfold Removable
  rw [one_pack_iff,one_pack_iff,e,← extend_lift_iff hd hs hc false hp hs',
    ← extend_lift_iff hd hs hc true sdiff_subset hs'',and_iff_right hp,and_iff_right hs']

/-- Width two descends to a separator. In particular, a counterexample on
a component gives a counterexample on the original matroid. -/
theorem width_two_restrict {E : Finset α} (he : (E : Set α) = M.E)
    (hd : IsSeparator M (D : Set α))
    (h : WidthTwo E (fun B => M.IsBase (B : Set α))) :
    WidthTwo D (fun B => (M ↾ (D : Set α)).IsBase (B : Set α)) := by
  intro S hs hp
  obtain ⟨B,hB⟩ := (M ↾ (M.E \ (D : Set α))).exists_isBase
  have hfin : B.Finite := M.ground_finite.subset (hB.subset_ground.trans Set.sdiff_subset)
  let C := hfin.toFinset
  have hc : (M ↾ (M.E \ (D : Set α))).IsBase (C : Set α) := by
    rwa [show (C : Set α) = B from hfin.coe_toFinset]
  have hC : (C : Set α) ⊆ M.E \ (D : Set α) := hc.subset_ground
  let T := S ∪ tag false C ∪ tag true C
  have hT : ∀ x ∈ T, x.1 ∈ E := by
    intro x hx
    change x.1 ∈ (E : Set α)
    rw [he]
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact hd.1 (hs _ hx)
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact (hC hy).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (hC hy).1
  obtain ⟨A,ha,hf,hr⟩ := hp
  have hp' := (extend_removable_iff hd hs hc ha).mp ⟨ha,hf,hr⟩
  have hxg := (h T hT ⟨_,hp'.1,hp'.2.1,hp'.2.2⟩).exchanges
  apply matroid_of_exchange _ ⟨A,ha,hf,hr⟩ (fun _ h => h.1)
  intro P Q hP hQ x hx hn
  have hx' : x ∉ tag false C := disjoint_left.mp (off_tag hs hC false) (hP.1 hx)
  obtain ⟨y,hy,hny,hex⟩ := hxg _ _ ((extend_removable_iff hd hs hc hP.1).mp hP)
    ((extend_removable_iff hd hs hc hQ.1).mp hQ) x (mem_union.mpr (Or.inl hx))
    (fun h => (mem_union.mp h).elim hn hx')
  have hyq : y ∈ Q := (mem_union.mp hy).resolve_right
    (fun h => hny (mem_union.mpr (Or.inr h)))
  have sub : insert y (P.erase x) ⊆ S :=
    insert_subset (hQ.1 hyq) ((erase_subset x P).trans hP.1)
  refine ⟨y,hyq,fun h => hny (mem_union.mpr (Or.inl h)),?_⟩
  apply (extend_removable_iff hd hs hc sub).mpr
  rw [erase_union_distrib,erase_eq_of_notMem hx',← insert_union] at hex
  exact hex

end RotaSeries.P10
