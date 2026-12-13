module
public import RotaSeries.P10.Presentation

/-! Arbitrary multiplicities. A base is a set of labels on which the
projection is injective and whose image is an original base. -/
@[expose] public section
namespace RotaSeries.P10
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {S : Finset β} {E : Finset α} {π : β → α} {F : Finset α → Prop}

def Lift (S : Finset β) (π : β → α) (F : Finset α → Prop) (P : Finset β) : Prop :=
  P ⊆ S ∧ Set.InjOn π (P : Set β) ∧ F (P.image π)

def fibre (S : Finset β) (π : β → α) (A : Finset α) := S.filter (fun x => π x ∈ A)

lemma lift_card {P : Finset β} (hs : P ⊆ S) (hi : Set.InjOn π (P : Set β)) (A : Finset α) :
    (P ∩ fibre S π A).card = (P.image π ∩ A).card := by
  rw [← card_image_of_injOn (hi.mono (coe_subset.mpr (inter_subset_left (s₂ := fibre S π A))))]
  apply congrArg Finset.card
  ext x
  simp only [mem_image,mem_inter,fibre,mem_filter]
  constructor
  · rintro ⟨y,⟨hp,_,ha⟩,rfl⟩
    exact ⟨⟨y,hp,rfl⟩,ha⟩
  · rintro ⟨⟨y,hp,rfl⟩,ha⟩
    exact ⟨y,⟨hp,hs hp,ha⟩,rfl⟩

lemma fibre_compatible {A B : Finset α} (he : ∀ x ∈ S, π x ∈ E)
    (h : Compatible E A B) : Compatible S (fibre S π A) (fibre S π B) := by
  rcases h with h|h|h|h
  · exact Or.inl (disjoint_left.mpr fun x a b =>
      disjoint_left.mp h (mem_filter.mp a).2 (mem_filter.mp b).2)
  · exact Or.inr (Or.inl fun x a =>
      mem_filter.mpr ⟨(mem_filter.mp a).1,h (mem_filter.mp a).2⟩)
  · exact Or.inr (Or.inr (Or.inl fun x a =>
      mem_filter.mpr ⟨(mem_filter.mp a).1,h (mem_filter.mp a).2⟩))
  · refine Or.inr (Or.inr (Or.inr ?_))
    intro x hx
    exact mem_union.mpr ((mem_union.mp (h (he _ hx))).imp
      (fun ha => mem_filter.mpr ⟨hx,ha⟩) (fun hb => mem_filter.mpr ⟨hx,hb⟩))

lemma singleton_compatible (E : Finset α) (x : α) (B : Finset α) : Compatible E {x} B := by
  by_cases h : x ∈ B
  · exact Or.inr (Or.inl (singleton_subset_iff.mpr h))
  exact Or.inl (disjoint_singleton_left.mpr h)

lemma Compatible.symm {A B : Finset α} (h : Compatible E A B) : Compatible E B A := by
  rcases h with h|h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · rw [union_comm] at h
    exact Or.inr (Or.inr (Or.inr h))

/-- Pull back a compatible rank presentation. Distinct original cuts may
coincide on the labels. Use the true maximum over bases for the new cap. -/
theorem lift_presentation {r : ℕ} {L : Finset (Finset α)} {cap : Finset α → ℕ}
    (hrep : Presented E F r L cap)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Compatible E A B)
    (he : ∀ x ∈ S, π x ∈ E)
    (hn : ∃ P, Lift S π F P) :
    ∃ (K : Finset (Finset β)) (c : Finset β → ℕ), Presented S (Lift S π F) r K c ∧
       (∀ U ∈ K, U ⊆ S) ∧ ∀ U ∈ K, ∀ V ∈ K, Compatible S U V := by
  classical
  let D := S.powerset.filter (Lift S π F)
  have nd : D.Nonempty := by
    obtain ⟨P,hp⟩ := hn
    exact ⟨P,mem_filter.mpr ⟨mem_powerset.mpr hp.1,hp⟩⟩
  have mx : ∀ U : Finset β, ∃ B ∈ D, ∀ X ∈ D, (X ∩ U).card ≤ (B ∩ U).card :=
    fun U => exists_max_image D (fun B => (B ∩ U).card) nd
  choose b hb hi using mx
  have good : ∀ U, Lift S π F (b U) := fun U => (mem_filter.mp (hb U)).2
  have sub : ∀ P ⊆ S, P.image π ⊆ E := by
    rintro P hp _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact he x (hp hx)
  let K := (L ∪ E.image (fun x => ({x} : Finset α))).image (fibre S π)
  let c := fun U => (b U ∩ U).card
  have c_le (A : Finset α) : c (fibre S π A) = ((b (fibre S π A)).image π ∩ A).card :=
    lift_card (good _).1 (good _).2.1 A
  refine ⟨K,c,?_,?_,?_⟩
  · intro P hp
    constructor
    · intro h
      refine ⟨?_,fun U _ => hi U P (mem_filter.mpr ⟨mem_powerset.mpr hp,h⟩)⟩
      rw [← card_image_of_injOn h.2.1]
      exact ((hrep _ (sub _ hp)).mp h.2.2).1
    rintro ⟨hp',hcount⟩
    have inj : Set.InjOn π (P : Set β) := by
      intro x hx y hy hxy
      have hh : fibre S π {π x} ∈ K :=
        mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ (he _ (hp hx))))
      have hh' := hcount _ hh
      rw [c_le] at hh'
      have small : (P ∩ fibre S π {π x}).card ≤ 1 :=
        hh'.trans ((card_le_card inter_subset_right).trans (card_singleton _).le)
      exact card_le_one.mp small x (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨hp hx,mem_singleton_self _⟩⟩)
        y (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨hp hy,mem_singleton.mpr hxy.symm⟩⟩)
    refine ⟨hp,inj,(hrep _ (sub _ hp)).mpr ⟨(card_image_of_injOn inj).trans hp',?_⟩⟩
    intro A ha
    have hh := hcount _ (show fibre S π A ∈ K from mem_image_of_mem _ (mem_union_left _ ha))
    rw [lift_card hp inj,c_le] at hh
    have g := good (fibre S π A)
    exact hh.trans (((hrep _ (sub _ g.1)).mp g.2.2).2 A ha)
  · intro U hu
    obtain ⟨A,_,rfl⟩ := mem_image.mp hu
    exact filter_subset _ _
  intro U hu V hv
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨B,hb',rfl⟩ := mem_image.mp hv
  apply fibre_compatible he
  rcases mem_union.mp ha with ha|ha
  · rcases mem_union.mp hb' with hb'|hb'
    · exact hc _ ha _ hb'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb'
    exact (singleton_compatible _ _ _).symm
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  exact singleton_compatible _ _ _


theorem all_labels {r : ℕ} {L : Finset (Finset α)} {cap : Finset α → ℕ}
    (hrep : Presented E F r L cap)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Compatible E A B)
    (he : ∀ x ∈ S, π x ∈ E)
    (m : ℕ) (hs : Packs (Lift S π F) (m+1) S) :
    ∃ M : Matroid β, M.E = (S : Set β) ∧
      ∀ B, M.IsBase B ↔ ∃ P, Removable (Lift S π F) m S P ∧ (P : Set β) = B := by
  have hn : ∃ P, Lift S π F P := by obtain ⟨P,_,h,_⟩ := hs; exact ⟨P,h⟩
  obtain ⟨K,c,hk,hu,hr⟩ := lift_presentation hrep hc he hn
  exact compatible_matroid hk hu hr m hs

theorem balance_labels {r : ℕ} {L : Finset (Finset α)} {cap : Finset α → ℕ}
    (hrep : Presented E F r L cap)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Compatible E A B)
    (he : ∀ x ∈ S, π x ∈ E)
    {H : Finset (Finset β)} (hH : Nested H) (hHE : ∀ U ∈ H, U ⊆ S)
    (m : ℕ) (hs : Packs (Lift S π F) (m+1) S) :
    Packs (fun B => Lift S π F B ∧ ∀ U ∈ H, U.card / (m+1) ≤ (B ∩ U).card ∧
      (B ∩ U).card ≤ (U.card+m)/(m+1)) (m+1) S := by
  have hn : ∃ P, Lift S π F P := by obtain ⟨P,_,h,_⟩ := hs; exact ⟨P,h⟩
  obtain ⟨K,c,hk,hu,hr⟩ := lift_presentation hrep hc he hn
  exact compatible_balance hk hu hr hH hHE m hs

end RotaSeries.P10
