module
public import RotaSeries.P10.Balance
public import RotaSeries.P10.Crossing

/-! From compatible bipartitions to a matroid on removable label sets. -/
@[expose] public section
namespace RotaSeries.P10
open Finset

variable {α : Type*} [DecidableEq α] {E : Finset α}

def Compatible (E A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ E ⊆ A ∪ B

def side (E : Finset α) (e : α) (A : Finset α) :=
  if e ∈ A then E \ A else A

/-- Choose the side of each split avoiding a common root. -/
theorem orient {A B : Finset α} (ha : A ⊆ E) (hb : B ⊆ E) {e : α} (he : e ∈ E)
    (h : Compatible E A B) : side E e A ⊆ side E e B ∨
      side E e B ⊆ side E e A ∨ Disjoint (side E e A) (side E e B) := by
  classical
  have h1 : ∀ x, x ∈ A → x ∈ E := fun _ h => ha h
  have h2 : ∀ x, x ∈ B → x ∈ E := fun _ h => hb h
  unfold side
  rcases h with h | h | h | h
  · by_cases ha' : e ∈ A <;> by_cases hb' : e ∈ B <;> simp only [ha',hb',ite_true,ite_false]
    · exact False.elim (disjoint_left.mp h ha' hb')
    · exact Or.inr (Or.inl (fun x hx => mem_sdiff.mpr ⟨h2 x hx,disjoint_left.mp h.symm hx⟩))
    · exact Or.inl (fun x hx => mem_sdiff.mpr ⟨h1 x hx,disjoint_left.mp h hx⟩)
    · exact Or.inr (Or.inr h)
  · by_cases ha' : e ∈ A
    · rw [ite_eq_left ha',ite_eq_left (h ha')]
      exact Or.inr (Or.inl (fun x hx => mem_sdiff.mpr
        ⟨(mem_sdiff.mp hx).1, fun hx' => (mem_sdiff.mp hx).2 (h hx')⟩))
    rw [ite_eq_right ha']
    split
    · exact Or.inr (Or.inr (disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (h hx)))
    · exact Or.inl h
  · by_cases hb' : e ∈ B
    · rw [ite_eq_left hb',ite_eq_left (h hb')]
      exact Or.inl (fun x hx => mem_sdiff.mpr
        ⟨(mem_sdiff.mp hx).1, fun hx' => (mem_sdiff.mp hx).2 (h hx')⟩)
    rw [ite_eq_right hb']
    split
    · exact Or.inr (Or.inr (disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx).2 (h hx')))
    · exact Or.inr (Or.inl h)
  · by_cases ha' : e ∈ A
    · rw [ite_eq_left ha']
      split
      · refine Or.inr (Or.inr (disjoint_left.mpr fun x hx hx' => ?_))
        exact (mem_union.mp (h (mem_sdiff.mp hx).1)).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hx').2
      · exact Or.inl (fun x hx => (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2)
    · rw [ite_eq_right ha',ite_eq_left ((mem_union.mp (h he)).resolve_left ha')]
      exact Or.inr (Or.inl (fun x hx => (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_right
        (mem_sdiff.mp hx).2))

/-- A rank presentation of a basis family on a fixed set of labels. -/
def Presented (E : Finset α) (F : Finset α → Prop) (r : ℕ)
    (L : Finset (Finset α)) (cap : Finset α → ℕ) : Prop :=
  ∀ B ⊆ E, F B ↔ B.card = r ∧ ∀ A ∈ L, (B ∩ A).card ≤ cap A

/-- A single interval per oriented side suffices, even if the input
includes inequalities on both sides of a split. -/
theorem representation {F : Finset α → Prop} {r : ℕ}
    {L : Finset (Finset α)} {cap : Finset α → ℕ}
    (hrep : Presented E F r L cap)
    (hset : ∀ A ∈ L, A ⊆ E)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Compatible E A B)
    (hne : ∃ P ⊆ E, F P) :
    ∃ (K : Finset (Finset α)) (lo hi : Finset α → ℕ), Nested K ∧ E ∈ K ∧
      lo E = hi E ∧ ∀ B ⊆ E, F B ↔ Feasible K lo hi B := by
  classical
  let D := E.powerset.filter F
  have nd : D.Nonempty := by
    obtain ⟨P,hp,h⟩ := hne
    exact ⟨P,mem_filter.mpr ⟨mem_powerset.mpr hp,h⟩⟩
  have d : ∀ B ∈ D, B ⊆ E ∧ F B ∧ B.card = r ∧ ∀ A ∈ L, (B ∩ A).card ≤ cap A := by
    intro B hb
    obtain ⟨hp,hf⟩ := mem_filter.mp hb
    exact ⟨mem_powerset.mp hp,hf,(hrep B (mem_powerset.mp hp)).mp hf⟩
  have imin : ∀ A : Finset α, ∃ B ∈ D, ∀ X ∈ D, (B ∩ A).card ≤ (X ∩ A).card :=
    fun A => exists_min_image D (fun B => (B ∩ A).card) nd
  have imax : ∀ A : Finset α, ∃ B ∈ D, ∀ X ∈ D, (X ∩ A).card ≤ (B ∩ A).card :=
    fun A => exists_max_image D (fun B => (B ∩ A).card) nd
  choose b hb blo using imin
  choose c hc' chi using imax
  let lo := fun A => (b A ∩ A).card
  let hi := fun A => (c A ∩ A).card
  have leq : lo E = r := by
    dsimp [lo]; rw [inter_eq_left.mpr (d _ (hb E)).1,(d _ (hb E)).2.2.1]
  have heq : hi E = r := by
    dsimp [hi]; rw [inter_eq_left.mpr (d _ (hc' E)).1,(d _ (hc' E)).2.2.1]
  obtain ⟨K,hk,hke,hcover⟩ :
      ∃ K : Finset (Finset α), Nested K ∧ E ∈ K ∧ ∀ A ∈ L, A ∈ K ∨ E \ A ∈ K := by
    by_cases hn : E.Nonempty
    · obtain ⟨e,he⟩ := hn
      let K := insert E (L.image (side E e))
      have hsub : ∀ A ∈ K, A ⊆ E := by
        intro U hu
        rcases mem_insert.mp hu with eq|hu
        · exact eq.subset
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
        unfold side
        split
        · exact sdiff_subset
        · exact hset A ha
      refine ⟨K,?_,mem_insert_self _ _,?_⟩
      · intro U hu V hv
        rcases mem_insert.mp hu with h|h
        · exact Or.inr (Or.inl (h.symm ▸ hsub _ hv))
        rcases mem_insert.mp hv with h'|h'
        · exact Or.inl (h'.symm ▸ hsub _ hu)
        obtain ⟨A,ha,rfl⟩ := mem_image.mp h
        obtain ⟨B,hb,rfl⟩ := mem_image.mp h'
        exact orient (hset _ ha) (hset _ hb) he (hc _ ha _ hb)
      · intro A ha
        have ht : side E e A ∈ K := mem_insert_of_mem (mem_image_of_mem _ ha)
        unfold side at ht
        split at ht
        · exact Or.inr ht
        · exact Or.inl ht
    · refine ⟨{E},?_,mem_singleton_self _,?_⟩
      · intro U hu V hv
        exact Or.inl ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm).subset
      · intro A ha
        exact Or.inl (mem_singleton.mpr (Subset.antisymm (hset A ha)
          (fun _ h => False.elim (hn ⟨_,h⟩))))
  refine ⟨K,lo,hi,hk,hke,leq.trans heq.symm,?_⟩
  intro P hp
  constructor
  · intro h U _
    have hd : P ∈ D := mem_filter.mpr ⟨mem_powerset.mpr hp,h⟩
    exact ⟨blo U P hd,chi U P hd⟩
  intro hf
  have hcard : P.card = r := by
    have hr := hf E hke
    rw [inter_eq_left.mpr hp,leq,heq] at hr
    exact hr.2.antisymm hr.1
  refine (hrep P hp).mpr ⟨hcard,?_⟩
  intro A ha
  rcases hcover A ha with haK|haK
  · exact (hf A haK).2.trans ((d _ (hc' A)).2.2.2 A ha)
  · have cn : ∀ X ⊆ E, (X ∩ (E \ A)).card + (X ∩ A).card = X.card := by
      intro X hX
      have hw : X ∩ (E \ A) = X \ (X ∩ A) := by
        ext x
        simp only [mem_inter,mem_sdiff]
        have : x ∈ X → x ∈ E := @hX x
        tauto
      rw [hw,card_sdiff_add_card_eq_card inter_subset_left]
    have hlow := (hf (E \ A) haK).1
    dsimp only [lo] at hlow
    have haux := d _ (hb (E \ A))
    have hsum := cn _ haux.1
    have hsum' := cn P hp
    have hupper := haux.2.2.2 A ha
    have hcard' := haux.2.2.1
    omega


theorem packs_congr {F G : Finset α → Prop} (he : ∀ P ⊆ E, F P ↔ G P)
    {S : Finset α} (hs : S ⊆ E) (m : ℕ) : Packs F m S ↔ Packs G m S := by
  induction m generalizing S with
  | zero => exact Iff.rfl
  | succ m ih =>
    rw [Packs,Packs]
    refine exists_congr fun P => ?_
    exact and_congr_right (fun h => and_congr (he _ (h.trans hs)) (ih (sdiff_subset.trans hs)))

/-- Positive implication for every compatible rank presentation on the labels.
The returned matroid is on the label set E itself. -/
theorem compatible_matroid {F : Finset α → Prop} {r : ℕ}
    {L : Finset (Finset α)} {cap : Finset α → ℕ}
    (hrep : Presented E F r L cap)
    (hset : ∀ A ∈ L, A ⊆ E)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Compatible E A B)
    (m : ℕ) (hs : Packs F (m+1) E) :
    ∃ M : Matroid α, M.E = (E : Set α) ∧
      ∀ B, M.IsBase B ↔ ∃ P, Removable F m E P ∧ (P : Set α) = B := by
  obtain ⟨P,hp,hf,hr⟩ := hs
  obtain ⟨K,l,u,nest,hk,hfix,iff⟩ := representation hrep hset hc ⟨P,hp,hf⟩
  have ha : Packs (Feasible K l u) (m+1) E :=
    (packs_congr iff (Subset.refl E) (m+1)).mp ⟨P,hp,hf,hr⟩
  have eq : Removable F m E = Removable (Feasible K l u) m E := by
    funext A
    apply propext
    exact and_congr_right (fun h => and_congr (iff _ h) (packs_congr iff sdiff_subset _))
  refine matroid_of_exchange ?_ ⟨P,hp,hf,hr⟩ fun _ h => h.1
  rw [eq]
  exact removable_exchange nest hk hfix (Subset.refl _) m ha

theorem compatible_balance {F : Finset α → Prop} {r : ℕ}
    {L : Finset (Finset α)} {cap : Finset α → ℕ}
    (hrep : Presented E F r L cap)
    (hset : ∀ A ∈ L, A ⊆ E)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Compatible E A B)
    {H : Finset (Finset α)} (hH : Nested H) (hHE : ∀ U ∈ H, U ⊆ E)
    (m : ℕ) (hs : Packs F (m+1) E) :
    Packs (fun B => F B ∧ ∀ U ∈ H, U.card / (m+1) ≤ (B ∩ U).card ∧
      (B ∩ U).card ≤ (U.card+m)/(m+1)) (m+1) E := by
  have hn : ∃ P ⊆ E, F P := by obtain ⟨P,hp,hf,_⟩ := hs; exact ⟨P,hp,hf⟩
  obtain ⟨K,l,u,nest,hk,hfix,iff⟩ := representation hrep hset hc hn
  have ha := (packs_congr iff (Subset.refl E) _).mp hs
  have hr := laminar_balance (Nat.succ_pos m) nest hk hfix hH hHE ha
  refine (packs_congr ?_ (Subset.refl E) _).mpr hr
  intro P hp
  simp only [iff P hp, Nat.succ_eq_add_one,← Nat.add_assoc,Nat.add_sub_cancel]

end RotaSeries.P10

