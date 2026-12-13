module
public import RotaSeries.P06.RankThree

/-! # Removing the disjointness convention by labelling the three representatives. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α : Type*} [DecidableEq α] {P Q X : Finset α} {M : Matroid α} [M.Finite]

def tag (i : Fin 3) (S : Finset α) : Finset (Fin 3 × α) :=
  S.image (Prod.mk i)

lemma tag_disjoint {i j : Fin 3} (h : i ≠ j) (P Q : Finset α) :
    Disjoint (tag i P) (tag j Q) := by
  rw [Finset.disjoint_left]
  intro x hp hq
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,_,e⟩ := Finset.mem_image.mp hq
  exact h (congrArg Prod.fst e.symm)

lemma tag_bij (i : Fin 3) (P : Finset α) :
    Set.BijOn Prod.snd (tag i P : Set (Fin 3 × α)) (P : Set α) := by
  simp only [tag, Finset.coe_image]
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩;exact hx
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    change x=y at h
    rw [h]
  · exact fun x hx => ⟨(i,x), ⟨x,hx,rfl⟩,rfl⟩

omit [DecidableEq α] [M.Finite] in
lemma lifted {B : Set (Fin 3 × α)} :
    (M.comap Prod.snd).IsBase B ↔
      M.IsBase (Prod.snd '' B) ∧ Set.InjOn Prod.snd B := by
  rw [Matroid.comap_isBase_iff,
    Set.image_preimage_eq M.E (show Function.Surjective (Prod.snd : Fin 3 × α → α) from
      fun x => ⟨(0,x),rfl⟩),Matroid.isBasis_ground_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Set.image_subset_iff.mp h.1.subset_ground⟩⟩

omit [M.Finite] in
lemma tag_base (i : Fin 3) (h : M.IsBase (P : Set α)) :
    (M.comap Prod.snd).IsBase (tag i P : Set (Fin 3 × α)) := by
  rw [lifted, (tag_bij i P).image_eq]
  exact ⟨h,(tag_bij i P).injOn⟩

/-- The three rows may overlap arbitrarily. Each copy is restored by
a bijection from the set of columns onto the prescribed row. -/
theorem overlapping {a b c : ℕ} (hn : a+b+c = rank M) (hp : 0 < rank M)
    (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α)) (hX : M.IsBase (X : Set α)) :
    ∃ (f : Fin a → Fin (a+b+c) → α) (g : Fin b → Fin (a+b+c) → α)
      (u : Fin c → Fin (a+b+c) → α),
      (∀ r, Set.BijOn (f r) Set.univ (P : Set α)) ∧
      (∀ r, Set.BijOn (g r) Set.univ (Q : Set α)) ∧
      (∀ r, Set.BijOn (u r) Set.univ (X : Set α)) ∧
      ∀ j, M.IsBase (Set.range (fun r => f r j) ∪ Set.range (fun r => g r j) ∪
        Set.range (fun r => u r j)) := by
  let N := M.comap (Prod.snd : Fin 3 × α → α)
  have : N.Finite := ⟨(Set.finite_univ.prod M.ground_finite).subset
    (fun p hp => ⟨Set.mem_univ p.1,hp⟩)⟩
  have h₀ := tag_base 0 hP
  have h₁ := tag_base 1 hQ
  have h₂ := tag_base 2 hX
  have he : a+b+c = rank N := by
    have e := (tag_bij 0 P).ncard_eq
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, card_eq_rank_of_isBase hP,
      card_eq_rank_of_isBase h₀] at e
    exact hn.trans e.symm
  have w := three_kinds (M := N) (show 0 < a+b+c by omega) he _ _ _ h₀ h₁ h₂
    (tag_disjoint (by decide) _ _) (tag_disjoint (by decide) _ _) (tag_disjoint (by decide) _ _)
  obtain ⟨f,g,u,hf,hg,hu,hb⟩ := w.restore he h₀ h₁ h₂
  refine ⟨fun r => Prod.snd ∘ f r,fun r => Prod.snd ∘ g r,fun r => Prod.snd ∘ u r,
    fun r => (tag_bij 0 P).comp (hf r),fun r => (tag_bij 1 Q).comp (hg r),
    fun r => (tag_bij 2 X).comp (hu r),fun j => ?_⟩
  have hj := (lifted.mp (hb j)).1
  rw [Set.image_union,Set.image_union,← Set.range_comp,← Set.range_comp,← Set.range_comp] at hj
  exact hj

end RotaSeries.P06
