module
public import RotaSeries.P04.Move

/-! # Exchangeable families of direction supports -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

/-- A family closed under the individual switches of a matching between
the exclusive parts of any two columns. -/
structure Switching (α : Type*) [DecidableEq α] (m r : ℕ) where
  legal : (Fin m → Finset α) → Prop
  size : ∀ {C}, legal C → ∀ i, (C i).card = r
  switch : ∀ {C}, legal C → ∀ {i j}, i ≠ j →
    ∃ e : ↥(C i \ C j) ≃ ↥(C j \ C i), ∀ x, ∃ D, legal D ∧
      (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      D i = sw (C i) x.val (e x).val ∧ D j = sw (C j) (e x).val x.val

variable {F : Switching α m r}

structure MinSupport (F : Switching α m r) (A : Cuts α r) (C : Fin m → Finset α) : Prop where
  ok : F.legal C
  least : ∀ D, F.legal D → A.total C ≤ A.total D

theorem min_support (A : Cuts α r) (init : ∃ C, F.legal C) :
    ∃ C, MinSupport F A C := by
  classical
  let p := fun n => ∃ C, F.legal C ∧ A.total C = n
  obtain ⟨D,hd⟩ := init
  have h : ∃ n, p n := ⟨_,D,hd,rfl⟩
  obtain ⟨C,l,he⟩ := Nat.find_spec h
  exact ⟨C,l,fun U hU => he.le.trans (Nat.find_min' h ⟨U,hU,rfl⟩)⟩

namespace MinSupport
theorem transfer (l : MinSupport F A C) (hij : i ≠ j)
    (hi : A.Bad (C i) H) (ha : a ∈ C i \ C j) (hb : b ∈ C j \ C i)
    (h₁ : a ∈ H) (h₂ : b ∉ H)
    {D} (hd : F.legal D) (hdk : ∀ k, k ≠ i → k ≠ j → D k = C k)
    (hdi : D i = sw (C i) a b) (hdj : D j = sw (C j) b a) :
    MinSupport F A D ∧ ∃ K, A.Blocks (C j) K a b ∧ A.Bad (D j) K := by
  obtain ⟨hai,haj⟩ := mem_sdiff.mp ha
  obtain ⟨hbj,hbi⟩ := mem_sdiff.mp hb
  have he := Cuts.total_pair (A := A) hij hdk
  rw [hdi,hdj] at he
  have hl := l.least D hd
  have hf := hi.repair (F.size l.ok i) hai hbi h₁ h₂
  have hbl : ∃ K, A.Blocks (C j) K a b := by
    by_contra hno
    have := Cuts.no_block hbj haj hno
    omega
  obtain ⟨K,hK⟩ := hbl
  have hg := hK.cost (F.size l.ok j) hbj haj
  refine ⟨⟨hd,fun U hU => by have := l.least U hU;omega⟩,K,hK,?_⟩
  rw [hdj];exact hK.new_bad hbj haj

end MinSupport

/-- A small intersection prevents every matched pair of exclusive
directions from touching the opposite hyperplane. -/
lemma crossing_pair (e : ↥(X \ Y) ≃ ↥(Y \ X)) (hx : X ⊆ H) (hy : Y ⊆ K)
    (hl : (H ∩ K).card < X.card) :
    ∃ x, (x : ↥(X \ Y)).val ∉ K ∧ (e x).val ∉ H := by
  classical
  by_contra! hn
  let g (x : ↥(X \ Y)) := if x.val ∈ K then x.val else (e x).val
  have map (x : ↥(X \ Y)) : g x ∈ H ∩ K := by
    dsimp [g]
    split
    · next h => exact mem_inter.mpr ⟨hx (mem_sdiff.mp x.property).1,h⟩
    · next h => exact mem_inter.mpr ⟨hn x h,hy (mem_sdiff.mp (e x).property).1⟩
  have miss (x : ↥(X \ Y)) : g x ∉ X ∩ Y := by
    intro hg
    dsimp [g] at hg
    split at hg
    · exact (mem_sdiff.mp x.property).2 (mem_inter.mp hg).2
    · exact (mem_sdiff.mp (e x).property).2 (mem_inter.mp hg).1
  have inj : Function.Injective g := by
    intro x y eq
    dsimp [g] at eq
    split_ifs at eq
    · exact Subtype.ext eq
    · exact False.elim ((mem_sdiff.mp x.property).2 (eq.symm ▸ (mem_sdiff.mp (e y).property).1))
    · exact False.elim ((mem_sdiff.mp y.property).2 (eq ▸ (mem_sdiff.mp (e x).property).1))
    · exact e.injective (Subtype.ext eq)
  have sub : univ.image g ∪ (X ∩ Y) ⊆ H ∩ K :=
    union_subset (image_subset_iff.mpr (fun x _ => map x)) (inter_subset_inter hx hy)
  have dis : Disjoint (univ.image g) (X ∩ Y) := by
    refine disjoint_left.mpr ?_
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact miss x
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,
    card_univ,Fintype.card_coe,card_sdiff_add_card_inter] at hh
  omega
end RotaSeries.P04
