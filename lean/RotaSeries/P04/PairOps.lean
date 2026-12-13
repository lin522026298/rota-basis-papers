module
public import RotaSeries.P04.Relax

/-! # Individual and simultaneous switches in a fixed pairing -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}

def Coupled (F : Switching α m r) (C : Fin m → Finset α) (i j : Fin m)
    (e : ↥(C i \ C j) ≃ ↥(C j \ C i)) : Prop :=
  ∀ S : Finset ↥(C i \ C j),
      ∃ D, F.legal D ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
        D i = (C i \ S.image Subtype.val) ∪ S.image (fun x => (e x).val) ∧
        D j = (C j \ S.image (fun x => (e x).val)) ∪ S.image Subtype.val

lemma Cube.pair (h : Cube F) (l : F.legal C) (hij : i ≠ j) :
    ∃ e, Coupled F C i j e := h.all l hij

namespace Coupled
variable {e : ↥(C i \ C j) ≃ ↥(C j \ C i)}

lemma one (h : Coupled F C i j e) (x : ↥(C i \ C j)) :
    ∃ D, F.legal D ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      D i = sw (C i) x.val (e x).val ∧ D j = sw (C j) (e x).val x.val := by
  obtain ⟨D,hd,hk,hi,hj⟩ := h {x}
  refine ⟨D,hd,hk,?_,?_⟩ <;>
    simp only [hi,hj,image_singleton,sdiff_singleton_eq_erase,sw,union_singleton]

private lemma change_twice {a b u v : α} (h : u ≠ b) (X : Finset α) :
    (X \ {a,b}) ∪ {u,v} = sw (sw X a u) b v := by
  ext x
  simp only [sw,mem_insert,mem_union,mem_sdiff,mem_erase,mem_singleton]
  grind

lemma two (h : Coupled F C i j e) (x y : ↥(C i \ C j)) :
    ∃ D, F.legal D ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      D i = sw (sw (C i) x.val (e x).val) y.val (e y).val ∧
      D j = sw (sw (C j) (e x).val x.val) (e y).val y.val := by
  obtain ⟨D,hd,hk,hi,hj⟩ := h {x,y}
  have ha : (e x).val ≠ y.val := fun h => (mem_sdiff.mp (e x).property).2
    (h.symm ▸ (mem_sdiff.mp y.property).1)
  have hb : x.val ≠ (e y).val := fun h => (mem_sdiff.mp x.property).2
    (h.symm ▸ (mem_sdiff.mp (e y).property).1)
  refine ⟨D,hd,hk,?_,?_⟩
  · rw [hi,image_insert,image_insert,image_singleton,image_singleton,change_twice ha]
  · rw [hj,image_insert,image_insert,image_singleton,image_singleton,change_twice hb]

end Coupled

structure Wide (F : Switching α m r) (A : Cuts α r) : Prop where
  cube : Cube F
  pav : PavingCuts A
  nosol : ∀ C, F.legal C → ¬∀ i, A.Good (C i)

namespace PavingCuts

lemma one_outside (hp : PavingCuts A) (hx : X.card = r)
    (hh : H ∈ A.sets) (h : (X \ H).card = 1) : A.Good X := by
  apply Cuts.good_of_not_bad
  rintro ⟨K,hK⟩
  have h₁ := hp _ hh
  have h₂ := card_sdiff_add_card_inter X H
  by_cases hn : K = H
  · subst K;have := hK.high;omega
  have := hK.slack hx hh hn
  omega

/-- A common point outside a basis cannot extend two different
one-element deletions of that basis to dependent supports. -/
lemma two_deletions (hp : PavingCuts A) (hx : X.card = r) (hg : A.Good X)
    (hne : a ≠ b) (hh : H ∈ A.sets) (hk : K ∈ A.sets)
    (ha : X.erase a ⊆ H) (hb : X.erase b ⊆ K)
    {u : α} (nu : u ∉ X) (hu : u ∈ H) (ku : u ∈ K) : False := by
  by_cases he : H = K
  · subst K
    have hi : X ⊆ H := by
      intro x hx'
      by_cases e : x=a
      · exact hb (mem_erase.mpr ⟨e.symm ▸ hne,hx'⟩)
      exact ha (mem_erase.mpr ⟨e,hx'⟩)
    exact (not_lt_of_ge (hg H hh)) (hp.full hx hh hi).high
  have sub : insert u ((X.erase a).erase b) ⊆ H ∩ K := by
    apply insert_subset (mem_inter.mpr ⟨hu,ku⟩)
    intro x h
    obtain ⟨xb,h'⟩ := mem_erase.mp h
    exact mem_inter.mpr ⟨ha h',hb (mem_erase.mpr ⟨xb,(mem_erase.mp h').2⟩)⟩
  have hl := card_le_card sub
  rw [card_insert_of_notMem (by simp [nu])] at hl
  have := pred_card_le_card_erase (s:=X) (a:=a)
  have := pred_card_le_card_erase (s:=X.erase a) (a:=b)
  have := A.link H hh K hk he
  have := hp H hh
  have := hp K hk
  omega

lemma adjacent (hp : PavingCuts A) (hx : X.card = r) (h : A.Bad X H)
    (hk : A.Bad (sw X a b) K) (ha : a ∈ X) (_hb : b ∉ X) : b ∈ H := by
  by_contra hn
  have hf := hp.fix hx h ha hn
  exact (not_lt_of_ge (hf K hk.mem)) hk.high

end PavingCuts
end RotaSeries.P04
