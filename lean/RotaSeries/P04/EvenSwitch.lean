module
public import RotaSeries.P04.SparseWords

/-! # Preserving maximality and the common directions under even switches -/
@[expose] public section
namespace RotaSeries.P04.Peak
open Finset SparseContext
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {X Y Z E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k : Fin m}

lemma exchange_identities (e : ↥(X \ Y) ≃ ↥(Y \ X)) (S : Finset ↥(X \ Y)) :
    leftSet e S ∩ rightSet e S = X ∩ Y ∧
    leftSet e S ∪ rightSet e S = X ∪ Y := by
  have ha : S.image Subtype.val ⊆ X \ Y := image_subset_iff.mpr (fun x _ => x.property)
  have hb : S.image (fun p => (e p).val) ⊆ Y \ X := image_subset_iff.mpr (fun x _ => (e x).property)
  constructor <;> ext x <;>
    have h₁ : x ∈ S.image Subtype.val → x ∈ X ∧ x ∉ Y := fun h => mem_sdiff.mp (ha h)
  all_goals
    have h₂ : x ∈ S.image (fun p => (e p).val) → x ∈ Y ∧ x ∉ X :=
      fun h => mem_sdiff.mp (hb h)
    simp only [leftSet,rightSet,change,mem_inter,mem_union,mem_sdiff]
    tauto

lemma switch_even (p : Peak F good C i j) (ctx : SparseContext F E good)
    {e : ↥(C i \ C j) ≃ ↥(C j \ C i)} (he : Coupled F C i j e)
    {S : Finset ↥(C i \ C j)} (hs : S.card % 2 = 0) :
    ∃ D, Peak F good D i j ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      D i = leftSet e S ∧ D j = rightSet e S ∧ D i ∩ D j = C i ∩ C j ∧
      D i ∪ D j = C i ∪ C j ∧ univ.biUnion D = univ.biUnion C := by
  obtain ⟨D,l,dk,di,dj⟩ := p.even_move ctx he hs
  have h := exchange_identities e S
  rw [← di,← dj] at h
  have eq : (D i \ D j).card = (C i \ C j).card := by
    rw [card_sdiff,card_sdiff,inter_comm (D j),h.1,inter_comm (C j),F.size l.ok,F.size p.solo.ok]
  refine ⟨D,⟨l,by rw [eq];exact p.far,by rw [eq];exact p.largest⟩,
    dk,di,dj,h.1,h.2,?_⟩
  ext z
  simp only [mem_biUnion,mem_univ,true_and]
  have cut (B : Fin m → Finset α) :
      (∃ k, z ∈ B k) ↔ z ∈ B i ∪ B j ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ z ∈ B k := by
    rw [mem_union]
    grind
  rw [cut D,cut C,h.2]
  apply or_congr_right
  refine exists_congr (fun k => ?_)
  by_cases ki : k=i
  · simp [ki]
  by_cases kj : k=j
  · simp [kj]
  rw [dk k ki kj]

lemma left_word {e : ↥(X \ Y) ≃ ↥(Y \ X)} (h : splits Z e) :
    leftSet e (word X Y Z) = X ∩ Y ∪ (active X Y ∩ Z) := by
  ext x
  have hp (a : ↥(X \ Y)) : a ∈ word X Y Z ↔ a.val ∉ Z := by simp [word,zeros]
  by_cases hxy : x ∈ X ∩ Y
  · exact iff_of_true ((left_cover _ _).1 hxy) (mem_union_left _ hxy)
  by_cases hu : x ∈ X ∪ Y
  · have h' : x ∈ active X Y := by
      simp only [active,mem_union,mem_sdiff,mem_inter] at hu hxy ⊢;tauto
    rw [mem_union,or_iff_right hxy,mem_inter,and_iff_right h']
    rcases mem_union.mp h' with hx|hy
    · let a : ↥(X \ Y) := ⟨x,hx⟩
      exact (left_zero e _ a).trans (by rw [hp,not_not])
    · obtain ⟨a,ha⟩ := e.surjective ⟨x,hy⟩
      have z : (e a).val = x := congrArg Subtype.val ha
      rw [← z,left_one,hp,h a,not_not]
  · have ha : x ∉ active X Y := by
      simp only [active,mem_union,mem_sdiff] at hu ⊢;tauto
    exact iff_of_false (fun h => hu ((left_cover _ _).2 h))
      (fun h => (mem_union.mp h).elim hxy (fun h => ha (mem_inter.mp h).1))
end RotaSeries.P04.Peak
