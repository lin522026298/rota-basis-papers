module
public import RotaSeries.P04.Wide

/-! # Forced crossings between a far donor and a near column -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}

/-- At most as many outside elements can stay on the same side
of the cut as there are outside elements in the other column. -/
lemma crossing_count (e : ↥(X \ Y) ≃ ↥(Y \ X)) (H : Finset α) :
    (X \ H).card ≤ (Y \ H).card +
      (univ.filter (fun x : ↥(X \ Y) => x.val ∉ H ∧ (e x).val ∈ H)).card := by
  let T := univ.filter (fun x : ↥(X \ Y) => x.val ∉ H ∧ (e x).val ∈ H)
  let f (a : α) := if ha : a ∈ X \ Y then (e ⟨a,ha⟩).val else a
  have hi : Set.InjOn f (↑(X \ H : Finset α) : Set α) := by
    intro x hx y hy eq
    dsimp [f] at eq
    split_ifs at eq with h₁ h₂ h₃
    · exact congrArg Subtype.val (e.injective (Subtype.ext eq))
    · exact False.elim ((mem_sdiff.mp (e ⟨x,h₁⟩).property).2 (eq.symm ▸ (mem_sdiff.mp hy).1))
    · exact False.elim ((mem_sdiff.mp (e ⟨y,h₃⟩).property).2 (eq ▸ (mem_sdiff.mp hx).1))
    · exact eq
  have sub : (X \ H).image f ⊆ (Y \ H) ∪ T.image (fun x => (e x).val) := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    dsimp [f]
    split
    · next h =>
        by_cases ht : (e ⟨x,h⟩).val ∈ H
        · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨⟨x,h⟩,
            mem_filter.mpr ⟨mem_univ _,hn,ht⟩,rfl⟩))
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr
            ⟨(mem_sdiff.mp (e ⟨x,h⟩).property).1,ht⟩))
    · next h =>
        exact mem_union.mpr (Or.inl (mem_sdiff.mpr
          ⟨Classical.byContradiction (fun hy => h (mem_sdiff.mpr ⟨hx,hy⟩)),hn⟩))
  rw [← card_image_of_injOn hi]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

lemma same_side_count (ha : a ∈ X) (hb : b ∉ X) (h : a ∈ H ↔ b ∈ H) :
    (sw X a b \ H).card = (X \ H).card := by
  have he := SparseContext.distance_switch ha hb H
  simp only [h] at he
  omega

namespace Wide
variable (w : Wide F A) (l : OneBad F A.Good C i) (hi : A.Bad (C i) H)
include w l hi

private lemma paired_outsider
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (d : 3 ≤ (C j \ H).card) (hk : (C k \ H).card = 1)
    {e : ↥(C j \ C k) ≃ ↥(C k \ C j)} (he : Coupled F C j k e)
    (y : ↥(C j \ C k)) (hy : y.val ∈ H ↔ (e y).val ∈ H)
    (x : ↥(C j \ C k)) (hx : x.val ∉ H) (hx' : (e x).val ∈ H) :
    ∃ J ∈ A.sets, (C j).erase x.val ⊆ J ∧ (e y).val ∈ J := by
  have hn : x ≠ y := by rintro rfl;exact hx (hy.mpr hx')
  obtain ⟨xj,xk⟩ := mem_sdiff.mp x.property
  obtain ⟨ek,ej⟩ := mem_sdiff.mp (e x).property
  have hj := SparseContext.distance_switch xj ej H
  rw [ite_eq_right hx,ite_eq_left hx'] at hj
  have hl : 1 ≤ (sw (C j) x.val (e x).val \ H).card := by omega
  have ht := SparseContext.distance_switch ek xk H
  rw [ite_eq_left hx',ite_eq_right hx] at ht
  have hr : (sw (C k) (e x).val x.val \ H).card = 2 := by omega
  obtain ⟨D,hd,dt,dj,dk⟩ := he.one x
  obtain ⟨J,hJ⟩ := (w.bad_both l hi hij hik hjk hd dt (by rw [dj];exact hl)
    (by rw [dk];exact hr)).1
  have hu := hJ.contained w.pav (F.size hd _)
  rw [dj] at hu hJ
  refine ⟨J,hJ.mem,Subset.trans (subset_insert _ _) hu,?_⟩
  have hn' : (e x).val ≠ (e y).val := fun h => hn (e.injective (Subtype.ext h))
  have yj : y.val ∈ sw (C j) x.val (e x).val :=
    mem_insert_of_mem (mem_erase.mpr
      ⟨fun h => hn (Subtype.ext h.symm),(mem_sdiff.mp y.property).1⟩)
  have yk : (e y).val ∉ sw (C j) x.val (e x).val :=
    fun h => (mem_insert.mp h).elim hn'.symm
      (fun h => (mem_sdiff.mp (e y).property).2 (mem_erase.mp h).2)
  have zj : (e y).val ∈ sw (C k) (e x).val x.val :=
    mem_insert_of_mem (mem_erase.mpr ⟨hn'.symm,(mem_sdiff.mp (e y).property).1⟩)
  have zk : y.val ∉ sw (C k) (e x).val x.val :=
    fun h => (mem_insert.mp h).elim (fun h => hn (Subtype.ext h.symm))
      (fun h => (mem_sdiff.mp y.property).2 (mem_erase.mp h).2)
  obtain ⟨T,hT,tt,tj,tk⟩ := he.two x y
  obtain ⟨K,hK⟩ := (w.bad_both l hi hij hik hjk hT tt
    (by rw [tj,same_side_count yj yk hy];exact hl)
    (by rw [tk,same_side_count zj zk hy.symm];exact hr)).1
  rw [tj] at hK
  exact w.pav.adjacent (by rw [← dj];exact F.size hd j) hJ hK yj yk

theorem cross
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (d : 3 ≤ (C j \ H).card) (hk : (C k \ H).card = 1)
    {e : ↥(C j \ C k) ≃ ↥(C k \ C j)} (he : Coupled F C j k e) :
    ∀ y, y.val ∈ H ↔ (e y).val ∉ H := by
  intro y
  by_contra h
  have hy : y.val ∈ H ↔ (e y).val ∈ H := by tauto
  have cnt := crossing_count e H
  let T := univ.filter (fun x : ↥(C j \ C k) => x.val ∉ H ∧ (e x).val ∈ H)
  have lt : 1 < T.card := by unfold T;omega
  obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp lt
  obtain ⟨J,jm,hJ,ju⟩ := w.paired_outsider l hi hij hik hjk d hk he y hy x
    (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
  obtain ⟨K,km,hK,ku⟩ := w.paired_outsider l hi hij hik hjk d hk he y hy z
    (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  exact w.pav.two_deletions (F.size l.ok _) (l.rest j hij.symm)
    (fun h => ne (Subtype.ext h)) jm km hJ hK (mem_sdiff.mp (e y).property).2 ju ku

end Wide
end RotaSeries.P04
