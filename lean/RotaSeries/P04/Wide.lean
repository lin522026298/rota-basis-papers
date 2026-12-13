module
public import RotaSeries.P04.PairOps

/-! # A direct argument for large hyperplanes

Two outsiders cannot occur in a donor. If they did, transferring one
would leave both columns tight and therefore good. This argument works
without a parity assumption on the other outside counts.
-/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}

namespace Wide
variable (w : Wide F A) (l : OneBad F A.Good C i) (hi : A.Bad (C i) H)
include w l hi

lemma replace (hji : j ≠ i) (ha : a ∈ C j \ C i) (hb : b ∈ C i \ C j)
    (han : a ∉ H) (hd : F.legal D) (dk : ∀ k, k ≠ j → k ≠ i → D k = C k)
    (di : D i = sw (C i) b a) : OneBad F A.Good D j := by
  have rest (k) (hkj : k ≠ j) : A.Good (D k) := by
    by_cases hk : k=i
    · rw [hk,di];exact w.pav.fix (F.size l.ok i) hi (mem_sdiff.mp hb).1 han
    rw [dk k hkj hk];exact l.rest k hk
  exact ⟨hd,fun hg => w.nosol D hd (fun k =>
    if h : k=j then h.symm ▸ hg else rest k h),rest⟩

lemma not_two (hij : i ≠ j) : (C j \ H).card ≠ 2 := by
  intro h
  have hx := hi.contained w.pav (F.size l.ok i)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C j \ H).card by omega)
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
  obtain ⟨e,he⟩ := F.switch l.ok hij.symm
  let x : ↥(C j \ C i) := ⟨a,mem_sdiff.mpr ⟨h₁,fun h => h₂ (hx h)⟩⟩
  obtain ⟨D,hd,dk,dj,di⟩ := he x
  have hbad := (w.replace l hi hij.symm x.property (e x).property h₂ hd dk di).bad
  apply hbad
  apply w.pav.one_outside (F.size hd _) hi.mem
  rw [dj]
  have ht := SparseContext.distance_switch h₁ (mem_sdiff.mp (e x).property).2 H
  rw [ite_eq_right h₂,ite_eq_left (hx (mem_sdiff.mp (e x).property).1)] at ht
  change (sw (C j) a (e x).val \ H).card = 1
  omega

private lemma neutral_partner (hij : i ≠ j)
    {e : ↥(C j \ C i) ≃ ↥(C i \ C j)} (he : Coupled F C j i e)
    (x y : ↥(C j \ C i)) (nx : x.val ∉ H) (hy : y.val ∈ H) :
    ∃ K ∈ A.sets, (C j).erase x.val ⊆ K ∧ (e y).val ∈ K := by
  have hx := hi.contained w.pav (F.size l.ok i)
  obtain ⟨D,hd,dk,dj,di⟩ := he.one x
  have ld := w.replace l hi hij.symm x.property (e x).property nx hd dk di
  obtain ⟨K,hK⟩ : ∃ K, A.Bad (D j) K :=
    Classical.byContradiction (fun h => ld.bad (Cuts.good_of_not_bad h))
  have hK' := hK.contained w.pav (F.size hd _)
  rw [dj] at hK' hK
  refine ⟨K,hK.mem,Subset.trans (subset_insert _ _) hK',?_⟩
  obtain ⟨T,ht,tt,tj,ti⟩ := he.two x y
  have neq : x ≠ y := fun h => nx (h.symm ▸ hy)
  have ney : (e y).val ≠ (e x).val := fun h => neq (e.injective (Subtype.ext h.symm))
  have hti : A.Good (T i) := by
    apply w.pav.one_outside (F.size ht _) hi.mem
    rw [ti]
    have hu : (e y).val ∈ sw (C i) (e x).val x.val :=
      mem_insert_of_mem (mem_erase.mpr ⟨ney,(mem_sdiff.mp (e y).property).1⟩)
    have hv : y.val ∉ sw (C i) (e x).val x.val := by
      intro h
      exact (mem_insert.mp h).elim (fun h => neq (Subtype.ext h.symm))
        (fun h => (mem_sdiff.mp y.property).2 (mem_erase.mp h).2)
    have h₁ := SparseContext.distance_switch (mem_sdiff.mp (e x).property).1
      (mem_sdiff.mp x.property).2 H
    have h₂ := SparseContext.distance_switch hu hv H
    rw [ite_eq_left (hx (mem_sdiff.mp (e x).property).1),ite_eq_right nx,
      sdiff_eq_empty_iff_subset.mpr hx,card_empty] at h₁
    rw [ite_eq_left (hx (mem_sdiff.mp (e y).property).1),ite_eq_left hy] at h₂
    omega
  obtain ⟨J,hJ⟩ : ∃ J, A.Bad (T j) J := by
    by_contra hn
    apply w.nosol T ht
    intro k
    by_cases kj : k=j
    · rw [kj];exact Cuts.good_of_not_bad hn
    by_cases ki : k=i
    · rw [ki];exact hti
    rw [tt k kj ki];exact l.rest k ki
  rw [tj] at hJ
  apply w.pav.adjacent (by rw [← dj];exact F.size hd j) hK hJ
  · exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun h => neq (Subtype.ext h.symm),(mem_sdiff.mp y.property).1⟩)
  · intro h
    exact (mem_insert.mp h).elim ney
      (fun h => (mem_sdiff.mp (e y).property).2 (mem_erase.mp h).2)

/-- If there are at least two outside directions, none of the exclusive
directions of the donor is inside the deficient hyperplane. -/
theorem inside (hij : i ≠ j) (h₂ : 2 ≤ (C j \ H).card) : C j ∩ H ⊆ C i := by
  intro b hb
  by_contra hbi
  have hx := hi.contained w.pav (F.size l.ok i)
  let y : ↥(C j \ C i) := ⟨b,mem_sdiff.mpr ⟨(mem_inter.mp hb).1,hbi⟩⟩
  obtain ⟨e,he⟩ := w.cube.pair l.ok hij.symm
  obtain ⟨z,hz,t,ht,hne⟩ := one_lt_card.mp (show 1 < (C j \ H).card from h₂)
  have sub : C j \ H ⊆ C j \ C i := sdiff_subset_sdiff (Subset.refl _) hx
  obtain ⟨J,jm,hJ,ju⟩ := w.neutral_partner l hi hij he ⟨z,sub hz⟩ y
    (mem_sdiff.mp hz).2 (mem_inter.mp hb).2
  obtain ⟨K,km,hK,ku⟩ := w.neutral_partner l hi hij he ⟨t,sub ht⟩ y
    (mem_sdiff.mp ht).2 (mem_inter.mp hb).2
  exact w.pav.two_deletions (F.size l.ok _) (l.rest j hij.symm) hne jm km hJ hK
    (mem_sdiff.mp (e y).property).2 ju ku

private lemma still_bad (hij : i ≠ j) (hd : F.legal D) (di : D i = C i)
    (hj : 1 ≤ (D j \ H).card) (hrest : ∀ t, t ≠ i → t ≠ j → A.Good (D t))
    (hbad : ¬ A.Good (D j)) : False := by
  obtain ⟨J,hJ⟩ : ∃ J, A.Bad (D j) J :=
    Classical.byContradiction (fun h => hbad (Cuts.good_of_not_bad h))
  have hn : H ≠ J := by
    rintro rfl
    rw [sdiff_eq_empty_iff_subset.mpr (hJ.contained w.pav (F.size hd _)),card_empty] at hj
    omega
  obtain ⟨T,ht,tt,ti,tj⟩ := w.pav.pair_repair hd hij (di.symm ▸ hi) hJ hn
  apply w.nosol T ht
  intro t
  by_cases ei : t=i
  · rw [ei]; exact ti
  by_cases ej : t=j
  · rw [ej]; exact tj
  rw [tt t ei ej];exact hrest t ei ej

theorem bad_both (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hd : F.legal D)
    (dt : ∀ t, t ≠ j → t ≠ k → D t = C t)
    (hj : 1 ≤ (D j \ H).card) (hk : (D k \ H).card = 2) :
    (∃ J, A.Bad (D j) J) ∧ (∃ K, A.Bad (D k) K) := by
  have di := dt i hij hik
  have hh (t) (ti : t ≠ i) (tj : t ≠ j) (tk : t ≠ k) : A.Good (D t) := by
    rw [dt t tj tk];exact l.rest t ti
  have hn (gj : A.Good (D j)) (gk : A.Good (D k)) : False := by
    have ld : OneBad F A.Good D i := by
      refine ⟨hd,by rw [di];exact l.bad,fun t ti => ?_⟩
      by_cases tj : t=j
      · rw [tj];exact gj
      by_cases tk : t=k
      · rw [tk];exact gk
      exact hh t ti tj tk
    exact w.not_two ld (di.symm ▸ hi) hik hk
  constructor
  · by_contra ne
    have gj := Cuts.good_of_not_bad ne
    apply w.still_bad l hi hik hd di (by omega) _ (hn gj)
    intro t ti tk
    by_cases tj : t=j
    · rw [tj];exact gj
    exact hh t ti tj tk
  · by_contra ne
    have gk := Cuts.good_of_not_bad ne
    apply w.still_bad l hi hij hd di hj _ (fun h => hn h gk)
    intro t ti tj
    by_cases tk : t=k
    · rw [tk];exact gk
    exact hh t ti tj tk

end Wide
end RotaSeries.P04
