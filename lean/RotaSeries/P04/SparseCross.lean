module
public import RotaSeries.P04.SparsePairs

/-!
# Consequences of an odd distance between two good columns

A switch between these columns cannot cross the unique bad support.
A switch whose two endpoints both lie outside it preserves its status.
-/

@[expose] public section
namespace RotaSeries.P04.SparseContext
open Finset
open scoped Classical
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {X Y E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k : Fin m} {x y z : α}

lemma swap_adjacent (hy : y ∉ X) (_hz : z ∉ X) (hne : y ≠ z) :
    (sw X x y \ sw X x z).card = 1 := by
  have h : sw X x y \ sw X x z = {y} := by
    ext a
    simp only [sw,mem_sdiff,mem_erase,mem_insert,mem_singleton]
    by_cases h : a = y
    · subst a; simp [hy,hne]
    · tauto
  rw [h,card_singleton]

/-- Two bad supports with all other columns good must coincide. -/
lemma two_bad_equal (ctx : SparseContext F E good) (h : F.legal C)
    (hi : ¬good (C i)) (hj : ¬good (C j))
    (rest : ∀ k, k ≠ i → k ≠ j → good (C k)) : C i = C j := by
  by_contra hne
  have hij : i ≠ j := fun he => hne (he ▸ rfl)
  obtain ⟨e,hs⟩ := F.switch h hij
  have hx : ¬ C i ⊆ C j := fun hc => hne
    (eq_of_subset_of_card_le hc (by rw [F.size h _, F.size h _]))
  obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp hx
  let t : ↥(C i \ C j) := ⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩
  obtain ⟨b,b'⟩ := mem_sdiff.mp (e t).property
  obtain ⟨D,hd,dk,di,dj⟩ := hs t
  apply ctx.nosol D hd
  intro k
  by_cases hki : k = i
  · subst k
    exact ctx.nonadj _ (ctx.inside h i) _ (ctx.inside hd i)
      (F.size h _) (F.size hd _) (by rw [di]; exact sw_dist ha b') hi
  by_cases hkj : k = j
  · subst k
    exact ctx.nonadj _ (ctx.inside h j) _ (ctx.inside hd j)
      (F.size h _) (F.size hd _) (by rw [dj]; exact sw_dist b ha') hj
  rw [dk k hki hkj]
  exact rest k hki hkj

/-- Compare a change at j with the bad neighbour supplied by the i,j
matching. The two replacements must differ. -/
lemma different_arrival (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hx : x ∈ C j \ C i) (hy : y ∉ C j)
    (hd : F.legal D) (dj : D j = sw (C j) x y)
    (hne : ∀ a ∈ C i \ C j, ∀ P, F.legal P →
      (∀ t, t ≠ i → t ≠ j → P t = C t) →
      P i = sw (C i) a x → P j = sw (C j) x a → a ≠ y) :
    good (D j) := by
  obtain ⟨e,hs⟩ := F.switch l.ok hij
  obtain ⟨t,ht⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨P,hp,pk,pi,pj⟩ := hs t
  rw [ht] at pi pj
  have h' := ctx.transfer l hij t.property hx hp pk pi
  have he := hne _ t.property P hp pk pi pj
  exact ctx.nonadj _ (ctx.inside hp j) _ (ctx.inside hd j)
    (F.size hp _) (F.size hd _) (by rw [pj,dj]; exact swap_adjacent (mem_sdiff.mp t.property).2 hy he)
    h'.bad

lemma outside (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hik : i ≠ k)
    (hx : x ∈ C j \ C k) (hy : y ∈ C k \ C j)
    (hxA : x ∉ C i) (hyA : y ∉ C i)
    (hd : F.legal D) (dk : ∀ a, a ≠ j → a ≠ k → D a = C a)
    (dj : D j = sw (C j) x y) (dk' : D k = sw (C k) y x) : OneBad F good D i := by
  refine ⟨hd,by rw [dk i hij hik]; exact l.bad,?_⟩
  intro t hti
  by_cases htj : t = j
  · subst t
    exact ctx.different_arrival l hij (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hxA⟩)
      (mem_sdiff.mp hy).2 hd dj
      (fun a ha _ _ _ _ _ he => hyA (he ▸ (mem_sdiff.mp ha).1))
  by_cases htk : t = k
  · subst t
    exact ctx.different_arrival l hik (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,hyA⟩)
      (mem_sdiff.mp hx).2 hd dk'
      (fun a ha _ _ _ _ _ he => hxA (he ▸ (mem_sdiff.mp ha).1))
  rw [dk t htj htk]
  exact l.rest t hti

lemma no_cross (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ho : (C j \ C k).card % 2 = 1)
    (hx : x ∈ C j \ C k) (hy : y ∈ C k \ C j)
    (hd : F.legal D) (dk : ∀ a, a ≠ j → a ≠ k → D a = C a)
    (dj : D j = sw (C j) x y) (dk' : D k = sw (C k) y x)
    (hxA : x ∉ C i) : y ∉ C i := by
  intro hyA
  have hj : good (D j) := by
    apply ctx.different_arrival l hij (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hxA⟩)
      (mem_sdiff.mp hy).2 hd dj
    intro a ha P hp pk pi pj he
    have h := (ctx.parity_test l hij hik.symm hjk.symm ha
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hxA⟩) hp pk pi pj).mpr ho
    exact (mem_sdiff.mp hx).2 (h.mp (he.symm ▸ (mem_sdiff.mp hy).1))
  have hi : ¬good (D i) := by rw [dk i hij hik]; exact l.bad
  have rest (t : Fin m) (hti : t ≠ i) (htk : t ≠ k) : good (D t) := by
    by_cases htj : t = j
    · exact htj.symm ▸ hj
    rw [dk t htj htk]
    exact l.rest t hti
  have hk : good (D k) := by
    by_contra hn
    have he := ctx.two_bad_equal hd hi hn rest
    have hyD : y ∈ D k := by rw [← he,dk i hij hik]; exact hyA
    have hne : y ≠ x := fun he => hxA (he ▸ hyA)
    rw [dk'] at hyD
    simp [sw,hne] at hyD
  have l' : OneBad F good D i := ⟨hd,hi,fun t hti =>
    if ht : t = k then ht.symm ▸ hk else rest t hti ht⟩
  have h₁ := ctx.odd l hij
  have h₂ := ctx.odd l' hij
  rw [dk i hij hik,dj] at h₂
  have hc : (C i \ C j).card = (C j \ C i).card := by
    rw [card_sdiff,card_sdiff,inter_comm,F.size l.ok,F.size l.ok]
  have hc' : (C i \ sw (C j) x y).card = (sw (C j) x y \ C i).card := by
    have he : (sw (C j) x y).card = r := by rw [← dj,F.size hd]
    rw [card_sdiff,card_sdiff,inter_comm,F.size l.ok,he]
  have h := distance_switch (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).2 (C i)
  simp [hxA,hyA] at h
  omega

end RotaSeries.P04.SparseContext
