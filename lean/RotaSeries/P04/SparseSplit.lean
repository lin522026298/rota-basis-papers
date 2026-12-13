module
public import RotaSeries.P04.SparseSquare
public import RotaSeries.P04.CubeDual

/-!
# Every third column splits all the paired directions

Applying the outside bound to complements gives the corresponding
inside bound. In the non-splitting case the two bounds cover all
positions of the original pair, leaving at most two.
-/

@[expose] public section
namespace RotaSeries.P04.SparseContext
open Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k : Fin m} {a b : α}

lemma dual (ctx : SparseContext F E good) (hE : r ≤ E.card) :
    SparseContext (F.dual E ctx.inside) E (fun X => good (E \ X)) := by
  refine ⟨ctx.cube.dual ctx.inside,?_,?_,?_⟩
  · rintro _ ⟨D,_,rfl⟩ i
    exact sdiff_subset
  · intro X hx Y hy hxl hyl hd
    apply ctx.nonadj _ sdiff_subset _ sdiff_subset
    · rw [card_sdiff_of_subset hx];omega
    · rw [card_sdiff_of_subset hy];omega
    · rw [complement_difference hy,card_sdiff,inter_comm,hyl]
      rw [card_sdiff,hxl] at hd
      exact hd
  · rintro _ ⟨D,hD,rfl⟩ hh
    apply ctx.nosol D hD
    intro i
    have h := hh i
    change good (E \ (E \ D i)) at h
    rwa [Finset.sdiff_sdiff_eq_self (ctx.inside hD i)] at h

lemma inside_one (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ho : (C j \ C k).card % 2 = 1) :
    ((C j \ C k) ∩ C i).card ≤ 1 := by
  let D := fun t => E \ C t
  have hE : r ≤ E.card := (F.size l.ok i).symm.le.trans (card_le_card (ctx.inside l.ok i))
  have he (t : Fin m) : E \ D t = C t := Finset.sdiff_sdiff_eq_self (ctx.inside l.ok t)
  have ld : OneBad (F.dual E ctx.inside) (fun X => good (E \ X)) D i :=
    ⟨⟨C,l.ok,rfl⟩,by rw [he];exact l.bad,fun t ht => by rw [he];exact l.rest t ht⟩
  have hm : D k \ D j = C j \ C k := complement_difference (ctx.inside l.ok j)
  have hh := (ctx.dual hE).at_most_one ld hik hij hjk.symm (by rwa [hm])
  have eq : (D k \ D j) \ D i = (C j \ C k) ∩ C i := by
    rw [hm]
    ext x
    have h : x ∈ C j → x ∈ E := fun hx => ctx.inside l.ok j hx
    simp only [D,mem_sdiff,mem_inter]
    tauto
  rwa [eq] at hh

/-- A good column far from the bad one has even distance to each
other good column. -/
theorem even_good_distance (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hfar : 3 ≤ (C i \ C j).card) :
    (C j \ C k).card % 2 = 0 := by
  by_contra hn
  have ho : (C j \ C k).card % 2 = 1 := by omega
  have he : (C k \ C j).card = (C j \ C k).card := by
    rw [card_sdiff,card_sdiff,inter_comm,F.size l.ok,F.size l.ok]
  have h1 := ctx.at_most_one l hij hki.symm hkj.symm ho
  have h2 := ctx.inside_one l hki.symm hij hkj (he.symm ▸ ho)
  have ht : ((C i \ C j) ∩ C k).card ≤ 1 := by
    apply le_trans _ h2
    apply card_le_card
    intro x hx
    obtain ⟨hx,hk⟩ := mem_inter.mp hx
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hk,hj⟩,hi⟩
  obtain ⟨e,hs⟩ := F.switch l.ok hij
  have hm (p : ↥(C i \ C j)) (hp : p.val ∉ C k) :
      (e p).val ∈ (C j \ C k) \ C i := by
    obtain ⟨D,hd,dk,di,dj⟩ := hs p
    have ht := (ctx.parity_test l hij hki hkj p.property (e p).property hd dk di dj).mpr ho
    obtain ⟨hj,hi⟩ := mem_sdiff.mp (e p).property
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,mt ht.mpr hp⟩,hi⟩
  have hs' : ((C i \ C j) \ C k).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
    have eq := card_le_one.mp h1 _ (hm ⟨a,ha⟩ ha') _ (hm ⟨b,hb⟩ hb')
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  have h := card_sdiff_add_card_inter (C i \ C j) (C k)
  omega

/-- The splitting lemma. It holds for each legal switch, independently
of the pairing used to produce that switch. -/
theorem split_edge (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hfar : 3 ≤ (C i \ C j).card)
    (ha : a ∈ C i \ C j) (hb : b ∈ C j \ C i)
    (hd : F.legal D) (dk : ∀ w, w ≠ i → w ≠ j → D w = C w)
    (di : D i = sw (C i) a b) (dj : D j = sw (C j) b a) :
    a ∈ C k ↔ b ∉ C k := by
  have h := ctx.even_good_distance l hij hki hkj hfar
  have hn : ¬ (a ∈ C k ↔ b ∈ C k) := fun he => by
    have := (ctx.parity_test l hij hki hkj ha hb hd dk di dj).mp he
    omega
  tauto

theorem splitall (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hfar : 3 ≤ (C i \ C j).card)
    (e : ↥(C i \ C j) ≃ ↥(C j \ C i))
    (hs : ∀ x : ↥(C i \ C j), ∃ D, F.legal D ∧ (∀ w, w ≠ i → w ≠ j → D w = C w) ∧
      D i = sw (C i) x.val (e x).val ∧ D j = sw (C j) (e x).val x.val) :
    ∀ x : ↥(C i \ C j), x.val ∈ C k ↔ (e x).val ∉ C k := by
  intro x
  obtain ⟨D,hd,dk,di,dj⟩ := hs x
  exact ctx.split_edge l hij hki hkj hfar x.property (e x).property hd dk di dj

end RotaSeries.P04.SparseContext
