module
public import RotaSeries.P04.Cube

/-!
# Parity of switchable pairs in sparse paving

The hypotheses are formulated for a family of supports on a finite
ground set. They only use that two adjacent rank-sized supports cannot
both be bad and that the family has no all-good member.
-/

@[expose] public section
namespace RotaSeries.P04
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m r : ℕ}
    {X Y E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k : Fin m}

structure SparseContext (F : Switching α m r) (E : Finset α)
    (good : Finset α → Prop) : Prop where
  cube : Cube F
  inside : ∀ {C}, F.legal C → ∀ i, C i ⊆ E
  nonadj : ∀ X ⊆ E, ∀ Y ⊆ E, X.card = r → Y.card = r →
    (X \ Y).card = 1 → ¬good X → good Y
  nosol : ∀ C, F.legal C → ¬∀ i, good (C i)

structure OneBad (F : Switching α m r) (good : Finset α → Prop)
    (C : Fin m → Finset α) (i : Fin m) : Prop where
  ok : F.legal C
  bad : ¬good (C i)
  rest : ∀ j, j ≠ i → good (C j)

namespace SparseContext

def change (X : Finset α) (f g : ι → α) (S : Finset ι) :=
  (X \ S.image f) ∪ S.image g

lemma change_dist {f g : ι → α} {S : Finset ι} {x : ι}
    (hf : Function.Injective f) (hfx : f x ∈ X) (hg : ∀ y, g y ∉ X)
    (hx : x ∉ S) :
    (change X f g S \ change X f g (insert x S)).card = 1 := by
  have h1 : f x ∉ S.image f := by
    intro hm
    obtain ⟨y,hy,he⟩ := mem_image.mp hm
    exact hx (hf he ▸ hy)
  have h2 : f x ∉ S.image g := by
    intro hm
    obtain ⟨y,_,he⟩ := mem_image.mp hm
    exact hg y (he.symm ▸ hfx)
  have h3 : f x ≠ g x := fun h => hg x (h ▸ hfx)
  have h : change X f g S \ change X f g (insert x S) = {f x} := by
    ext a
    simp only [change,image_insert,mem_sdiff,mem_union,mem_insert,mem_singleton]
    by_cases he : a = f x
    · subst a
      simp [hfx,h1,h2,h3]
    · tauto
  rw [h,card_singleton]

lemma sw_dist {a b : α} (ha : a ∈ X) (hb : b ∉ X) : (X \ sw X a b).card = 1 := by
  have hne : a ≠ b := fun h => hb (h ▸ ha)
  have he : X \ sw X a b = {a} := by
    ext x
    simp only [sw,mem_sdiff,mem_insert,mem_erase,mem_singleton]
    by_cases h : x = a
    · subst x
      simp [ha,hne]
    · tauto
  rw [he,card_singleton]

lemma transfer (ctx : SparseContext F E good) (l : OneBad F good C i) (_hij : i ≠ j)
    {a b : α} (ha : a ∈ C i \ C j) (hb : b ∈ C j \ C i)
    (hd : F.legal D) (dk : ∀ k, k ≠ i → k ≠ j → D k = C k)
    (di : D i = sw (C i) a b) : OneBad F good D j := by
  have hg : good (D i) := ctx.nonadj _ (ctx.inside l.ok i) _ (ctx.inside hd i)
    (F.size l.ok i) (F.size hd i)
    (by rw [di];exact sw_dist (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).2) l.bad
  have hr (k) (hkj : k ≠ j) : good (D k) := by
    by_cases hki : k = i
    · exact hki.symm ▸ hg
    rw [dk k hki hkj]
    exact l.rest k hki
  exact ⟨hd,fun h => ctx.nosol D hd
    (fun k => if hk : k = j then hk.symm ▸ h else hr _ hk),hr⟩

/-- After an arbitrary subset of the chosen pairs has been exchanged,
the left column is bad for even subsets and the right column for odd ones. -/
theorem parity (ctx : SparseContext F E good) (l : OneBad F good C i) (hij : i ≠ j)
    (e : ↥(C i \ C j) ≃ ↥(C j \ C i))
    (hs : ∀ S : Finset ↥(C i \ C j), ∃ D, F.legal D ∧
      (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
      D i = change (C i) Subtype.val (fun a => (e a).val) S ∧
      D j = change (C j) (fun a => (e a).val) Subtype.val S)
    (S : Finset ↥(C i \ C j)) :
    let X := change (C i) Subtype.val (fun a => (e a).val) S
    let Y := change (C j) (fun a => (e a).val) Subtype.val S
    (S.card % 2 = 0 → ¬good X ∧ good Y) ∧ (S.card % 2 = 1 → good X ∧ ¬good Y) := by
  dsimp only
  induction S using Finset.induction_on with
  | empty =>
    simp only [change,image_empty,sdiff_empty,union_empty,card_empty]
    exact ⟨fun _ => ⟨l.bad,l.rest j hij.symm⟩,fun h => by omega⟩
  | @insert x S hx ih =>
    obtain ⟨D,hd,_,di,dj⟩ := hs S
    obtain ⟨D',hd',dk,di',dj'⟩ := hs (insert x S)
    rw [← di,← dj] at ih
    rw [← di',← dj',card_insert_of_notMem hx]
    have hl : ¬good (D i) → good (D' i) := by
      apply ctx.nonadj _ (ctx.inside hd i) _ (ctx.inside hd' i) (F.size hd i) (F.size hd' i)
      rw [di,di']
      exact change_dist Subtype.val_injective (mem_sdiff.mp x.property).1
        (fun y => (mem_sdiff.mp (e y).property).2) hx
    have hr : ¬good (D j) → good (D' j) := by
      apply ctx.nonadj _ (ctx.inside hd j) _ (ctx.inside hd' j) (F.size hd j) (F.size hd' j)
      rw [dj,dj']
      exact change_dist (fun _ _ h => e.injective (Subtype.ext h))
        (mem_sdiff.mp (e x).property).1 (fun y => (mem_sdiff.mp y.property).2) hx
    have hn : good (D' i) → good (D' j) → False := by
      intro h1 h2
      apply ctx.nosol D' hd'
      intro k
      by_cases hki : k = i
      · exact hki.symm ▸ h1
      by_cases hkj : k = j
      · exact hkj.symm ▸ h2
      rw [dk k hki hkj]
      exact l.rest k hki
    constructor
    · intro he
      have hg := hr (ih.2 (by omega)).2
      exact ⟨fun h => hn h hg,hg⟩
    · intro he
      have hg := hl (ih.1 (by omega)).1
      exact ⟨hg,hn hg⟩

theorem odd (ctx : SparseContext F E good) (l : OneBad F good C i) (hij : i ≠ j) :
    (C i \ C j).card % 2 = 1 := by
  obtain ⟨e,hs⟩ := ctx.cube.all l.ok hij
  have hp := ctx.parity l hij e hs univ
  have h1 : (univ : Finset ↥(C i \ C j)).image Subtype.val = C i \ C j := by
    ext x
    simp
  have h2 : univ.image (fun x => (e x).val) = C j \ C i := by
    ext x
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact (e a).property
    · intro h
      obtain ⟨a,ha⟩ := e.surjective ⟨x,h⟩
      exact mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val ha⟩
  have he : change (C i) Subtype.val (fun a => (e a).val) univ = C j := by
    rw [change,h1,h2]
    ext x
    simp only [mem_union,mem_sdiff]
    tauto
  by_contra hn
  have hh : (univ : Finset ↥(C i \ C j)).card % 2 = 0 := by
    rw [card_univ,Fintype.card_coe]
    omega
  exact (hp.1 hh).1 (he.symm ▸ l.rest j hij.symm)


/-- A one-pair switch changes the parity of the distance to W exactly
when W contains just one endpoint. -/
lemma distance_switch {a b : α} (ha : a ∈ Y) (hb : b ∉ Y)
    (W : Finset α) :
    (sw Y a b \ W).card + (if a ∈ W then 0 else 1) =
    (Y \ W).card + (if b ∈ W then 0 else 1) := by
  have he : (Y.erase a) \ W = (Y \ W).erase a := by
    ext z; simp only [mem_sdiff,mem_erase];tauto
  have h₁ : ((Y.erase a) \ W).card + (if a ∈ W then 0 else 1) = (Y \ W).card := by
    rw [he]
    by_cases h : a ∈ W
    · simp [h]
    · rw [ite_eq_right h]
      exact card_erase_add_one (mem_sdiff.mpr ⟨ha,h⟩)
  by_cases h : b ∈ W
  · have hm : sw Y a b \ W = (Y.erase a) \ W := by
      ext z
      simp only [sw,mem_sdiff,mem_insert]
      grind
    rw [hm,ite_eq_left h,add_zero,h₁]
  · have hm : sw Y a b \ W = insert b ((Y.erase a) \ W) := by
      ext z
      simp only [sw,mem_sdiff,mem_insert]
      grind
    rw [hm,ite_eq_right h,card_insert_of_notMem (by simp [hb])]
    omega

/-- The parity test works for every legal single switch. -/
theorem parity_test (ctx : SparseContext F E good) (l : OneBad F good C i) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j)
    {a b : α} (ha : a ∈ C i \ C j) (hb : b ∈ C j \ C i)
    (hd : F.legal D) (dk : ∀ w, w ≠ i → w ≠ j → D w = C w)
    (di : D i = sw (C i) a b) (dj : D j = sw (C j) b a) :
    (a ∈ C k ↔ b ∈ C k) ↔ (C j \ C k).card % 2 = 1 := by
  have lt := ctx.transfer l hij ha hb hd dk di
  have hodd := ctx.odd lt hkj.symm
  rw [dj,dk k hki hkj] at hodd
  have he := distance_switch (Y:=C j) (a:=b) (b:=a) (mem_sdiff.mp hb).1 (mem_sdiff.mp ha).2 (C k)
  by_cases h1 : a ∈ C k <;> by_cases h2 : b ∈ C k <;>
    simp [h1,h2] at he ⊢ <;> omega

/-- The first dichotomy of the splitting lemma. A third column either splits
every pair or gives equal membership to both ends of every pair. -/
theorem third (ctx : SparseContext F E good) (l : OneBad F good C i) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (e : ↥(C i \ C j) ≃ ↥(C j \ C i))
    (hs : ∀ x : ↥(C i \ C j), ∃ D, F.legal D ∧ (∀ w, w ≠ i → w ≠ j → D w = C w) ∧
      D i = sw (C i) x.val (e x).val ∧ D j = sw (C j) (e x).val x.val) :
    (∀ x : ↥(C i \ C j), x.val ∈ C k ↔ (e x).val ∉ C k) ∨
    (∀ x : ↥(C i \ C j), x.val ∈ C k ↔ (e x).val ∈ C k) := by
  have hh (x : ↥(C i \ C j)) :
      (x.val ∈ C k ↔ (e x).val ∈ C k) ↔ (C j \ C k).card % 2 = 1 := by
    obtain ⟨D,hd,dk,di,dj⟩ := hs x
    exact ctx.parity_test l hij hki hkj x.property (e x).property hd dk di dj
  by_cases h : (C j \ C k).card % 2 = 1
  · exact Or.inr (fun x => (hh x).mpr h)
  · left
    intro x
    have hne := mt (hh x).mp h
    tauto

end SparseContext
end RotaSeries.P04
