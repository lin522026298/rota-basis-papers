module
public import RotaSeries.P04.Incidence
public import RotaSeries.P04.SparseSplit

/-! Pin one pair and switch all the others. The actual labels travel
with their exclusive directions, even after two successive switches. -/
@[expose] public section
namespace RotaSeries.P04.Mobile
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β} {G : Finset β}
    {C D : Fin m → Finset α} {i j k : Fin m} {good : Finset β → Prop}

abbrev view (v : α → β) (C : Fin m → Finset α) := fun t => (C t).image v

structure Chart (E : Finset α) (col : α → Fin m) (v : α → β) (r : ℕ)
    (good : Finset β → Prop) (C : Fin m → Finset α) (i : Fin m) : Prop where
  layout : Layout E col r C
  inj : ∀ j, Set.InjOn v (C j : Set α)
  bad : OneBad (directions E col v r) good (view v C) i

lemma equal_distance (l : Chart E col v r good C i) (j k) :
    (view v C j \ view v C k).card = (view v C k \ view v C j).card := by
  rw [card_sdiff,card_sdiff,inter_comm,(directions E col v r).size l.bad.ok k,
      (directions E col v r).size l.bad.ok j]

lemma change_almost {X Y : Finset β} (a : β) (ha : a ∈ X \ Y)
    (b : β) (hb : b ∈ Y \ X) :
    (X \ ((X \ Y).erase a)) ∪ (Y \ X).erase b = sw Y b a := by
  obtain ⟨p,q⟩ := mem_sdiff.mp ha
  obtain ⟨u,w⟩ := mem_sdiff.mp hb
  ext z
  simp only [mem_union,mem_sdiff,mem_erase,sw,mem_insert]
  grind

lemma except_images {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Finset β}
    (p : ι ≃ ↥U) (a : ι) :
    (univ.erase a).image (fun x => (p x).val) = U.erase (p a).val := by
  ext z
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨fun e => (mem_erase.mp hb).1 (p.injective (Subtype.ext e)),(p b).property⟩
  intro h
  obtain ⟨ne,g⟩ := mem_erase.mp h
  obtain ⟨b,e⟩ := p.surjective ⟨z,g⟩
  have eq : (p b).val = z := congrArg Subtype.val e
  exact mem_image.mpr ⟨b,mem_erase.mpr ⟨fun t => ne (eq.symm.trans (congrArg (fun z => (p z).val) t)),mem_univ _⟩,eq⟩

/-- A fixed far pair of columns can exchange all but a prescribed exclusive
direction. Every third column separates that direction from its partner. -/
theorem pin (ctx : SparseContext (directions E col v r) G good)
    (l : Chart E col v r good C i) (ij : i ≠ j)
    (far : 3 ≤ (view v C i \ view v C j).card) {x : β} (hx : x ∈ view v C j \ view v C i) :
    ∃ a ∈ view v C i \ view v C j, ∃ D, Chart E col v r good D i ∧
     (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
       view v D i = sw (view v C j) x a ∧ view v D j = sw (view v C i) a x ∧
     ∀ k, k ≠ i → k ≠ j → (a ∈ view v C k ↔ x ∉ view v C k) := by
  obtain ⟨e,h⟩ := alternating_directions_all l.layout l.inj ij
  have allS : ∀ S : Finset ↥(view v C i \ view v C j),
      ∃ Z, (directions E col v r).legal Z ∧ (∀ k, k ≠ i → k ≠ j → Z k = view v C k) ∧
      Z i = SparseContext.change (view v C i) Subtype.val (fun a => (e a).val) S ∧
      Z j = SparseContext.change (view v C j) (fun a => (e a).val) Subtype.val S := by
    intro S
    obtain ⟨D,d,w,z,u,y⟩ := h S
    exact ⟨_,⟨D,d,w,rfl⟩,fun k a b => congrArg (image v) (z _ a b),u,y⟩
  obtain ⟨a,eq⟩ := e.surjective ⟨x,hx⟩
  have split (k) (ki : k ≠ i) (kj : k ≠ j) : a.val ∈ view v C k ↔ x ∉ view v C k := by
    obtain ⟨D,d,w,z,u,y⟩ := h {a}
    have ok : (directions E col v r).legal (view v D) := ⟨D,d,w,rfl⟩
    have h1 : view v D i = sw (view v C i) a.val x := by
      simpa only [image_singleton,sdiff_singleton_eq_erase,eq,sw,union_singleton] using u
    have h2 : view v D j = sw (view v C j) x a.val := by
      simpa only [image_singleton,sdiff_singleton_eq_erase,eq,sw,union_singleton] using y
    exact ctx.split_edge l.bad ij ki kj far a.property hx ok
      (fun t p q => congrArg (image v) (z _ p q)) h1 h2
  let S := univ.erase a
  have even : S.card % 2 = 0 := by
    have b := ctx.odd l.bad ij
    rw [show S = univ.erase a from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe]
    change ((view v C i \ view v C j).card - 1) % 2 = 0
    omega
  obtain ⟨D,d,w,z,u,y⟩ := h S
  have g := ((ctx.parity l.bad ij e allS S).1 even)
  have bd : ¬good (view v D i) := by rw [show view v D i = _ from u]; exact g.1
  have gj : good (view v D j) := by rw [show view v D j = _ from y]; exact g.2
  have hs : S.image Subtype.val = (view v C i \ view v C j).erase a.val :=
    except_images (Equiv.refl _) a
  have ht : S.image (fun x => (e x).val) = (view v C j \ view v C i).erase x := by
    simpa only [eq] using except_images e a
  refine ⟨_,a.property,D,⟨d,w,⟨⟨D,d,w,rfl⟩,bd,?_⟩⟩,z,?_,?_,split⟩
  · intro k ki
    by_cases kj : k=j
    · exact kj.symm ▸ gj
    change good ((D k).image v)
    rw [z _ ki kj]
    exact l.bad.rest k ki
  · rw [show view v D i = _ from u,hs,ht]
    exact change_almost _ a.property x hx
  · rw [show view v D j = _ from y,hs,ht]
    exact change_almost x hx a.val a.property

lemma motion (c : Layout E col r C) (d : Layout E col r D)
    (away : ∀ k, k ≠ i → k ≠ j → D k = C k)
    {x : α} (hx : x ∈ C j) (n : v x ∉ view v D j) : x ∈ D i := by
  have e := c.inside j hx
  rw [← d.cover] at e
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp e
  by_cases ki : k=i
  · exact ki ▸ hk
  by_cases kj : k=j
  · exact False.elim (n (mem_image_of_mem v (kj ▸ hk)))
  rw [away k ki kj] at hk
  exact False.elim (disjoint_left.mp (c.disj kj) hk hx)

end RotaSeries.P04.Mobile
