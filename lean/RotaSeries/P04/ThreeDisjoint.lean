module

public import RotaSeries.P04.ThreeBase

/-! The case of two disjoint supports and a third copy of the good support. -/

@[expose] public section

namespace RotaSeries.P04.ThreeColumns

open Finset
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β}
    {X : Fin m → Finset α} {Y : Fin m → Finset β}
    {i j k : Fin m} {good : Finset β → Prop}

local notation "F" => directions E col v r

lemma direct_bad (ctx : SparseContext F (E.image v) good) (p : Realizes E col v r X Y)
    (l : OneBad F good Y i) (hij : i ≠ j) {a b : β}
    (ha : a ∈ Y i \ Y j) (hb : b ∈ Y j \ Y i) (h : Can X col v i j a b) :
    ¬ good (sw (Y j) b a) := by
  obtain ⟨Z,hz,hk,hi,hj⟩ := p.direct hij ha hb h
  rw [← hj]
  exact (ctx.transfer l hij ha hb hz hk hi).bad

/-- At most one direction in B can carry a colour absent from A. -/
lemma one_missing (ctx : SparseContext F (E.image v) good) (p : Realizes E col v r X Y)
    (l : OneBad F good Y i) (hij : i ≠ j) (dis : Disjoint (Y i) (Y j)) :
    ((Y j).filter fun b => ink X col v j b ∉ (X i).image col).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb b' hb'
  obtain ⟨bj,nb⟩ := mem_filter.mp hb
  obtain ⟨bj',nb'⟩ := mem_filter.mp hb'
  obtain ⟨a,ha,na⟩ : ∃ a ∈ X i, col a ∉ (X j).image col := by
    by_contra! h
    have sub : (X i).image col ⊆ (X j).image col :=
      image_subset_iff.mpr h
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injOn (p.lay.rainbow i),card_image_of_injOn (p.lay.rainbow j),p.lay.size,p.lay.size])
    obtain ⟨z,hz,_,he⟩ := p.carrier bj
    exact nb (eq.symm ▸ he ▸ (mem_image_of_mem col hz : col z ∈ (X j).image col))
  have am : v a ∈ Y i \ Y j :=
    mem_sdiff.mpr ⟨p.mem ha,disjoint_left.mp dis (p.mem ha)⟩
  have aux (x) (hx : x ∈ Y j) (n : ink X col v j x ∉ (X i).image col) :
      ¬ good (sw (Y j) x (v a)) :=
    direct_bad ctx p l hij am (mem_sdiff.mpr ⟨hx,disjoint_left.mp dis.symm hx⟩)
      (Or.inr ⟨by rw [p.ink_eq ha];exact na,n⟩)
  by_contra hn
  exact aux _ bj' nb' (erase_neighbour ctx (ctx.inside l.ok j) ((F).size l.ok j)
    bj bj' (ctx.inside l.ok i (p.mem ha)) (mem_sdiff.mp am).2 hn (aux _ bj nb))

theorem disjoint_case (ctx : SparseContext F (E.image v) good)
    (simple : ∀ c, Set.InjOn v (↑(E.filter (fun x => col x = c))))
    (l : OneBad F good Y i) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (far : 3 ≤ (Y i \ Y j).card) (dis : Disjoint (Y i) (Y j))
    (same : Y k = Y j) : False := by
  obtain ⟨X,p⟩ := realize l.ok
  let M := fun t => (Y t).filter fun b => ink X col v t b ∉ (X i).image col
  have small : (M j ∪ M k).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (one_missing ctx p l hij dis)
      (one_missing ctx p l hik (by rw [same];exact dis)))
  have hn : ¬ Y j ⊆ (M j ∪ M k) := by
    intro h
    have le := (card_le_card h).trans small
    have hh := far.trans (card_le_card sdiff_subset)
    rw [(F).size l.ok] at hh le
    omega
  obtain ⟨b,bj,miss⟩ := not_subset.mp hn
  have bk : b ∈ Y k := same.symm ▸ bj
  have nbi : b ∉ Y i := disjoint_left.mp dis.symm bj
  have aux (t) (ht : Y t = Y j) (hit : i ≠ t) (bt : b ∈ Y t) (hm : b ∉ M t) :
      ∃ a ∈ Y i, ink X col v i a = ink X col v t b ∧ ¬ good (sw (Y j) b a) := by
    have hmem : ink X col v t b ∈ (X i).image col := by
      by_contra h'
      exact hm (mem_filter.mpr ⟨bt,h'⟩)
    obtain ⟨a,ha,he⟩ := mem_image.mp hmem
    have ai := p.mem ha
    have ce := (p.ink_eq ha).trans he
    refine ⟨_,ai,ce,?_⟩
    rw [← ht]
    exact direct_bad ctx p l hit
      (mem_sdiff.mpr ⟨ai,by rw [ht];exact disjoint_left.mp dis ai⟩)
      (mem_sdiff.mpr ⟨bt,nbi⟩) (Or.inl ce)
  obtain ⟨a,ha,c,bad⟩ := aux j rfl hij bj (fun h => miss (mem_union_left _ h))
  obtain ⟨a',ha',c',bad'⟩ := aux k same hik bk (fun h => miss (mem_union_right _ h))
  have ne : a ≠ a' := by
    rintro rfl
    exact p.different simple hjk bj bk (c.symm.trans c')
  exact bad' (insert_neighbour ctx (ctx.inside l.ok j) ((F).size l.ok j) bj
    (disjoint_left.mp dis ha) (disjoint_left.mp dis ha')
    (ctx.inside l.ok i ha) (ctx.inside l.ok i ha') ne bad)

end RotaSeries.P04.ThreeColumns
