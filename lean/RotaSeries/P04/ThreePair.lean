module

public import RotaSeries.P04.ThreeDisjoint

/-! A pairing on directions retaining the occurrence data for each moved pair. -/

@[expose] public section

namespace RotaSeries.P04.ThreeColumns

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β}
    {X D : Fin m → Finset α} {Y Z : Fin m → Finset β}
    {i j k : Fin m} {good : Finset β → Prop} {t w : β}

local notation "F" => directions E col v r

/-- An aligned triple, with one shared direction t and its mate w. -/
structure Frame (Y : Fin m → Finset β) (i j k : Fin m) (t w : β) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  far : 3 ≤ (Y i \ Y j).card
  inter : Y i ∩ Y j = {t}
  nw : w ∉ Y i ∪ Y j
  third : Y k = sw (Y i) t w

namespace Frame
variable (f : Frame Y i j k t w)
include f

lemma ti : t ∈ Y i := (mem_inter.mp (f.inter.symm ▸ mem_singleton_self t)).1
lemma tj : t ∈ Y j := (mem_inter.mp (f.inter.symm ▸ mem_singleton_self t)).2
lemma tk : t ∉ Y k := by
  have nt : t ≠ w := fun h => f.nw (mem_union_left _ (h ▸ f.ti))
  simp [f.third,sw,nt]
lemma wi : w ∉ Y i := fun h => f.nw (mem_union_left _ h)
lemma wj : w ∉ Y j := fun h => f.nw (mem_union_right _ h)
lemma wk : w ∈ Y k := by rw [f.third]; exact mem_insert_self _ _
lemma ak (x : ↥(Y i \ Y j)) : x.val ∈ Y k := by
  rw [f.third]
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun h =>
    (mem_sdiff.mp x.property).2 (h.symm ▸ f.tj),(mem_sdiff.mp x.property).1⟩)
lemma bk (x : ↥(Y j \ Y i)) : x.val ∉ Y k := by
  rw [f.third]
  intro h
  exact (mem_insert.mp h).elim (fun e => f.wj (e ▸ (mem_sdiff.mp x.property).1))
    (fun e => (mem_sdiff.mp x.property).2 (mem_erase.mp e).2)
lemma dis : Disjoint (Y j) (Y k) := by
  apply disjoint_left.mpr
  intro a ha hb
  rw [f.third] at hb
  rcases mem_insert.mp hb with rfl|h
  · exact f.wj ha
  · exact (mem_erase.mp h).1 (mem_singleton.mp
      (f.inter ▸ (mem_inter.mpr ⟨(mem_erase.mp h).2,ha⟩ : a ∈ Y i ∩ Y j)))

end Frame

abbrev Left (Y : Fin m → Finset β) (i j : Fin m) := ↥(Y i \ Y j)
abbrev Matching (Y : Fin m → Finset β) (i j : Fin m) := Left Y i j ≃ Left Y j i

def Carries (E : Finset α) (col : α → Fin m) (v : α → β) (r : ℕ)
    (X : Fin m → Finset α) (Y : Fin m → Finset β) (i j : Fin m)
    (e : Matching Y i j) :=
  ∀ S : Finset (Left Y i j), ∃ D Z, Realizes E col v r D Z ∧
    (∀ l, l ≠ i → l ≠ j → D l = X l) ∧ D i ∪ D j = X i ∪ X j ∧
    Z i = SparseContext.change (Y i) Subtype.val (fun a => (e a).val) S ∧
    Z j = SparseContext.change (Y j) (fun a => (e a).val) Subtype.val S

lemma carrying (p : Realizes E col v r X Y) (hij : i ≠ j) :
    ∃ e, Carries E col v r X Y i j e := by
  obtain rfl : Y = (fun u => (X u).image v) := funext (fun u => (p.supp u).symm)
  obtain ⟨e,he⟩ := Alt.endpoints_directions p.lay p.inj hij
  let u := Alt.dirEquiv (X i) (X j) (p.inj i)
  let z := Alt.dirEquiv (X j) (X i) (p.inj j)
  let q := u.symm.trans (e.trans z)
  refine ⟨q,?_⟩
  intro S
  obtain ⟨D,ld,vd,dk,du,_,di,dj⟩ := he (S.image u.symm)
  have hl : (S.image u.symm).image (fun x => v x.val) = S.image Subtype.val := by
    rw [image_image]
    apply image_congr
    intro x _
    exact congrArg Subtype.val (u.apply_symm_apply x)
  have hr : (S.image u.symm).image (fun x => v (e x).val) =
      S.image (fun x => (q x).val) := by
    rw [image_image]
    rfl
  rw [hl,hr] at di dj
  exact ⟨D,_,⟨ld,vd,fun _ => rfl⟩,dk,du,di,dj⟩

variable {e : Matching Y i j}

lemma Carries.coupled (h : Carries E col v r X Y i j e) (p : Realizes E col v r X Y) :
    Coupled F Y i j e := by
  intro S
  obtain ⟨_,Z,q,dk,_,di,dj⟩ := h S
  refine ⟨Z,q.legal,?_,di,dj⟩
  intro k ki kj
  rw [← q.supp,dk k ki kj,p.supp]

lemma Carries.one_bad (h : Carries E col v r X Y i j e)
    (p : Realizes E col v r X Y) (ctx : SparseContext F (E.image v) good)
    (l : OneBad F good Y i) (hij : i ≠ j) (x : Left Y i j) :
    ¬ good (sw (Y j) (e x).val x.val) := by
  obtain ⟨T,ht,dt,di,dj⟩ := (h.coupled p).one x
  rw [← dj]
  exact (ctx.transfer l hij x.property (e x).property ht dt di).bad

/-- Flip two ordinary indices. The first column is bad again, and
the switched label at the first index still has its old colour. -/
lemma Carries.twice (h : Carries E col v r X Y i j e)
    (p : Realizes E col v r X Y) (ctx : SparseContext F (E.image v) good)
    (l : OneBad F good Y i) (f : Frame Y i j k t w)
    (x y : Left Y i j) (hne : x ≠ y) :
    ∃ D Z, Realizes E col v r D Z ∧ OneBad F good Z i ∧
      Z i = (Y i \ {x.val,y.val}) ∪ {(e x).val,(e y).val} ∧
      Z j = (Y j \ {(e x).val,(e y).val}) ∪ {x.val,y.val} ∧
      Z k = Y k ∧ D k = X k ∧
      ink D col v i (e x).val = ink X col v j (e x).val := by
  obtain ⟨D,Z,q,dk,du,di,dj⟩ := h {x,y}
  have hs := ctx.parity l f.ij e (h.coupled p) {x,y}
  obtain ⟨bi,gj⟩ := hs.1 (by simp [hne])
  rw [← di] at bi
  rw [← dj] at gj
  have same (u : Fin m) (ui : u ≠ i) (uj : u ≠ j) : Z u = Y u := by
    rw [← q.supp,dk _ ui uj,p.supp]
  have one : OneBad F good Z i := by
    refine ⟨q.legal,bi,?_⟩
    intro u ui
    by_cases uj : u = j
    · exact uj.symm ▸ gj
    rw [same _ ui uj]
    exact l.rest _ ui
  simp only [SparseContext.change,image_insert,image_singleton] at di dj
  refine ⟨D,Z,q,one,di,dj,same _ f.ik.symm f.jk.symm,dk _ f.ik.symm f.jk.symm,?_⟩
  have hm : (e x).val ∈ Z i := by rw [di];exact mem_union_right _ (mem_insert_self _ _)
  obtain ⟨a,ha,he,hcol⟩ := q.carrier hm
  have aj : a ∈ X j := (mem_union.mp (du ▸ (mem_union_left (D j) ha : a ∈ D i ∪ D j))).resolve_left
    (fun h' => (mem_sdiff.mp (e x).property).2 (he ▸ p.mem h'))
  rw [← hcol,← he,p.ink_eq aj]

lemma other_two (h : 3 ≤ (Y i \ Y j).card) (x : Left Y i j) :
    ∃ y z : Left Y i j, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have n : 1 < ((univ : Finset (Left Y i j)).erase x).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe]
    omega
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp n
  exact ⟨y,z,(mem_erase.mp hy).1.symm,(mem_erase.mp hz).1.symm,ne⟩

end RotaSeries.P04.ThreeColumns
