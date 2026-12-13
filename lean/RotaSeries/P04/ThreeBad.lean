module
public import RotaSeries.P04.ThreePair

/-! Bad neighbours of C are forced by two switches at a time. -/

@[expose] public section

namespace RotaSeries.P04.ThreeColumns

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β}
    {X D : Fin m → Finset α} {Y Z : Fin m → Finset β}
    {i j k : Fin m} {good : Finset β → Prop} {t w : β}


variable {e : Matching Y i j}
variable (h : Carries E col v r X Y i j e)
    (p : Realizes E col v r X Y) (ctx : SparseContext (directions E col v r) (E.image v) good)
    (l : OneBad (directions E col v r) good Y i) (f : Frame Y i j k t w)
include h p ctx l f

lemma Carries.no_special (x : Left Y i j) :
    ink X col v j (e x).val ≠ ink X col v k w := by
  intro hc
  obtain ⟨y,_,ne,_⟩ := other_two f.far x
  obtain ⟨D,Z,q,o,di,_,dk,d,c⟩ := h.twice p ctx l f x y ne
  have bx : (e x).val ∈ Z i \ Z k := by
    rw [di,dk]
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_insert_self _ _),f.bk _⟩
  have wt : w ∈ Z k \ Z i := by
    rw [dk,di]
    have nw (a : Left Y i j) : w ≠ (e a).val :=
      fun eq => f.wj (eq.symm ▸ (mem_sdiff.mp (e a).property).1)
    exact mem_sdiff.mpr ⟨f.wk,by simp [f.wi,nw x,nw y]⟩
  have c' : ink D col v k w = ink X col v k w := by
    unfold ink
    simp only [d]
  have bad := direct_bad ctx q o f.ik bx wt (Or.inl (c.trans (hc.trans c'.symm)))
  have eq : sw (Z k) w (e x).val = sw (Y i) t (e x).val := by
    rw [dk,f.third]
    simp [sw,erase_insert (show w ∉ (Y i).erase t by simp [f.wi])]
  rw [eq] at bad
  have ny := (mem_sdiff.mp (e x).property).2
  have bmem := ctx.inside l.ok j (mem_sdiff.mp (e x).property).1
  exact bad (ctx.nonadj (Y i) (ctx.inside l.ok i) (sw (Y i) t (e x).val)
    (insert_subset bmem ((erase_subset _ _).trans (ctx.inside l.ok i)))
    (((directions E col v r)).size l.ok _) ((Cuts.sw_size f.ti ny).trans (((directions E col v r)).size l.ok _))
    (SparseContext.sw_dist f.ti ny) l.bad)

private lemma one_of_two (x y : Left Y i j) (ne : x ≠ y) :
    ¬ good (sw (Y k) x.val (e x).val) ∨ ¬ good (sw (Y k) y.val (e x).val) := by
  obtain ⟨D,Z,_,o,di,dj,dk,_,_⟩ := h.twice p ctx l f x y ne
  obtain ⟨xi,xj⟩ := mem_sdiff.mp x.property
  obtain ⟨yi,yj⟩ := mem_sdiff.mp y.property
  obtain ⟨bxj,bxi⟩ := mem_sdiff.mp (e x).property
  obtain ⟨byj,byi⟩ := mem_sdiff.mp (e y).property
  have tx : t ≠ x.val := fun h => xj (h ▸ f.tj)
  have ty : t ≠ y.val := fun h => yj (h ▸ f.tj)
  have bt : (e x).val ≠ t := fun h => bxi (h.symm ▸ f.ti)
  have ct : (e y).val ≠ t := fun h => byi (h.symm ▸ f.ti)
  have bc : (e x).val ≠ (e y).val := fun h => ne (e.injective (Subtype.ext h))
  have wb : w ≠ (e x).val := fun h => f.wj (h.symm ▸ bxj)
  have wc : w ≠ (e y).val := fun h => f.wj (h.symm ▸ byj)
  have dis : Z i \ Z k = {t,(e x).val,(e y).val} := by
    rw [di,dk,f.third]
    ext a
    have ht := f.ti
    have hw := f.wi
    simp only [mem_sdiff,sw,mem_union,mem_insert,mem_erase,mem_singleton]
    grind
  have far : 3 ≤ (Z i \ Z k).card := by
    rw [dis,card_insert_of_notMem (by simp [bt.symm,ct.symm]),
      card_insert_of_notMem (by simp [bc]),card_singleton]
  have bx : (e x).val ∈ Z i \ Z k := by rw [dis];simp
  have nb : (e x).val ∉ Z j := by
    have h1 : (e x).val ≠ x.val := fun h => bxi (h.symm ▸ xi)
    have h2 : (e x).val ≠ y.val := fun h => bxi (h.symm ▸ yi)
    simp [dj,h1,h2]
  obtain ⟨u,hu⟩ := ((directions E col v r)).switch o.ok f.ik
  let z : Left Z i k := ⟨(e x).val,bx⟩
  let a := (u z).val
  have az : a ∈ Z k \ Z i := (u z).property
  obtain ⟨U,hl,hu',hi,hk⟩ := hu z
  have aj : a ∈ Z j := Classical.byContradiction (fun n =>
    nb ((ctx.split_edge o f.ik f.ij.symm f.jk far bx az hl hu' hi hk).mpr n))
  have nj : w ∉ Z j := by
    have wa : w ≠ x.val := fun h => f.wi (h.symm ▸ xi)
    have we : w ≠ y.val := fun h => f.wi (h.symm ▸ yi)
    simp [dj,f.wj,wa,we]
  have aw : a ≠ w := fun e => nj (e ▸ aj)
  have aa : a = x.val ∨ a = y.val := by
    rw [dk,di,f.third] at az
    simp only [mem_sdiff,sw,mem_insert,mem_union,mem_erase,mem_singleton] at az
    tauto
  have bad := (ctx.transfer o f.ik bx az hl hu' hi).bad
  change U k = sw (Z k) a (e x).val at hk
  rw [hk,dk] at bad
  rcases aa with eq|eq
  · left;rw [← eq];exact bad
  · right;rw [← eq];exact bad

theorem Carries.third_bad (x : Left Y i j) : ¬ good (sw (Y k) x.val (e x).val) := by
  by_contra hg
  obtain ⟨y,z,xy,xz,yz⟩ := other_two f.far x
  have by' := (one_of_two h p ctx l f x y xy).resolve_left (not_not.mpr hg)
  have bz := (one_of_two h p ctx l f x z xz).resolve_left (not_not.mpr hg)
  exact bz (erase_neighbour ctx (ctx.inside l.ok k) (((directions E col v r)).size l.ok k)
    (f.ak y) (f.ak z) (ctx.inside l.ok j (mem_sdiff.mp (e x).property).1)
    (f.bk _) (fun n => yz (Subtype.ext n)) by')

lemma Carries.no_ab (x y : Left Y i j) (ne : x ≠ y) :
    ¬ Can X col v j i (e x).val y.val := by
  intro can
  have ba := direct_bad ctx p l f.ij y.property (e x).property (by
    rcases can with c|c
    · exact Or.inl c.symm
    · exact Or.inr c.symm)
  have bb := h.one_bad p ctx l f.ij x
  exact ba (insert_neighbour ctx (ctx.inside l.ok j) (((directions E col v r)).size l.ok j)
    (mem_sdiff.mp (e x).property).1 (mem_sdiff.mp x.property).2 (mem_sdiff.mp y.property).2
    (ctx.inside l.ok i (mem_sdiff.mp x.property).1)
    (ctx.inside l.ok i (mem_sdiff.mp y.property).1)
    (fun he => ne (Subtype.ext he)) bb)

lemma Carries.no_bc (x y : Left Y i j) (ne : x ≠ y) :
    ¬ Can X col v j k (e x).val y.val := by
  intro can
  obtain ⟨bxj,bxi⟩ := mem_sdiff.mp (e x).property
  obtain ⟨yi,yj⟩ := mem_sdiff.mp y.property
  obtain ⟨T,ht,dt,dj,dk⟩ := p.direct f.jk
    (mem_sdiff.mpr ⟨bxj,f.bk _⟩) (mem_sdiff.mpr ⟨f.ak y,yj⟩) can
  have valne : x.val ≠ y.val := fun he => ne (Subtype.ext he)
  have bg : good (T j) := by
    rw [dj]
    exact insert_neighbour ctx (ctx.inside l.ok j) (((directions E col v r)).size l.ok j) bxj
      (mem_sdiff.mp x.property).2 yj (ctx.inside l.ok i (mem_sdiff.mp x.property).1)
      (ctx.inside l.ok i yi) valne (h.one_bad p ctx l f.ij x)
  have cg : good (T k) := by
    rw [dk]
    exact erase_neighbour ctx (ctx.inside l.ok k) (((directions E col v r)).size l.ok k)
      (f.ak x) (f.ak y) (ctx.inside l.ok j bxj) (f.bk _) valne (h.third_bad p ctx l f x)
  have ot : OneBad (directions E col v r) good T i := by
    refine ⟨ht,by rw [dt i f.ij f.ik];exact l.bad,?_⟩
    intro u ui
    by_cases uj : u=j
    · exact uj.symm ▸ bg
    by_cases uk : u=k
    · exact uk.symm ▸ cg
    rw [dt _ uj uk]
    exact l.rest _ ui
  have h₁ := ctx.odd l f.ij
  have h₂ := ctx.odd ot f.ij
  rw [dt i f.ij f.ik,dj] at h₂
  have hh := SparseContext.distance_switch bxj yj (Y i)
  rw [ite_eq_right bxi,ite_eq_left yi] at hh
  have e₁ := card_sdiff_add_card_inter (Y i) (Y j)
  have e₂ := card_sdiff_add_card_inter (Y j) (Y i)
  have e₃ := card_sdiff_add_card_inter (Y i) (sw (Y j) (e x).val y.val)
  have e₄ := card_sdiff_add_card_inter (sw (Y j) (e x).val y.val) (Y i)
  rw [inter_comm] at e₂ e₄
  rw [Cuts.sw_size bxj yj] at e₄
  have := ((directions E col v r)).size l.ok i
  have := ((directions E col v r)).size l.ok j
  omega

end RotaSeries.P04.ThreeColumns
