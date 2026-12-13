module

public import RotaSeries.P04.ThreeMoves

/-!
The final three-column contradiction. In the one-common-direction case
the same argument handles all odd distances at least three. The disjoint
case is ThreeColumns.disjoint_case, imported above.
-/

@[expose] public section

namespace RotaSeries.P04.ThreeColumns

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β}
    {X D : Fin m → Finset α} {Y Z : Fin m → Finset β}
    {i j k : Fin m} {good : Finset β → Prop} {t w : β}

local notation "F" => directions E col v r

variable {e : Matching Y i j}

lemma Carries.choose (h : Carries E col v r X Y i j e)
    (p : Realizes E col v r X Y) (ctx : SparseContext F (E.image v) good)
    (simple : ∀ c, Set.InjOn v (↑(E.filter (fun x => col x = c))))
    (l : OneBad F good Y i) (f : Frame Y i j k t w) :
    ∃ x y : Left Y i j, x ≠ y ∧
      ink X col v j (e x).val = ink X col v i x.val ∧
      ink X col v j (e y).val = ink X col v k y.val ∧
      ink X col v j (e x).val ∉ (X k).image col ∧
      ink X col v j (e y).val ∉ (X i).image col := by
  let a := withHead t (fun x : Left Y i j => x.val)
  let b := withHead t (fun x => (e x).val)
  let c := withHead w (fun x : Left Y i j => x.val)
  let ca := ink X col v i ∘ a
  let cb := ink X col v j ∘ b
  let cc := ink X col v k ∘ c
  obtain ⟨ai,bj,ck⟩ := f.lists e
  obtain ⟨ia,ra⟩ := p.ink_list ai
  obtain ⟨ib,rb⟩ := p.ink_list bj
  obtain ⟨ic,rc⟩ := p.ink_list ck
  have hcol : Triple.Colours ca cb cc := by
    refine ⟨ia,ib,ic,?_,h.no_special p ctx l f,?_,?_⟩
    · intro x
      exact p.different simple f.ik (mem_sdiff.mp x.property).1 (f.ak x)
    · intro x y ne hd
      apply h.no_ab p ctx l f x y ne
      rcases hd with eq|⟨h₁,h₂⟩
      · exact Or.inl eq
      · exact Or.inr ⟨fun h => h₁ ((ra _).mp h),fun h => h₂ ((rb _).mp h)⟩
    · intro x y ne hd
      apply h.no_bc p ctx l f x y ne
      rcases hd with eq|⟨h₁,h₂⟩
      · exact Or.inl eq
      · exact Or.inr ⟨fun h => h₁ ((rc _).mp h),fun h => h₂ ((rb _).mp h)⟩
  have size : 3 ≤ Fintype.card (Left Y i j) := by
    rw [Fintype.card_coe]
    exact f.far
  obtain ⟨x,y,ne,eq₁,eq₂,miss₁,miss₂⟩ := Triple.choose_two hcol size
  exact ⟨x,y,ne,eq₁,eq₂,fun h => miss₁ ((rc _).mp h),fun h => miss₂ ((ra _).mp h)⟩

theorem single_case (ctx : SparseContext F (E.image v) good)
    (simple : ∀ c, Set.InjOn v (↑(E.filter (fun x => col x = c))))
    (l : OneBad F good Y i) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (far : 3 ≤ (Y i \ Y j).card) {t w : β} (inter : Y i ∩ Y j = {t})
    (nw : w ∉ Y i ∪ Y j) (hyk : Y k = sw (Y i) t w) : False := by
  have f : Frame Y i j k t w := ⟨hij,hik,hjk,far,inter,nw,hyk⟩
  obtain ⟨X,p⟩ := realize l.ok
  obtain ⟨e,h⟩ := carrying p hij
  obtain ⟨x,y,ne,eq₁,eq₂,miss₁,miss₂⟩ := h.choose p ctx simple l f
  obtain ⟨xi,xj⟩ := mem_sdiff.mp x.property
  obtain ⟨yi,yj⟩ := mem_sdiff.mp y.property
  obtain ⟨bxj,bxi⟩ := mem_sdiff.mp (e x).property
  obtain ⟨byj,byi⟩ := mem_sdiff.mp (e y).property
  obtain ⟨a,ha,va,ca⟩ := p.carrier xi
  obtain ⟨b,hb,vb,cb⟩ := p.carrier bxj
  obtain ⟨c,hc,vc,cc⟩ := p.carrier (f.ak y)
  obtain ⟨d,hd,vd,cd⟩ := p.carrier byj
  have hxy : x.val ≠ y.val := fun e => ne (Subtype.ext e)
  have hby : (e x).val ≠ (e y).val := fun z => ne (e.injective (Subtype.ext z))
  have cab : col a = col b := ca.trans (eq₁.symm.trans cb.symm)
  have ccd : col c = col d := cc.trans (eq₂.symm.trans cd.symm)
  obtain ⟨T,ht,ti,tj,tk,to'⟩ := p.reassign hij hik hjk ha hb hc hd
    (by rw [va]; exact xj) (by rw [vc]; exact yj)
    (by rw [vb]; exact bxi) (by rw [vb]; exact f.bk _)
    (by rw [vd]; exact byi) (by rw [vd]; exact f.bk _)
    (by rw [va,vc]; exact hxy) (by rw [vb,vd]; exact hby)
    cab ccd (by rw [cb]; exact miss₁) (by rw [cd]; exact miss₂)
  rw [va,vd] at ti
  rw [vb,va,vd,vc] at tj
  rw [vc,vb] at tk
  have ga : good (T i) := by
    apply ctx.nonadj _ (ctx.inside l.ok i) _ (ctx.inside ht i)
      ((F).size l.ok i) ((F).size ht i) _ l.bad
    rw [ti]
    exact SparseContext.sw_dist xi byi
  have gb : good (T j) := by
    have sub : sw (Y j) (e x).val x.val ⊆ E.image v :=
      insert_subset (ctx.inside l.ok i xi) ((erase_subset _ _).trans (ctx.inside l.ok j))
    have sz := (Cuts.sw_size bxj xj).trans ((F).size l.ok j)
    apply ctx.nonadj _ sub _ (ctx.inside ht j) sz ((F).size ht j) _ (h.one_bad p ctx l hij x)
    rw [tj]
    exact SparseContext.sw_dist (mem_insert_of_mem (mem_erase.mpr ⟨hby.symm,byj⟩))
      (by simp [sw,hxy.symm,yj])
  have gc : good (T k) := by
    rw [tk]
    exact erase_neighbour ctx (ctx.inside l.ok k) ((F).size l.ok k) (f.ak x) (f.ak y)
      (ctx.inside l.ok j bxj) (f.bk _) hxy (h.third_bad p ctx l f x)
  apply ctx.nosol T ht
  intro u
  by_cases ui : u = i
  · exact ui.symm ▸ ga
  by_cases uj : u = j
  · exact uj.symm ▸ gb
  by_cases uk : u = k
  · exact uk.symm ▸ gc
  rw [to' u ui uj uk]
  exact l.rest _ ui

end RotaSeries.P04.ThreeColumns
