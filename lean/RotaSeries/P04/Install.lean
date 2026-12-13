module
public import RotaSeries.P04.Mobility

/-! Installing a prescribed occurrence in the far column. -/
@[expose] public section
namespace RotaSeries.P04.Mobile
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r d : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β} {G H : Finset β}
    {C D : Fin m → Finset α} {i j k : Fin m} {good : Finset β → Prop}

def out (v : α → β) (H : Finset β) (T : Finset α) := T.filter (fun x => v x ∉ H)

lemma outside_image (S : Finset α) : (out v H S).image v = S.image v \ H := by
  ext y
  simp only [out,mem_image,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨x,⟨p,q⟩,rfl⟩;exact ⟨⟨_,p,rfl⟩,q⟩
  rintro ⟨⟨x,h,rfl⟩,q⟩;exact ⟨x,⟨h,q⟩,rfl⟩

structure State (E : Finset α) (col : α → Fin m) (v : α → β) (r : ℕ)
    (good : Finset β → Prop) (H : Finset β) (d : ℕ)
    (C : Fin m → Finset α) (i j : Fin m) : Prop extends Chart E col v r good C i where
  sep : i ≠ j
  fixed : view v C i = H
  far : (view v C j \ H).card = d
  large : 3 ≤ d
  near : ∀ k, k ≠ i → k ≠ j → (view v C k \ H).card = 1

lemma State.count (s : State E col v r good H d C i j) (t) :
    (out v H (C t)).card = (view v C t \ H).card := by
  unfold out
  rw [← card_image_of_injOn ((s.inj t).mono (coe_subset.mpr
      (filter_subset (fun x => v x ∉ H) (C t))))]
  exact congrArg card (outside_image (C t))

lemma relative_swap {U : Finset β} {a b : β}
    (h : a ∈ U \ H) (h' : b ∈ H) (_hb : b ∉ U) :
    sw U a b \ H = (U \ H).erase a := by
  ext z
  simp only [sw,mem_sdiff,mem_insert,mem_erase]
  grind

lemma one_out {X Y : Finset β} {x y : β} (cx : (X \ Y).card = 1) (cy : (Y \ X).card = 1)
    (a : x ∈ X \ Y) (b : y ∈ Y \ X) : sw Y y x = X := by
  have one := card_le_one.mp cx.le
  have two := card_le_one.mp cy.le
  have sx : ∀ z, z ∈ X → z ∉ Y → z = x := fun z p q => one z (mem_sdiff.mpr ⟨p,q⟩) _ a
  have sy : ∀ z, z ∈ Y → z ∉ X → z = y := fun z p q => two z (mem_sdiff.mpr ⟨p,q⟩) _ b
  obtain ⟨u,t⟩ := mem_sdiff.mp a
  obtain ⟨v,r⟩ := mem_sdiff.mp b
  ext z
  simp only [sw,mem_insert,mem_erase]
  grind

theorem install (ctx : SparseContext (directions E col v r) G good)
    (s : State E col v r good H d C i j) {x y : α}
    (hx : x ∈ out v H (C j)) (hy : y ∈ out v H E) (ny : v y ∉ view v C j) :
    ∃ D k, State E col v r good H d D i k ∧ out v H (D k) = sw (out v H (C j)) x y := by
  obtain ⟨xj,xh⟩ := mem_filter.mp hx
  obtain ⟨ye,yh⟩ := mem_filter.mp hy
  have xb : v x ∈ view v C j := mem_image_of_mem _ xj
  have yx : v y ≠ v x := fun t => ny (t.symm ▸ xb)
  rw [← s.layout.cover] at ye
  obtain ⟨k,_,yk⟩ := mem_biUnion.mp ye
  have yc : v y ∈ view v C k := mem_image_of_mem _ yk
  have ki : k ≠ i := fun z => yh (by rw [← s.fixed,← z];exact yc)
  have kj : k ≠ j := fun z => ny (z ▸ yc)
  have nr := s.near k ki kj
  have yonly {a : β} (p : a ∈ view v C k) (q : a ∉ H) : a = v y :=
    card_le_one.mp nr.le _ (mem_sdiff.mpr ⟨p,q⟩) _ (mem_sdiff.mpr ⟨yc,yh⟩)
  have far : 3 ≤ (view v C i \ view v C j).card := by
    rw [equal_distance s.toChart,s.fixed,s.far]; exact s.large
  have xh' : v x ∈ view v C j \ view v C i := by
    rw [s.fixed]; exact mem_sdiff.mpr ⟨xb,xh⟩
  obtain ⟨a,ha,R,l,other,ri,rj,split⟩ := pin ctx s.toChart s.sep far xh'
  rw [s.fixed] at ha rj
  obtain ⟨ah,ab⟩ := mem_sdiff.mp ha
  have rk : R k = C k := other k ki kj
  have rk' : view v R k = view v C k := congrArg (image v) rk
  have ry : v y ∈ view v R k \ view v R i := by
    rw [rk',ri]
    exact mem_sdiff.mpr ⟨yc,by simp [sw,ny,show v y ≠ a from fun e => yh (e.symm ▸ ah)]⟩
  have rx : v x ∉ view v R i := by
    rw [ri]; simp [sw,show v x ≠ a from fun e => xh (e.symm ▸ ah)]
  have shorter : view v R i \ H = (view v C j \ H).erase (v x) := by
    rw [ri]
    exact relative_swap (mem_sdiff.mpr ⟨xb,xh⟩) ah ab
  have far' : 3 ≤ (view v R i \ view v R k).card := by
    have sub : view v R i \ H ⊆ view v R i \ view v R k := by
      intro z hz
      obtain ⟨m,n⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨m,fun w => ?_⟩
      rw [rk'] at w
      exact (mem_sdiff.mp ry).2 (yonly w n ▸ m)
    have u := card_le_card sub
    rw [shorter,card_erase_of_mem (mem_sdiff.mpr ⟨xb,xh⟩),s.far] at u
    have p := ctx.odd l.bad ki.symm
    have := s.large
    omega
  obtain ⟨t,ht,D,l',away,di,dk,pair⟩ := pin ctx l ki.symm far' ry
  have yt : v y ∉ view v R j := by
    rw [rj]; simp [sw,yx,yh]
  have tj := (pair j s.sep.symm kj.symm).mpr yt
  have th : t ∈ H := by
    rw [rj] at tj
    rcases mem_insert.mp tj with z|z
    · exact False.elim (rx (z ▸ (mem_sdiff.mp ht).1))
    exact (mem_erase.mp z).2
  have tc : t ∉ view v C k := by rw [← rk'];exact (mem_sdiff.mp ht).2
  have nk : (H \ view v C k).card = 1 := by
    rw [← s.fixed,equal_distance s.toChart,s.fixed];exact nr
  have dh : view v D i = H := by
    rw [di,rk']
    exact one_out nk nr (mem_sdiff.mpr ⟨th,tc⟩) (mem_sdiff.mpr ⟨yc,yh⟩)
  have final : view v D k \ H = insert (v y) ((view v C j \ H).erase (v x)) := by
    rw [dk,← shorter]
    ext z
    simp only [sw,mem_sdiff,mem_insert,mem_erase]
    grind
  have count : (view v D k \ H).card = d := by
    rw [final,card_insert_of_notMem (by simp [ny]),
      card_erase_of_mem (mem_sdiff.mpr ⟨xb,xh⟩),s.far];have := s.large;omega
  have st : State E col v r good H d D i k := by
    refine ⟨l',ki.symm,dh,count,s.large,?_⟩
    intro b bi bk
    change ((D b).image v \ H).card = _
    rw [away _ bi bk]
    by_cases bj : b=j
    · subst b
      change (view v R j \ H).card = _
      rw [rj,show sw H a (v x) \ H = {v x} by
        ext z; simp only [sw,mem_sdiff,mem_insert,mem_erase,mem_singleton];grind]
      simp
    rw [other _ bi bj]
    exact s.near b bi bj
  refine ⟨D,k,st,?_⟩
  have sy : y ∈ D k := by
    have h : y ∈ R k := by rw [rk];exact yk
    have u := l.layout.inside k h
    rw [← l'.layout.cover] at u
    obtain ⟨b,_,t'⟩ := mem_biUnion.mp u
    by_cases bk : b=k
    · exact bk ▸ t'
    by_cases bi : b=i
    · exact False.elim (yh (by rw [← dh,← bi];exact mem_image_of_mem _ t'))
    rw [away b bi bk] at t'
    exact False.elim (disjoint_left.mp (l.layout.disj bk) t' h)
  have ss : sw (out v H (C j)) x y ⊆ out v H (D k) := by
    intro z z0
    rcases mem_insert.mp z0 with h|h
    · exact h.symm ▸ mem_filter.mpr ⟨sy,yh⟩
    obtain ⟨zx,zz⟩ := mem_erase.mp h
    obtain ⟨zj,zh⟩ := mem_filter.mp zz
    have zn : v z ≠ v x := fun t => zx (s.inj j zj xj t)
    have zi : z ∈ R i := motion s.layout l.layout other zj (v:=v) (by rw [rj];simp [sw,zn,zh])
    exact mem_filter.mpr ⟨motion l.layout l'.layout (i:=k) (j:=i) (v:=v)
      (fun b u w => away b w u) zi (by rw [dh];exact zh),zh⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le ss
  rw [st.count,count,sw,card_insert_of_notMem (by
    intro z; exact ny (mem_image_of_mem _ (mem_filter.mp (mem_erase.mp z).2).1)),
    card_erase_of_mem hx,s.count,s.far]
  have := s.large
  omega
end RotaSeries.P04.Mobile
