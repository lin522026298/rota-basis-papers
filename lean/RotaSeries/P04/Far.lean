module
public import RotaSeries.P04.Install

/-! A mobile far column can accommodate any two specified occurrences
of different directions. Counting colours then gives a contradiction. -/
@[expose] public section
namespace RotaSeries.P04.Mobile
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r d : ℕ}
    {E T : Finset α} {col : α → Fin m} {v : α → β} {G H : Finset β}
    {C D : Fin m → Finset α} {i j k : Fin m} {good : Finset β → Prop}

theorem fill (ok : Finset α → Prop)
    (free : d < (T.image v).card)
    (large : 2 ≤ d)
    (size : ∀ S, ok S → S.card = d)
    (inj : ∀ S, ok S → Set.InjOn v (S : Set α))
    (move : ∀ S, ok S → ∀ x ∈ S, ∀ y ∈ T, v y ∉ S.image v → ok (sw S x y))
    {S : Finset α} (init : ok S) {y z : α} (hy : y ∈ T) (ne : v y ≠ v z) :
    ∃ S', ok S' ∧ y ∈ S' ∧ (z ∈ S → z ∈ S') := by
  classical
  by_cases g : v y ∈ S.image v
  · obtain ⟨x,hx,e⟩ := mem_image.mp g
    have xn : x ≠ z := fun h => ne (e.symm.trans (congrArg v h))
    have miss : ¬ T.image v ⊆ S.image v := by
      intro h
      have := (card_le_card h).trans card_image_le
      rw [size S init] at this
      omega
    obtain ⟨a,ha,na⟩ := not_subset.mp miss
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    have h₁ := move S init x hx w hw na
    have n : v y ∉ (sw S x w).image v := by
      intro h
      obtain ⟨t,ht,et⟩ := mem_image.mp h
      rcases mem_insert.mp ht with rfl|ht
      · exact na (mem_image.mpr ⟨x,hx,e.trans et.symm⟩)
      exact (mem_erase.mp ht).1 (inj S init (mem_erase.mp ht).2 hx (et.trans e.symm))
    refine ⟨_,move _ h₁ w (mem_insert_self _ _) y hy n,mem_insert_self _ _,?_⟩
    intro hz
    have zw : z ≠ w := fun h => na (mem_image_of_mem _ (h ▸ hz))
    exact mem_insert_of_mem (mem_erase.mpr ⟨zw,
      mem_insert_of_mem (mem_erase.mpr ⟨xn.symm,hz⟩)⟩)
  have sz := size S init
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.erase z).card by
    by_cases zS : z ∈ S
    · rw [card_erase_of_mem zS];omega
    rw [erase_eq_of_notMem zS];omega)
  obtain ⟨n,hx'⟩ := mem_erase.mp hx
  exact ⟨_,move _ init x hx' y hy g,mem_insert_self _ _,
    fun hz => mem_insert_of_mem (mem_erase.mpr ⟨n.symm,hz⟩)⟩

lemma State.many (s : State E col v r good H d C i j) : m < (out v H E).card := by
  let f := fun k => out v H (C k)
  have u : univ.biUnion f = out v H E := by
    rw [← s.layout.cover]
    ext x
    simp [f,out,exists_and_right]
  have dis : Set.PairwiseDisjoint (univ : Finset (Fin m)) f :=
    fun a _ b _ h => (s.layout.disj h).mono (filter_subset _ _) (filter_subset _ _)
  have hz : (f i).card = 0 := by rw [show (f i).card = _ from s.count i,s.fixed];simp
  have hd : (f j).card = d := (s.count _).trans s.far
  have eq : ∀ k ∈ (univ.erase i).erase j, (f k).card = 1 := by
    intro k h
    obtain ⟨kj,g⟩ := mem_erase.mp h
    exact (s.count k).trans (s.near k (mem_erase.mp g).1 kj)
  have he : j ∈ univ.erase i := mem_erase.mpr ⟨s.sep.symm,mem_univ _⟩
  rw [← u,card_biUnion dis,← add_sum_erase _ (fun t => (f t).card) (mem_univ i),
    ← add_sum_erase _ (fun t => (f t).card) he,hz,hd,sum_congr rfl eq]
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem he,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]
  have := s.large
  omega

theorem clash (ctx : SparseContext (directions E col v r) (E.image v) good)
    (simple : ∀ c, Set.InjOn v (↑(E.filter (fun x => col x = c))))
    (s : State E col v r good H d C i j)
    (gap : ∃ w ∈ E.image v, w ∉ H ∪ view v C j) : False := by
  let T := out v H E
  let ok := fun S => ∃ (D : Fin m → Finset α) (k : Fin m), State E col v r good H d D i k ∧
      S = out v H (D k)
  have count : ∀ S, ok S → S.card = d := by
    rintro _ ⟨D,k,h,rfl⟩
    exact (h.count k).trans h.far
  have inj : ∀ S, ok S → Set.InjOn v (S : Set α) := by
    rintro _ ⟨D,k,h,rfl⟩
    exact (h.inj k).mono (coe_subset.mpr (filter_subset _ _))
  have move : ∀ S, ok S → ∀ x ∈ S, ∀ y ∈ T, v y ∉ S.image v → ok (sw S x y) := by
    rintro _ ⟨D,k,h,rfl⟩ x hx y hy n
    have nt : v y ∉ view v D k := fun m => n (by
      rw [outside_image];exact mem_sdiff.mpr ⟨m,(mem_filter.mp hy).2⟩)
    obtain ⟨Z,w,f,z⟩ := install ctx h hx hy nt
    exact ⟨Z,w,f,z.symm⟩
  have free : d < (T.image v).card := by
    obtain ⟨w,hw,n⟩ := gap
    have sub : view v C j \ H ⊆ (E.image v) \ H :=
      sdiff_subset_sdiff (image_mono _ (s.layout.inside _)) (Subset.refl _)
    have ne : ¬ E.image v \ H ⊆ view v C j \ H := fun z =>
      n (mem_union_right _ (mem_sdiff.mp (z (mem_sdiff.mpr
        ⟨hw,fun h => n (mem_union_left _ h)⟩))).1)
    rw [show T = out v H E from rfl,outside_image,← s.far]
    exact card_lt_card ⟨sub,ne⟩
  have no : ¬ Set.InjOn col (T : Set α) := by
    intro e
    have h := card_le_univ (T.image col)
    rw [card_image_of_injOn e,Fintype.card_fin] at h
    exact (not_lt_of_ge h) s.many
  unfold Set.InjOn at no
  push Not at no
  obtain ⟨x,hx,y,hy,e,n⟩ := no
  have vx : v x ≠ v y := fun z => n
    (simple (col x) (mem_filter.mpr ⟨(mem_filter.mp hx).1,rfl⟩)
     (mem_filter.mpr ⟨(mem_filter.mp hy).1,e.symm⟩) z)
  have st : ok (out v H (C j)) := ⟨C,j,s,rfl⟩
  have big : 2 ≤ d := by have := s.large;omega
  obtain ⟨S,hS,xx,_⟩ := fill ok free big count inj move st hx vx
  obtain ⟨_,⟨Z,k,hZ,rfl⟩,yy,xy⟩ := fill ok free big count inj move hS hy vx.symm
  exact n (hZ.layout.rainbow k (mem_filter.mp (xy xx)).1 (mem_filter.mp yy).1 e)

theorem no_mobile {Y : Fin m → Finset β}
    (ctx : SparseContext (directions E col v r) (E.image v) good)
    (simple : ∀ c, Set.InjOn v (↑(E.filter (fun x => col x = c))))
    (l : OneBad (directions E col v r) good Y i) (ij : i ≠ j)
    (far : 3 ≤ (Y i \ Y j).card)
    (near : ∀ k, k ≠ i → k ≠ j → (Y i \ Y k).card = 1)
    (gap : ∃ w ∈ E.image v, w ∉ Y i ∪ Y j) : False := by
  obtain ⟨C,hc,hv,e⟩ := l.ok
  subst Y
  have chart : Chart E col v r good C i := ⟨hc,hv,l⟩
  refine clash ctx simple (C:=C) (i:=i) (j:=j) (H:=view v C i)
    (d:=(view v C i \ view v C j).card) ⟨chart,ij,rfl,equal_distance chart j i,far,?_⟩ gap
  exact fun k ki kj => (equal_distance chart k i).trans (near k ki kj)
end RotaSeries.P04.Mobile
