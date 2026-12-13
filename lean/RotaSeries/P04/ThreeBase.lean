module

public import RotaSeries.P04.Triple
public import RotaSeries.P04.Incidence
public import RotaSeries.P04.SparseSplit
public import RotaSeries.P04.PairOps

/-! Direct switches of labelled occurrences and their projections to supports. -/

@[expose] public section

namespace RotaSeries.P04.ThreeColumns

open Finset
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β}
    {X D : Fin m → Finset α} {Y Z : Fin m → Finset β}
    {i j k : Fin m} {a b : α} {x y : β}

structure Realizes (E : Finset α) (col : α → Fin m) (v : α → β) (r : ℕ)
    (X : Fin m → Finset α) (Y : Fin m → Finset β) : Prop where
  lay : Layout E col r X
  inj : ∀ i, Set.InjOn v (X i : Set α)
  supp : ∀ i, (X i).image v = Y i

noncomputable def ink (X : Fin m → Finset α) (col : α → Fin m) (v : α → β)
    (i : Fin m) (x : β) :=
  if h : ∃ a ∈ X i, v a = x then col h.choose else i

def Can (X : Fin m → Finset α) (col : α → Fin m) (v : α → β)
    (i j : Fin m) (x y : β) :=
  ink X col v i x = ink X col v j y ∨
    (ink X col v i x ∉ (X j).image col ∧ ink X col v j y ∉ (X i).image col)

lemma realize (h : (directions E col v r).legal Y) :
    ∃ X, Realizes E col v r X Y := by
  obtain ⟨X,l,hv,rfl⟩ := h
  exact ⟨X,l,hv,fun _ => rfl⟩

namespace Realizes

variable (p : Realizes E col v r X Y)
include p

lemma legal : (directions E col v r).legal Y :=
  ⟨X,p.lay,p.inj,funext (fun i => (p.supp i).symm)⟩

lemma ink_eq (ha : a ∈ X i) : ink X col v i (v a) = col a := by
  have h : ∃ b ∈ X i, v b = v a := ⟨a,ha,rfl⟩
  rw [ink,dite_eq_left h]
  exact congrArg col (p.inj i h.choose_spec.1 ha h.choose_spec.2)

lemma mem (ha : a ∈ X i) : v a ∈ Y i := by
  rw [← p.supp]
  exact mem_image_of_mem _ ha

lemma carrier (hx : x ∈ Y i) :
    ∃ a ∈ X i, v a = x ∧ col a = ink X col v i x := by
  rw [← p.supp] at hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact ⟨a,ha,rfl,(p.ink_eq ha).symm⟩

lemma colour_inj (ha : x ∈ Y i) (hb : y ∈ Y i) (he : ink X col v i x = ink X col v i y) :
    x = y := by
  obtain ⟨a,h₁,rfl,c₁⟩ := p.carrier ha
  obtain ⟨b,h₂,rfl,c₂⟩ := p.carrier hb
  exact congrArg v (p.lay.rainbow i h₁ h₂ (c₁.trans (he.trans c₂.symm)))

lemma different (simple : ∀ c, Set.InjOn v (↑(E.filter (fun x => col x = c))))
    (hij : i ≠ j) (hi : x ∈ Y i) (hj : x ∈ Y j) :
    ink X col v i x ≠ ink X col v j x := by
  obtain ⟨a,ha,rfl,ca⟩ := p.carrier hi
  obtain ⟨b,hb,he,cb⟩ := p.carrier hj
  intro eq
  have e : b = a := simple (col a)
    (mem_filter.mpr ⟨p.lay.inside j hb,cb.trans (eq.symm.trans ca.symm)⟩)
    (mem_filter.mpr ⟨p.lay.inside i ha,rfl⟩) he
  exact disjoint_left.mp (p.lay.disj hij) ha (e ▸ hb)

lemma project (ha : a ∈ X i) (hb : v b ∉ Y i) :
    Set.InjOn v ((sw (X i) a b : Finset α) : Set α) ∧
    (sw (X i) a b).image v = sw (Y i) (v a) (v b) := by
  constructor
  · intro z hz t ht h
    rcases mem_insert.mp hz with rfl|hz₁ <;> rcases mem_insert.mp ht with rfl|ht₁
    · rfl
    · exact (hb (h.symm ▸ p.mem (mem_erase.mp ht₁).2)).elim
    · exact (hb (h ▸ p.mem (mem_erase.mp hz₁).2)).elim
    · exact p.inj i (mem_erase.mp hz₁).2 (mem_erase.mp ht₁).2 h
  · have he : ((X i).erase a).image v = (Y i).erase (v a) := by
      ext z
      constructor
      · intro h
        obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨hn,ht⟩ := mem_erase.mp ht
        exact mem_erase.mpr ⟨fun e => hn (p.inj i ht ha e),p.mem ht⟩
      · intro h
        obtain ⟨hn,hz⟩ := mem_erase.mp h
        obtain ⟨t,ht,rfl,_⟩ := p.carrier hz
        exact mem_image.mpr ⟨t,mem_erase.mpr ⟨fun e => hn (congrArg v e),ht⟩,rfl⟩
    rw [sw,sw,image_insert,he]

lemma move (hij : i ≠ j) (ha : a ∈ X i) (hb : b ∈ X j)
    (na : v a ∉ Y j) (nb : v b ∉ Y i) (h : Allowed col (X i) (X j) a b) :
    ∃ D Z, Realizes E col v r D Z ∧ D i = sw (X i) a b ∧ D j = sw (X j) b a ∧
      (∀ k, k ≠ i → k ≠ j → D k = X k) ∧ Z i = sw (Y i) (v a) (v b) ∧
      Z j = sw (Y j) (v b) (v a) ∧ ∀ k, k ≠ i → k ≠ j → Z k = Y k := by
  obtain ⟨D,l,di,dj,dk⟩ := p.lay.move hij ha hb h
  refine ⟨D,fun k => (D k).image v,⟨l,?_,fun _ => rfl⟩,di,dj,dk,?_,?_,?_⟩
  · intro k
    by_cases hi : k = i
    · rw [hi,di]; exact (p.project ha nb).1
    by_cases hj : k = j
    · rw [hj,dj]; exact (p.project hb na).1
    rw [dk k hi hj]
    exact p.inj k
  · dsimp only; rw [di]; exact (p.project ha nb).2
  · dsimp only; rw [dj]; exact (p.project hb na).2
  · intro k hi hj
    dsimp only; rw [dk k hi hj,p.supp]

lemma direct (hij : i ≠ j) (ha : x ∈ Y i \ Y j) (hb : y ∈ Y j \ Y i)
    (h : Can X col v i j x y) :
    ∃ Z, (directions E col v r).legal Z ∧
      (∀ k, k ≠ i → k ≠ j → Z k = Y k) ∧
      Z i = sw (Y i) x y ∧ Z j = sw (Y j) y x := by
  obtain ⟨a,ha',rfl,hca⟩ := p.carrier (mem_sdiff.mp ha).1
  obtain ⟨b,hb',rfl,hcb⟩ := p.carrier (mem_sdiff.mp hb).1
  have ok : Allowed col (X i) (X j) a b := by
    unfold Allowed
    rw [hca,hcb]
    exact h
  obtain ⟨_,Z,q,_,_,_,di,dj,dk⟩ := p.move hij ha' hb'
    (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 ok
  exact ⟨Z,q.legal,dk,di,dj⟩

end Realizes

variable {F : Switching β m r} {good : Finset β → Prop} {U S : Finset β}

lemma insert_neighbour (ctx : SparseContext F U good)
    {z : β} (hs : S ⊆ U) (sz : S.card = r) (hx : x ∈ S)
    (ny : y ∉ S) (nz : z ∉ S) (hy : y ∈ U) (hz : z ∈ U)
    (ne : y ≠ z) (bad : ¬ good (sw S x y)) : good (sw S x z) := by
  have h : sw S x z = sw (sw S x y) y z := by
    simp [sw,erase_insert (show y ∉ S.erase x by simp [ny])]
  refine ctx.nonadj (sw S x y) (insert_subset hy (erase_subset _ _ |>.trans hs))
    (sw S x z) (insert_subset hz (erase_subset _ _ |>.trans hs))
    (by rw [Cuts.sw_size hx ny,sz]) (by rw [Cuts.sw_size hx nz,sz]) ?_ bad
  rw [h]
  exact SparseContext.sw_dist (mem_insert_self _ _) (by simp [sw,nz,ne.symm])

lemma erase_neighbour (ctx : SparseContext F U good)
    {z : β} (hs : S ⊆ U) (sz : S.card = r) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ U) (nz : z ∉ S) (ne : x ≠ y)
    (bad : ¬ good (sw S x z)) : good (sw S y z) := by
  have h : sw S y z = sw (sw S x z) y x := by
    ext a
    simp only [sw,mem_insert,mem_erase]
    grind
  refine ctx.nonadj (sw S x z) (insert_subset hz ((erase_subset _ _).trans hs))
    (sw S y z) (insert_subset hz ((erase_subset _ _).trans hs))
    (by rw [Cuts.sw_size hx nz,sz]) (by rw [Cuts.sw_size hy nz,sz]) ?_ bad
  rw [h]
  exact SparseContext.sw_dist (mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩))
    (by simp [sw,show x ≠ z from fun h => nz (h ▸ hx)])

end RotaSeries.P04.ThreeColumns
