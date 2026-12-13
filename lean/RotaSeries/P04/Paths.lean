module
public import RotaSeries.P04.Match
public import RotaSeries.Common.Bipartite

/-!
# Balanced initial columns and alternating paths

Pair the edges of two columns by colour, matching equal colours first.
From a left edge take its colour mate in the right column, then continue
to the left edge of the same direction whenever there is one. The
unmatched directions are precisely the sources and sinks. Following
the artificial pairs between unmatched colours joins the odd paths.
-/

@[expose] public section
namespace RotaSeries.P04
open Finset RotaSeries.Common
open scoped Classical
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E X Y : Finset α} {col : α → Fin m} {v : α → β}

theorem initial_bimatching (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (hr : r ≤ m) (hv : ∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i)))) :
    ∃ C, Layout E col r C ∧ ∀ i, Set.InjOn v (C i : Set α) := by
  by_cases hm : 0 < m
  case neg =>
    have hi (i : Fin m) : False := hm ((Nat.zero_le _).trans_lt i.isLt)
    have he : E = ∅ := eq_empty_of_forall_notMem (fun x _ => hi (col x))
    exact ⟨fun _ => ∅,⟨fun i => (hi i).elim,fun i => (hi i).elim,
      fun {i j} _ => (hi i).elim,by ext; simp [he]⟩,fun i => (hi i).elim⟩
  let G : FinBipartite (Fin m) β α := ⟨col,v⟩
  have hdeg (b : β) : G.degR E b ≤ m := by
    let S := E.filter (fun x => v x = b)
    have hinj : Set.InjOn col (S : Set α) := by
      intro x hx y hy he
      obtain ⟨hxE,hxv⟩ := mem_filter.mp hx
      obtain ⟨hyE,hyv⟩ := mem_filter.mp hy
      exact hv (col y) (mem_filter.mpr ⟨hxE,he⟩)
        (mem_filter.mpr ⟨hyE,rfl⟩) (hxv.trans hyv.symm)
    change S.card ≤ m
    rw [← card_image_of_injOn hinj]
    simpa using card_le_univ (S.image col)
  obtain ⟨g,hg,hbal⟩ := G.equitable_bipartite_edge_coloring hm E
    (fun i => (hc i).le.trans hr) hdeg
  let C := fun i => E.filter (fun x => g x = i)
  have hsum (f : α → Fin m) :
      (∑ i : Fin m, (E.filter (fun x => f x = i)).card) = E.card := by
    simpa using sum_fiberwise_of_maps_to (s:=E) (t:=univ) (g:=f)
      (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  have ht : (∑ i, (C i).card) = ∑ _ : Fin m, r := by
    apply (hsum g).trans
    rw [← hsum col]
    exact sum_congr rfl fun i _ => hc i
  have hs (i : Fin m) : (C i).card = r := by
    rcases lt_trichotomy (C i).card r with h|h|h
    · have hl (j : Fin m) : (C j).card ≤ r := (hbal j i).trans h
      exact False.elim (ht.not_lt (sum_lt_sum (fun j _ => hl j) ⟨i,mem_univ _,h⟩))
    · exact h
    · have hl (j : Fin m) : r ≤ (C j).card := by
        have he : (C i).card ≤ (C j).card + 1 := hbal i j
        omega
      exact False.elim (ht.symm.not_lt (sum_lt_sum (fun j _ => hl j) ⟨i,mem_univ _,h⟩))
  refine ⟨C,⟨hs,?_,?_,?_⟩,?_⟩
  · intro i x hx y hy he
    obtain ⟨hxE,hxg⟩ := mem_filter.mp hx
    obtain ⟨hyE,hyg⟩ := mem_filter.mp hy
    by_contra hn
    exact (hg x hxE y hyE hn).1 he (hxg.trans hyg.symm)
  · intro i j hij
    exact disjoint_left.mpr (fun _ hx hy =>
      hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  · ext x
    simp [C]
  · intro i x hx y hy he
    obtain ⟨hxE,hxg⟩ := mem_filter.mp hx
    obtain ⟨hyE,hyg⟩ := mem_filter.mp hy
    by_contra hn
    exact (hg x hxE y hyE hn).2 he (hxg.trans hyg.symm)

/-- Occurrences in X whose direction is absent from Y. -/
def exclusive (v : α → β) (X Y : Finset α) : Finset α :=
  X.filter (fun x => v x ∉ Y.image v)

@[simp] lemma mem_exclusive {x : α} :
    x ∈ exclusive v X Y ↔ x ∈ X ∧ v x ∉ Y.image v := mem_filter

lemma exclusive_image (v : α → β) (X Y : Finset α) :
    (exclusive v X Y).image v = X.image v \ Y.image v := by
  ext b
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hb⟩ := mem_exclusive.mp hx
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ hx,hb⟩
  · intro h
    obtain ⟨hb,hn⟩ := mem_sdiff.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem _ (mem_exclusive.mpr ⟨hx,hn⟩)

lemma exclusive_size (hx : X.card = r) (hy : Y.card = r)
    (vx : Set.InjOn v (X : Set α)) (vy : Set.InjOn v (Y : Set α)) :
    (exclusive v X Y).card = (exclusive v Y X).card := by
  have h1 : exclusive v X Y ⊆ X := filter_subset _ _
  have h2 : exclusive v Y X ⊆ Y := filter_subset _ _
  rw [← card_image_of_injOn (vx.mono (coe_subset.mpr h1)),
    ← card_image_of_injOn (vy.mono (coe_subset.mpr h2)),
    exclusive_image,exclusive_image,card_sdiff,card_sdiff,inter_comm,
    card_image_of_injOn vx,card_image_of_injOn vy,hx,hy]

namespace Alt

structure Pairing (col : α → Fin m) (v : α → β) (X Y : Finset α) (f : α → α) : Prop where
  image : X.image f = Y
  inj : Set.InjOn f (X : Set α)
  vx : Set.InjOn v (X : Set α)
  vy : Set.InjOn v (Y : Set α)
  colours : ∀ x ∈ X, Allowed col X Y x (f x)

lemma pairing_exists (hx : X.card = r) (hy : Y.card = r)
    (cx : Set.InjOn col (X : Set α)) (cy : Set.InjOn col (Y : Set α))
    (vx : Set.InjOn v (X : Set α)) (vy : Set.InjOn v (Y : Set α)) :
    ∃ f, Pairing col v X Y f := by
  obtain ⟨I,hI,f,hi,hf,hc⟩ := match_pairs hx hy cx cy (Subset.refl _) (Subset.refl _)
  have he : I = X := eq_of_subset_of_card_le hI (by omega)
  subst I
  have him : X.image f = Y := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun x hx' => (hf x hx').1))
    (by rw [card_image_of_injOn hi,hx,hy])
  exact ⟨f,him,hi,vx,vy,fun x hx' => (hf x hx').2⟩


variable {f : α → α} {a b x y : α}

def Step (X : Finset α) (v : α → β) (f : α → α) (x y : α) : Prop :=
  x ∈ X ∧ y ∈ X ∧ v (f x) = v y

abbrev Reach (X : Finset α) (v : α → β) (f : α → α) :=
  Relation.ReflTransGen (Step X v f)

lemma Pairing.maps (p : Pairing col v X Y f) (hx : x ∈ X) : f x ∈ Y :=
  p.image ▸ mem_image_of_mem _ hx

lemma Pairing.no_prev (p : Pairing col v X Y f)
    (ha : a ∈ exclusive v X Y) (h : Step X v f x a) : False :=
  (mem_exclusive.mp ha).2 (mem_image.mpr ⟨f x,p.maps h.1,h.2.2⟩)

lemma Pairing.prev (p : Pairing col v X Y f)
    (ha : a ∈ exclusive v X Y) (h : Reach X v f a y)
    (he : Step X v f x y) : Reach X v f a x := by
  rcases h.cases_tail with rfl | ⟨z,hz,he'⟩
  · exact False.elim (p.no_prev ha he)
  · have hxz : x = z := p.inj he.1 he'.1
      (p.vy (p.maps he.1) (p.maps he'.1) (he.2.2.trans he'.2.2.symm))
    exact hxz.symm ▸ hz

lemma Pairing.unique_start (p : Pairing col v X Y f)
    (ha : a ∈ exclusive v X Y) (hb : b ∈ exclusive v X Y)
    (h : Reach X v f a y) (h' : Reach X v f b y) : a = b := by
  induction h with
  | refl =>
    rcases h'.cases_tail with he | ⟨_,_,he⟩
    · exact he
    · exact False.elim (p.no_prev ha he)
  | tail _ he ih => exact ih (p.prev hb h' he)

lemma Pairing.terminal (p : Pairing col v X Y f) (ha : a ∈ exclusive v X Y) :
    ∃ x ∈ X, Reach X v f a x ∧ f x ∈ exclusive v Y X := by
  let R := X.filter (Reach X v f a)
  have haR : a ∈ R := mem_filter.mpr ⟨(mem_exclusive.mp ha).1,.refl⟩
  by_contra hn
  have hsub : (R.image f).image v ⊆ (R.erase a).image v := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hxX,hr⟩ := mem_filter.mp hx
    have h : v (f x) ∈ X.image v := by
      by_contra he
      exact hn ⟨x,hxX,hr,mem_exclusive.mpr ⟨p.maps hxX,he⟩⟩
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    have hstep : Step X v f x z := ⟨hxX,hz,he.symm⟩
    have hne : z ≠ a := fun h => p.no_prev ha (h ▸ hstep)
    exact mem_image.mpr ⟨z,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hz,hr.tail hstep⟩⟩,he⟩
  have hs : R ⊆ X := filter_subset _ _
  have hi : R.image f ⊆ Y := by rw [← p.image]; exact image_mono f hs
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injOn (p.vy.mono (coe_subset.mpr hi)),
    card_image_of_injOn (p.inj.mono (coe_subset.mpr hs))] at hle
  exact (card_erase_lt_of_mem haR).not_ge hle

lemma Pairing.endpoints (p : Pairing col v X Y f) :
    ∃ e : ↥(exclusive v X Y) ≃ ↥(exclusive v Y X),
      ∀ a, ∃ x ∈ X, Reach X v f a.val x ∧ f x = (e a).val := by
  choose z hz hr he using fun a : ↥(exclusive v X Y) => p.terminal a.property
  let g (a : ↥(exclusive v X Y)) : ↥(exclusive v Y X) := ⟨f (z a),he a⟩
  have hi : Function.Injective g := by
    intro a b h
    have h' : z a = z b := p.inj (hz a) (hz b) (congrArg Subtype.val h)
    exact Subtype.ext (p.unique_start a.property b.property (hr a) (h'.symm ▸ hr b))
  have hsize : X.card = Y.card := by
    rw [← p.image,card_image_of_injOn p.inj]
  have hc : Fintype.card ↥(exclusive v X Y) = Fintype.card ↥(exclusive v Y X) := by
    rw [Fintype.card_coe,Fintype.card_coe,exclusive_size hsize rfl p.vx p.vy]
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩
  exact ⟨Equiv.ofBijective g hb,fun a => ⟨z a,hz a,hr a,rfl⟩⟩

end Alt
end RotaSeries.P04
