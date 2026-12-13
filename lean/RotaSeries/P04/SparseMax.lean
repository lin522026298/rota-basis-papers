module
public import RotaSeries.P04.SparseSplit
public import RotaSeries.P04.PairOps

/-!
# A pair attaining the largest distance

Maximality ranges over all legal layouts with a sole bad column.
The input bases force some distance to exceed one. Parity then
forces the largest distance to be at least three.
-/

@[expose] public section
namespace RotaSeries.P04
open Finset
open scoped Classical
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] {m r : ℕ}
    {X Y Z E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {B C D : Fin m → Finset α} {i j k : Fin m}

structure Peak (F : Switching α m r) (good : Finset α → Prop)
    (C : Fin m → Finset α) (i j : Fin m) : Prop where
  solo : OneBad F good C i
  far : 3 ≤ (C i \ C j).card
  largest : ∀ D a b, OneBad F good D a → (D a \ D b).card ≤ (C i \ C j).card

lemma Peak.ne (p : Peak F good C i j) : i ≠ j := by
  rintro rfl
  have h := p.far
  simp at h

lemma SparseContext.exists_peak (ctx : SparseContext F E good)
    (balanced : Balanced F E B)
    (hsize : ∀ j, (B j).card = r) (hrow : ∀ j, good (B j))
    (init : ∃ C i, OneBad F good C i) :
    ∃ C i j, Peak F good C i j := by
  let pr (n : ℕ) := ∃ C i j, OneBad F good C i ∧ n + (C i \ C j).card = r
  have hn : ∃ n, pr n := by
    obtain ⟨C,i,h⟩ := init
    exact ⟨r,C,i,i,h,by simp⟩
  obtain ⟨C,i,j,l,he⟩ := Nat.find_spec hn
  have largest (D : Fin m → Finset α) (a b : Fin m) (ld : OneBad F good D a) :
      (D a \ D b).card ≤ (C i \ C j).card := by
    have hle : (D a \ D b).card ≤ r := (card_le_card sdiff_subset).trans (F.size ld.ok a).le
    have hf := Nat.find_min' hn (m:=r - (D a \ D b).card)
      ⟨D,a,b,ld,by omega⟩
    omega
  have htwo : 2 ≤ (C i \ C j).card := by
    by_contra hn'
    have hlt (a : Fin m) : (B a ∩ C i).card < r := by
      by_contra! h
      have hsub : B a ⊆ C i :=
        inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left ((hsize a).le.trans h))
      have heq := eq_of_subset_of_card_le hsub ((F.size l.ok i).trans (hsize a).symm).le
      exact l.bad (heq ▸ hrow a)
    have hl (a : Fin m) : (B a ∩ C i).card ≤ (C a ∩ C i).card := by
      have h := largest C i a l
      have hh := card_sdiff_add_card_inter (C i) (C a)
      rw [inter_comm,F.size l.ok] at hh
      have hb := hlt a
      omega
    have hsum : ∑ a, (B a ∩ C i).card < ∑ a, (C a ∩ C i).card := by
      apply sum_lt_sum (fun a _ => hl a)
      exact ⟨i,mem_univ _,by rw [inter_self,F.size l.ok];exact hlt _⟩
    exact (balanced.count l.ok (C i)).symm.not_lt hsum
  have hij : i ≠ j := by rintro rfl;simp at htwo
  have ho := ctx.odd l hij
  exact ⟨C,i,j,l,by omega,largest⟩

namespace Peak

def zeros (X Y Z : Finset α) : Finset ↥(X \ Y) :=
  univ.filter fun x => x.val ∈ Z

def word (X Y Z : Finset α) : Finset ↥(X \ Y) :=
  univ \ zeros X Y Z

def active (X Y : Finset α) := (X \ Y) ∪ (Y \ X)

def missing (X Y Z : Finset α) := (X ∩ Y) \ Z

def extra (X Y Z : Finset α) := Z \ (X ∪ Y)

def splits (Z : Finset α) (e : ↥(X \ Y) ≃ ↥(Y \ X)) :=
  ∀ x : ↥(X \ Y), x.val ∈ Z ↔ (e x).val ∉ Z

lemma split (p : Peak F good C i j) (ctx : SparseContext F E good)
    {e : ↥(C i \ C j) ≃ ↥(C j \ C i)} (he : Coupled F C i j e) (k : Fin m) :
    splits (C k) e := by
  by_cases hki : k = i
  · subst k
    exact fun x => iff_of_true (mem_sdiff.mp x.property).1 (mem_sdiff.mp (e x).property).2
  by_cases hkj : k = j
  · subst k
    exact fun x => iff_of_false (mem_sdiff.mp x.property).2
      (not_not.mpr (mem_sdiff.mp (e x).property).1)
  exact ctx.splitall p.solo p.ne hki hkj p.far e he.one

lemma zeros_count (X Y Z : Finset α) :
    (zeros X Y Z).card = ((X \ Y) ∩ Z).card := by
  have h : (zeros X Y Z).image Subtype.val = (X \ Y) ∩ Z := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · intro hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨⟨x,ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  rw [← h,card_image_of_injective _ Subtype.val_injective]

lemma distance_count (X Y Z : Finset α) :
    (X \ Z).card = (missing X Y Z).card + (word X Y Z).card := by
  have he : X \ Z = missing X Y Z ∪ ((X \ Y) \ Z) := by
    ext a
    simp only [missing,mem_sdiff,mem_inter,mem_union]
    tauto
  have hd : Disjoint (missing X Y Z) ((X \ Y) \ Z) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (mem_inter.mp (mem_sdiff.mp ha).1).2
  rw [he,card_union_of_disjoint hd,word,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_coe,zeros_count]
  have := card_sdiff_add_card_inter (X \ Y) Z
  omega

lemma split_count {e : ↥(X \ Y) ≃ ↥(Y \ X)} (hs : splits Z e) :
    (active X Y ∩ Z).card = (X \ Y).card := by
  have he : (word X Y Z).image (fun p => (e p).val) = (Y \ X) ∩ Z := by
    ext a
    constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      refine mem_inter.mpr ⟨(e p).property,?_⟩
      by_contra hn
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,(hs p).mpr hn⟩)
    · intro ha
      obtain ⟨hm,hz⟩ := mem_inter.mp ha
      obtain ⟨p,hp⟩ := e.surjective ⟨a,hm⟩
      refine mem_image.mpr ⟨p, mem_sdiff.mpr ⟨mem_univ _,?_⟩,congrArg Subtype.val hp⟩
      intro h
      exact (hs p).mp (mem_filter.mp h).2 (by rw [hp];exact hz)
  have hd : Disjoint ((X \ Y) ∩ Z) ((Y \ X) ∩ Z) :=
    disjoint_left.mpr (fun _ h k =>
      (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_sdiff.mp (mem_inter.mp k).1).1)
  rw [active,union_inter_distrib_right,card_union_of_disjoint hd,← he,
    card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)),← zeros_count,word,
    add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_coe]

lemma extra_count {e : ↥(X \ Y) ≃ ↥(Y \ X)} (hs : splits Z e) (hc : Z.card = X.card) :
    (extra X Y Z).card = (missing X Y Z).card := by
  have hu : X ∪ Y = (X ∩ Y) ∪ active X Y := by
    ext a
    simp only [active,mem_union,mem_inter,mem_sdiff]
    tauto
  have hd : Disjoint ((X ∩ Y) ∩ Z) (active X Y ∩ Z) := by
    apply disjoint_left.mpr
    intro a ha hb
    simp only [active,mem_inter,mem_sdiff,mem_union] at ha hb
    tauto
  have h1 := card_sdiff_add_card_inter Z (X ∪ Y)
  rw [inter_comm Z,hu,union_inter_distrib_right,card_union_of_disjoint hd,split_count hs] at h1
  have h2 := card_sdiff_add_card_inter (X ∩ Y) Z
  have h3 := card_sdiff_add_card_inter X Y
  rw [← hu] at h1
  unfold extra missing
  omega

end Peak
end RotaSeries.P04
