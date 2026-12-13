module
public import RotaSeries.P04.Involutions
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-! A one-position change forces the partner permutation to be a
reflection. Only sets of one and three switches are needed. -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

def partnerSet (T : Finset β) (x h : ι → β) (S : Finset ι) :=
  T ∪ (univ \ S).image x ∪ S.image h

structure PartnerData (T : Finset β) (x h : ι → β) : Prop where
  fresh : ∀ a, x a ∉ T
  gap : ∀ a b, x a ≠ h b
  inj : Function.Injective x

variable {T : Finset β} {x y h : ι → β} {π : Equiv.Perm ι} {i : ι}

lemma PartnerData.in_set (d : PartnerData T x h) {S : Finset ι} {j : ι} :
    x j ∈ partnerSet T x h S ↔ j ∉ S := by
  simp only [partnerSet,mem_union,d.fresh,mem_image,mem_sdiff,mem_univ,true_and,false_or]
  constructor
  · rintro (⟨k,hk,e⟩|⟨k,_,e⟩)
    · exact (d.inj e) ▸ hk
    exact False.elim (d.gap j k e.symm)
  intro e
  exact Or.inl ⟨_,e,rfl⟩

set_option maxHeartbeats 1200000 in
theorem partner_reflection {bad : Finset β → Prop}
    (distinct : ∀ X Y, bad X → bad Y → (X \ Y).card ≠ 1)
    (dx : PartnerData T x h) (dy : PartnerData T y h)
    (hg : ∀ j, h j ∉ T) (hi : Function.Injective h)
    (changed : x i ≠ y i) (same : ∀ j, j ≠ i → x j = y j)
    (old : ∀ S : Finset ι, S.card % 2 = 1 → bad (partnerSet T x h S))
    (new : ∀ S : Finset ι, S.card % 2 = 1 → bad (partnerSet T y (h ∘ π) S)) :
    ReflectsAt π i := by
  classical
  have no {S R : Finset ι} (os : S.card % 2 = 1) (nr : R.card % 2 = 1) {z : β}
      (inS : z ∈ partnerSet T x h S) (outR : z ∉ partnerSet T y (h ∘ π) R)
      (rest : ∀ w ∈ partnerSet T x h S, w ≠ z → w ∈ partnerSet T y (h ∘ π) R) :
      False := by
    refine distinct _ _ (old S os) (new R nr) (card_eq_one.mpr ⟨z,?_⟩)
    ext w
    simp only [mem_sdiff,mem_singleton]
    exact ⟨fun p => Classical.byContradiction fun e => p.2 (rest _ p.1 e),fun e => e.symm ▸ And.intro inS outR⟩
  have fix : π i = i := by
    by_contra ne
    apply no (S:={i}) (R:={i}) (by simp) (by simp) (z:=h i)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_singleton_self _))
    · simp only [partnerSet,mem_union,hg,mem_image,mem_sdiff,mem_univ,Function.comp_apply]
      rintro ((_ | ⟨a,_,e⟩)|⟨j,hj,e⟩)
      · contradiction
      · exact dy.gap a i e
      exact ne (by simpa [mem_singleton.mp hj] using hi e)
    intro w hw we
    rcases mem_union.mp hw with p|p
    · rcases mem_union.mp p with u|u
      · exact mem_union_left _ (mem_union_left _ u)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp u
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨j,hj,(same _ (fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e))).symm⟩))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp p
    exact False.elim (we (congrArg h (mem_singleton.mp hj)))
  have uniq (j : ι) (e : π j = j) : j = i := by
    by_contra ji
    apply no (S:={j}) (R:={j}) (by simp) (by simp) (z:=x i)
    · exact dx.in_set.mpr (by simp [Ne.symm ji])
    · intro u
      rcases mem_union.mp u with p|p
      · rcases mem_union.mp p with t|t
        · exact dx.fresh _ t
        obtain ⟨a,_,z⟩ := mem_image.mp t
        by_cases ai : a = i
        · exact changed (by rw [ai] at z;exact z.symm)
        exact ai (dx.inj ((same _ ai).trans z))
      obtain ⟨a,_,z⟩ := mem_image.mp p
      exact dx.gap _ _ z.symm
    intro w hw we
    rcases mem_union.mp hw with p|p
    · rcases mem_union.mp p with u|u
      · exact mem_union_left _ (mem_union_left _ u)
      obtain ⟨a,ha,rfl⟩ := mem_image.mp u
      have ai : a ≠ i := fun t => we (congrArg x t)
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,ha,(same _ ai).symm⟩))
    obtain ⟨a,ha,rfl⟩ := mem_image.mp p
    exact mem_union_right _ (mem_image.mpr ⟨a,ha,by simp [mem_singleton.mp ha,e]⟩)
  refine ⟨?_,fun j => ⟨uniq j,fun e => e.symm ▸ fix⟩⟩
  intro j
  by_cases ji : j=i
  · rw [ji,fix,fix]
  have pj : π j ≠ j := fun h => ji (uniq _ h)
  have pi : π j ≠ i := fun h => ji (π.injective (h.trans fix.symm))
  have pp : π (π j) ≠ π j := π.injective.ne pj
  have ppi : π (π j) ≠ i := fun h => pi (π.injective (h.trans fix.symm))
  by_contra ne
  let R := ({i,j,π j} : Finset ι)
  let S := ({i,π j,π (π j)} : Finset ι)
  have hr : R.card = 3 := by simp [R,Ne.symm ji,pi.symm,pj.symm]
  have hs : S.card = 3 := by simp [S,pi.symm,ppi.symm,pp.symm]
  apply no (S:=S) (R:=R) (by rw [hs]) (by rw [hr]) (z:=x j)
  · exact dx.in_set.mpr (by simp [S,ji,pj.symm,Ne.symm ne])
  · intro u
    rcases mem_union.mp u with p|p
    · rcases mem_union.mp p with t|t
      · exact dx.fresh _ t
      obtain ⟨a,ha,z⟩ := mem_image.mp t
      have eq := dy.inj (z.trans (same _ ji))
      exact (mem_sdiff.mp ha).2 (by simp [R,eq])
    obtain ⟨a,_,z⟩ := mem_image.mp p
    exact dx.gap _ _ z.symm
  intro w hw we
  rcases mem_union.mp hw with p|p
  · rcases mem_union.mp p with u|u
    · exact mem_union_left _ (mem_union_left _ u)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp u
    have ai : a ≠ i := fun eq => (mem_sdiff.mp ha).2 (by simp [S,eq])
    have aj : a ≠ j := fun eq => we (congrArg x eq)
    have ap : a ≠ π j := fun eq => (mem_sdiff.mp ha).2 (by simp [S,eq])
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨a,by simp [R,ai,aj,ap],(same _ ai).symm⟩))
  obtain ⟨a,ha,rfl⟩ := mem_image.mp p
  apply mem_union_right
  have hh : S = R.image π := by simp [S,R,fix]
  rw [hh] at ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨t,ht,rfl⟩
end RotaSeries.P04
