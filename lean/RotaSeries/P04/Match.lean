module
public import RotaSeries.P04.Basic

/-! # Permissible exchanges between two rainbow columns -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {m r : ℕ} {col : α → Fin m} {X Y : Finset α}

/-- An exchange may use a common colour or two colours exclusive
to the respective columns. -/
def Allowed (col : α → Fin m) (X Y : Finset α) (a b : α) : Prop :=
  col a = col b ∨ (col a ∉ Y.image col ∧ col b ∉ X.image col)

omit [DecidableEq α] in
lemma Allowed.symm {a b : α} (h : Allowed col X Y a b) : Allowed col Y X b a :=
  h.elim (fun e => Or.inl e.symm) (fun h => Or.inr h.symm)

/-- Fix the common colours and pair the remaining colours bijectively. -/
private lemma match_colours {U V : Finset (Fin m)} (hc : U.card = V.card) :
    ∃ f : Fin m → Fin m, Set.InjOn f ↑U ∧ ∀ i ∈ U,
      f i ∈ V ∧ (i = f i ∨ (i ∉ V ∧ f i ∉ U)) := by
  have e : (U \ V).card = (V \ U).card := by
    rw [card_sdiff,card_sdiff,inter_comm,hc]
  let t := Fintype.equivOfCardEq (show Fintype.card ↥(U \ V) = Fintype.card ↥(V \ U)
    by rw [Fintype.card_coe,Fintype.card_coe,e])
  let f (i : Fin m) := if h : i ∈ U \ V then (t ⟨i,h⟩).val else i
  have ht (i : Fin m) (h : i ∈ U \ V) : f i ∈ V ∧ f i ∉ U := by
    dsimp [f];rw [dite_eq_left h]
    exact mem_sdiff.mp (t ⟨i,h⟩).property
  have hf (i : Fin m) (h : i ∈ U) (h' : i ∉ U \ V) : f i = i ∧ i ∈ V := by
    have hn : i ∈ V := Classical.byContradiction fun hv => h' (mem_sdiff.mpr ⟨h,hv⟩)
    exact ⟨by dsimp [f];rw [dite_eq_right h'],hn⟩
  refine ⟨f,?_,fun i hi => ?_⟩
  · intro i hi j hj he
    by_cases a : i ∈ U \ V
    · by_cases b : j ∈ U \ V
      · dsimp [f] at he
        rw [dite_eq_left a,dite_eq_left b] at he
        exact congrArg Subtype.val (t.injective (Subtype.ext he))
      · exact False.elim ((ht i a).2 (by rw [he,(hf j hj b).1];exact hj))
    · by_cases b : j ∈ U \ V
      · exact False.elim ((ht j b).2 (by rw [← he,(hf i hi a).1];exact hi))
      · exact (hf i hi a).1.symm.trans (he.trans (hf j hj b).1)
  · by_cases a : i ∈ U \ V
    · exact ⟨(ht i a).1,Or.inr ⟨(mem_sdiff.mp a).2,(ht i a).2⟩⟩
    · rw [(hf i hi a).1]; exact ⟨(hf i hi a).2, Or.inl rfl⟩

/-- At least |U|+|V|-r disjoint allowed pairs join U to V. -/
theorem match_pairs (hx : X.card = r) (hy : Y.card = r)
    (ix : Set.InjOn col (X : Set α)) (iy : Set.InjOn col (Y : Set α))
    {U V : Finset α} (hu : U ⊆ X) (hv : V ⊆ Y) :
    ∃ I ⊆ U, ∃ f : α → α, Set.InjOn f (I : Set α) ∧
      (∀ i ∈ I, f i ∈ V ∧ Allowed col X Y i (f i)) ∧
      U.card + V.card ≤ r + I.card := by
  obtain ⟨g,hg,h⟩ := match_colours (U := X.image col) (V := Y.image col)
    (by rw [card_image_of_injOn ix,card_image_of_injOn iy,hx,hy])
  have he (x : α) (h' : x ∈ X) : ∃ y ∈ Y, col y = g (col x) :=
    mem_image.mp (h _ (mem_image_of_mem col h')).1
  let f (x : α) := if h' : x ∈ X then (he x h').choose else x
  have hf (x : α) (h' : x ∈ X) : f x ∈ Y ∧ col (f x) = g (col x) := by
    dsimp [f]; rw [dite_eq_left h'];exact (he x h').choose_spec
  have hinj : Set.InjOn f (X : Set α) := by
    intro x a y b eq
    exact ix a b (hg (mem_image_of_mem col a) (mem_image_of_mem col b)
      ((hf x a).2.symm.trans ((congrArg col eq).trans (hf y b).2)))
  let I := U.filter (fun x => f x ∈ V)
  have hi : I ⊆ U := filter_subset _ _
  refine ⟨I,hi,f,hinj.mono (coe_subset.mpr (hi.trans hu)),fun x h' => ?_,?_⟩
  · refine ⟨(mem_filter.mp h').2,?_⟩
    unfold Allowed
    rw [(hf x (hu (hi h'))).2]
    exact (h _ (mem_image_of_mem col (hu (hi h')))).2
  · have sub : (U \ I).image f ⊆ Y \ V := by
      refine image_subset_iff.mpr ?_
      intro x h'
      obtain ⟨hx',hn⟩ := mem_sdiff.mp h'
      exact mem_sdiff.mpr ⟨(hf x (hu hx')).1,fun ha => hn (mem_filter.mpr ⟨hx',ha⟩)⟩
    have hc := card_le_card sub
    rw [card_image_of_injOn (hinj.mono (coe_subset.mpr (sdiff_subset.trans hu))),
        card_sdiff_of_subset hi,card_sdiff_of_subset hv,hy] at hc
    have := card_le_card hv
    omega
end RotaSeries.P04
