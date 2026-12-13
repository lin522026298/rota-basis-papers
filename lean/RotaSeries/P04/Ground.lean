module
public import RotaSeries.P04.Split

/-! # Disjoint input bases on an arbitrary finite split matroid

A component may contain unused elements. We keep the component itself
for the rank calculation and take its intersection with the input union
for the colouring. This avoids any need to identify the components of
a restriction.
-/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

open Matroid RotaSeries.Common.FinMatroid
variable {M : Matroid α} [M.Finite]

theorem split_coloured (hs : SplitStructure M) (hr : rank M ≤ m) (col : α → Fin m)
    (hb : ∀ i, M.IsBase ((E.filter (fun x => col x = i) : Finset α) : Set α)) :
    ∃ C, Layout E col (rank M) C ∧ ∀ j, M.IsBase (C j : Set α) := by
  classical
  have hE : (E : Set α) ⊆ M.E := fun x hx =>
    (hb (col x)).subset_ground (mem_filter.mpr ⟨hx,rfl⟩)
  by_cases hm : 0 < m
  case neg =>
    obtain ⟨C,hC⟩ := initial_layout E col hr (fun i => card_eq_rank_of_isBase (hb i))
    exact ⟨C,hC,fun i => False.elim (hm ((Nat.zero_le i.val).trans_lt i.isLt))⟩
  let z : Fin m := ⟨0,hm⟩
  obtain ⟨D,hd,⟨A,ha⟩,hu⟩ := hs
  have ds : IsSeparator M D := hd.elim (fun h => by rw [h,coe_empty];exact isSeparator_empty _)
    (fun h => components_isSeparator h)
  have project (B : Finset α) (s : IsSeparator M B) (i : Fin m) :
      (M ↾ (B : Set α)).IsBase (↑((E ∩ B).filter (fun x => col x = i)) : Set α) := by
    have u := (s.isBase_iff (hb i).subset_ground).mp (hb i)
    have e : E.filter (fun x => col x = i) ∩ B = (E ∩ B).filter (fun x => col x = i) := by
      ext x;simp only [mem_inter,mem_filter];tauto
    simpa only [← coe_inter,e] using u.1
  have count (B : Finset α) (s : IsSeparator M B) (i) :
      ((E ∩ B).filter (fun x => col x = i)).card = rk M B := by
    rw [card_eq_rank_of_isBase (project B s i),rank_restrict]
  have b : rk M D ≤ m := le_trans (rk_le_rank _) hr
  obtain ⟨C,hc,g⟩ := elementary_split A (count D ds)
    (fun i => (ha _ ((filter_subset _ _).trans inter_subset_right) (count D ds i)).mp
      (project D ds i))
    (initial_layout (E ∩ D) col b (count D ds))
  let J := (components M).erase D
  let U := J.image (fun T => E ∩ T)
  have sub : ∀ T ∈ J, T ∈ components M := fun T h => (mem_erase.mp h).2
  have dis : ∀ T ∈ J, Disjoint D T := by
    intro T ht
    rcases hd with e|d
    · simp [e]
    exact components_pairwiseDisjoint (M:=M) d (sub T ht) (mem_erase.mp ht).1.symm
  have dfs : Set.PairwiseDisjoint (U : Set (Finset α)) id := by
    intro W hw Z hz hne
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hz
    have neq : T ≠ V := fun e => hne (e ▸ rfl)
    exact (components_pairwiseDisjoint (M:=M) (sub T ht) (sub V hv) neq).mono
      inter_subset_right inter_subset_right
  have sep : ∀ W ∈ U, Disjoint (E ∩ D) W := by
    intro W hw
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw
    exact (dis T ht).mono inter_subset_right inter_subset_right
  have eq : E ∩ D ∪ U.biUnion id = E := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · exact (mem_inter.mp h).1
      obtain ⟨W,hw,hx'⟩ := mem_biUnion.mp h
      obtain ⟨T,_,rfl⟩ := mem_image.mp hw
      exact (mem_inter.mp hx').1
    intro hx
    by_cases xd : x ∈ D
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,xd⟩)
    have hx' : x ∈ (components M).biUnion id := by
      change x ∈ (↑((components M).biUnion id) : Set α)
      rw [components_biUnion_eq]
      exact hE hx
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx'
    have nt : T ≠ D := fun e => xd (e ▸ xt)
    exact mem_union_right _ (mem_biUnion.mpr ⟨E ∩ T,
      mem_image_of_mem (fun T => E ∩ T) (mem_erase.mpr ⟨nt,ht⟩),mem_inter.mpr ⟨hx,xt⟩⟩)
  let k := fun W : Finset α => (W.filter (fun x => col x = z)).card
  have cnt (W) (hw : W ∈ U) (i) : (W.filter (fun x => col x = i)).card = k W := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw
    have s := components_isSeparator (sub T ht)
    exact (count _ s i).trans (count _ s z).symm
  have sz : rk M D + ∑ W ∈ U, k W = rank M := by
    have ht := card_eq_rank_of_isBase (hb z)
    have d : Disjoint (E ∩ D) (U.biUnion id) := by
      refine disjoint_left.mpr ?_
      intro x hx h
      obtain ⟨W,hw,hx'⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (sep W hw) hx hx'
    have df : Set.PairwiseDisjoint (U : Set (Finset α))
        (fun W => (id W).filter (fun x => col x = z)) :=
      fun W hw Z hz hn => (dfs hw hz hn).mono (filter_subset _ _) (filter_subset _ _)
    have he : ((E ∩ D ∪ U.biUnion id).filter (fun x => col x = z)).card = rank M :=
      by rw [eq];exact ht
    rw [filter_union,card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _)),
      count D ds,filter_biUnion,card_biUnion df] at he
    exact he
  obtain ⟨F,hf,hf',hf''⟩ :=
    glue_layers (D:=U) (k:=k) hc (count _ ds) dfs sep cnt (sz.le.trans hr)
  rw [eq,sz] at hf
  refine ⟨F,hf,fun j => ?_⟩
  apply (isBase_iff_forall_component ((coe_subset.mpr (hf.inside j)).trans hE)).mpr
  intro T ht
  have fe : F j ∩ T = F j ∩ (E ∩ T) := by
    rw [← inter_assoc, inter_eq_left.mpr (hf.inside _)]
  rw [← coe_inter]
  by_cases e : T = D
  · subst T
    rw [fe,hf']
    exact (ha _ ((hc.inside _).trans inter_subset_right) (hc.size _)).mpr (g _)
  apply hu T ht e _ inter_subset_right
  rw [fe,hf'' _ (mem_image_of_mem (fun T => E ∩ T) (mem_erase.mpr ⟨e,ht⟩))]
  exact count T (components_isSeparator ht) z

/-- Theorem 1.1 in its original row indexing. No coverage assumption
is imposed on the input bases. -/
theorem disjoint_split_bases (hs : SplitStructure M) (hr : rank M ≤ m)
    (B : Fin m → Finset α) (hb : ∀ i, M.IsBase (B i : Set α))
    (dis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    ∃ C : Fin m → Finset α, (∀ j, M.IsBase (C j : Set α)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = univ.biUnion B ∧ ∀ i j, (C j ∩ B i).card ≤ 1 := by
  classical
  by_cases hm : 0 < m
  case neg => exact ⟨B,hb,dis,rfl,fun i _ => False.elim (hm ((Nat.zero_le i.val).trans_lt i.isLt))⟩
  let U := univ.biUnion B
  have put (x : α) (hx : x ∈ U) : ∃ i, x ∈ B i := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact ⟨i,h⟩
  let col (x : α) := if h : x ∈ U then (put x h).choose else (⟨0,hm⟩ : Fin m)
  have colour (i) (x) (hx : x ∈ B i) : col x = i := by
    have h : x ∈ U := mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
    dsimp [col];rw [dite_eq_left h]
    exact Classical.byContradiction (fun hn =>
      disjoint_left.mp (dis hn) (put x h).choose_spec hx)
  have eq (i) : U.filter (fun x => col x = i) = B i := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,he⟩ := mem_filter.mp h
      obtain ⟨k,hk⟩ := put x hx
      rw [← he,colour k x hk];exact hk
    · intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,colour i x h⟩
  obtain ⟨C,l,hC⟩ := split_coloured (E:=U) hs hr col (fun i => by rw [eq];exact hb i)
  refine ⟨C,hC,l.disj,l.cover,fun i j => card_le_one.mpr ?_⟩
  intro x hx y hy
  exact l.rainbow j (mem_inter.mp hx).1 (mem_inter.mp hy).1
    ((colour i _ (mem_inter.mp hx).2).trans (colour i _ (mem_inter.mp hy).2).symm)

#print axioms disjoint_split_bases
end RotaSeries.P04
