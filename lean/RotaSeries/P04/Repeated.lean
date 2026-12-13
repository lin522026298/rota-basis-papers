module
public import RotaSeries.P04.Incidence
public import RotaSeries.P04.SupportBases
public import RotaSeries.P04.Parallel

/-! # Paving or copaving simplifications, including repetitions -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

open Matroid RotaSeries.Common.FinMatroid
variable {β : Type*} [DecidableEq β] {v : α → β} {col : α → Fin m}

/-- First solve the coloured problem directly on direction vertices. -/
theorem direction_near {N : Matroid β} [N.Finite]
    (he : N.E = (E.image v : Set β)) (hr : rank N ≤ m)
    (hp : P03.IsPaving N ∨ P03.IsPaving N✶)
    (hv : ∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i))))
    (hb : ∀ i, N.IsBase (↑((E.filter (fun x => col x = i)).image v) : Set β)) :
    ∃ C, Layout E col (rank N) C ∧ (∀ i, Set.InjOn v (C i : Set α)) ∧
      NearBases N (fun i => (C i).image v) := by
  have hc (i) : (E.filter (fun x => col x = i)).card = rank N := by
    rw [← card_image_of_injOn (hv i),card_eq_rank_of_isBase (hb i)]
  have l := direction_balanced hc hr hv
  obtain ⟨_,⟨C,lc,hv',rfl⟩,h⟩ := l.near hp he rfl hb
  exact ⟨C,lc,hv',h⟩

variable {M : Matroid α} [M.Finite] {w : β → α} {U : Finset β} {co : β → Fin m}
  {π : α → α}

local instance restrictedFinite (N : Matroid α) (W : Finset α) :
    (N ↾ (W : Set α)).Finite := ⟨W.finite_toSet⟩

/-- The actual occurrences are the elements of U, with colour co and
original matroid element w. Project each element to a representative
of its parallel class. Any remaining bad column is unique, and another
column differs from it in at least three directions. -/
theorem repeated_near
    (hr : rank M ≤ m)
    (iw : ∀ i, Set.InjOn w (↑(U.filter (fun z => co z = i))))
    (hb : ∀ i, M.IsBase (↑((U.filter (fun z => co z = i)).image w) : Set α))
    (hπ : ∀ z ∈ U, π (w z) ∈ M.E ∧ M.closure {π (w z)} = M.closure {w z})
    (hp : P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α)) ∨
      P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α))✶) :
    ∃ C, Layout U co (rank M) C ∧ (∀ i, Set.InjOn (π ∘ w) (C i : Set β)) ∧
      ∀ i, ¬ M.IsBase (↑((C i).image w) : Set α) →
        (∀ j, j ≠ i → M.IsBase (↑((C j).image w) : Set α)) ∧
        ∃ j, 3 ≤ ((C j).image (π ∘ w) \ (C i).image (π ∘ w)).card := by
  classical
  let v := π ∘ w
  let D := U.image v
  let N := M ↾ (D : Set α)
  let R := fun i => U.filter (fun z => co z = i)
  have hw (i) : M.IsBase (w '' (R i : Set β)) := by
    rw [← coe_image];exact hb i
  have hw' (z) (hz : z ∈ U) : w z ∈ M.E :=
    (hw (co z)).subset_ground (Set.mem_image_of_mem _ (mem_filter.mpr ⟨hz,rfl⟩))
  have hd : (D : Set α) ⊆ M.E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hπ z hz).1
  have hdir (i) : Set.InjOn v (R i : Set β) ∧ M.IsBase (v '' (R i : Set β)) :=
    parallel_image (R i).finite_toSet (iw i) (hw i)
      (fun z hz => hπ z (mem_filter.mp hz).1)
  have hN (i) : N.IsBase (↑((R i).image v) : Set α) := by
    have sub : v '' (R i : Set β) ⊆ (D : Set α) := by
      rw [← coe_image]
      exact coe_subset.mpr (image_subset_image (filter_subset _ _))
    rw [coe_image]
    exact ((hdir i).2.spanning_of_superset sub hd).isBase_restrict_iff.mpr ⟨(hdir i).2,sub⟩
  by_cases hm : 0 < m
  · let i₀ : Fin m := ⟨0,hm⟩
    have rank_eq : rank N = rank M := by
      rw [← card_eq_rank_of_isBase (hN i₀),← Set.ncard_coe_finset,coe_image,
        ncard_eq_rank_of_isBase (hdir i₀).2]
    obtain ⟨C,l,hv',hn⟩ := direction_near (N:=N) (E:=U) (col:=co) (v:=v) rfl
      (rank_eq.le.trans hr) hp (fun i => (hdir i).1) hN
    have conv (j) (h : N.IsBase (↑((C j).image v) : Set α)) :
        M.IsBase (↑((C j).image w) : Set α) := by
      have h₀ : (↑((R i₀).image v) : Set α) ⊆ D := (hN i₀).subset_ground
      have h₁ : M.IsBase (↑((R i₀).image v) : Set α) := by rw [coe_image];exact (hdir i₀).2
      have h₂ := ((h₁.spanning_of_superset h₀ hd).isBase_restrict_iff.mp h).1
      rw [coe_image] at h₂ ⊢
      exact (parallel_image (C j).finite_toSet (hv' j) h₂ (g:=w)
        (fun z hz => ⟨hw' z (l.inside j hz),(hπ z (l.inside j hz)).2.symm⟩)).2
    refine ⟨C,rank_eq ▸ l,hv',fun i hi => ?_⟩
    obtain ⟨hgood,far⟩ := hn i (fun h => hi (conv i h))
    exact ⟨fun j hj => conv j (hgood j hj),far⟩
  · have hnone (i : Fin m) : False := hm (Nat.zero_le i.val |>.trans_lt i.isLt)
    obtain ⟨C,l,h⟩ := initial_bimatching (E:=U) (col:=co) (v:=v) (r:=rank M)
      (fun i => (hnone i).elim) hr (fun i => (hnone i).elim)
    exact ⟨C,l,h,fun i => (hnone i).elim⟩

/-- A complete rainbow decomposition when the rank or the corank on
the used directions is at most two. -/
theorem repeated_small
    (hr : rank M ≤ m)
    (iw : ∀ i, Set.InjOn w (↑(U.filter (fun z => co z = i))))
    (hb : ∀ i, M.IsBase (↑((U.filter (fun z => co z = i)).image w) : Set α))
    (hπ : ∀ z ∈ U, π (w z) ∈ M.E ∧ M.closure {π (w z)} = M.closure {w z})
    (hp : P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α)) ∨
      P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α))✶)
    (small : rank M ≤ 2 ∨ (U.image (π ∘ w)).card ≤ rank M+2) :
    ∃ C, Layout U co (rank M) C ∧ ∀ j, M.IsBase (↑((C j).image w) : Set α) := by
  obtain ⟨C,l,hv,h⟩ := repeated_near hr iw hb hπ hp
  refine ⟨C,l,fun i => ?_⟩
  by_contra hn
  obtain ⟨_,j,hj⟩ := h i hn
  have h₁ := card_le_card (show (C j).image (π ∘ w) \ (C i).image (π ∘ w) ⊆
    (C j).image (π ∘ w) from sdiff_subset)
  have h₂ := card_le_card (sdiff_subset_sdiff
    (image_subset_image (f:=π ∘ w) (l.inside j)) (Subset.refl ((C i).image (π ∘ w))))
  rw [card_image_of_injOn (hv j),l.size] at h₁
  rw [card_sdiff_of_subset (image_subset_image (l.inside i)),card_image_of_injOn (hv i),l.size] at h₂
  omega

#print axioms repeated_near
#print axioms repeated_small

end RotaSeries.P04
