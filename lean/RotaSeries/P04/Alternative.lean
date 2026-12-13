module
public import RotaSeries.P04.Repeated
public import RotaSeries.P04.PeakStart
public import RotaSeries.P04.FromSparse

/-! # Reduction to the maximal sparse configuration -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {β : Type*} [DecidableEq β] {v : α → β} {col : α → Fin m}

open Matroid RotaSeries.Common.FinMatroid

def PeakObstruction (α β : Type*) [DecidableEq α] [DecidableEq β] (m : ℕ) : Prop :=
  ∃ (E : Finset α) (col : α → Fin m) (v : α → β) (r : ℕ) (G : Finset β → Prop)
    (Z : Fin m → Finset β) (i j : Fin m), Obstruction E col v r G ∧
      Peak (directions E col v r) G Z i j

private theorem direction_full {N : Matroid β} [N.Finite]
    (solve : ExcludePeak α β m)
    (he : N.E = (E.image v : Set β)) (hr : rank N ≤ m)
    (hp : P03.IsPaving N ∨ P03.IsPaving N✶)
    (hv : ∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i))))
    (hb : ∀ i, N.IsBase (↑((E.filter (fun x => col x = i)).image v) : Set β)) :
    ∃ C, Layout E col (rank N) C ∧ (∀ i, Set.InjOn v (C i : Set α)) ∧
      ∀ i, N.IsBase (↑((C i).image v) : Set β) := by
  have hc (i) : (E.filter (fun x => col x = i)).card = rank N := by
    rw [← card_image_of_injOn (hv i),card_eq_rank_of_isBase (hb i)]
  have h := reduce_universal (reduced_of_no_peak solve) hc hr hv
  obtain ⟨_,⟨C,lc,hv',rfl⟩,hh⟩ := h.either (direction_balanced hc hr hv)
    direction_cube hp he rfl hb
  exact ⟨C,lc,hv',hh⟩

variable {M : Matroid α} [M.Finite] {w : β → α} {U : Finset β} {co : β → Fin m}
  {π : α → α}

attribute [local instance] restrictedFinite

/-- Any counterexample, on either side of duality, forces a maximal
sparse obstruction with no universal direction. -/
theorem repeated_alternative
    (hr : rank M ≤ m)
    (iw : ∀ i, Set.InjOn w (↑(U.filter (fun z => co z = i))))
    (hb : ∀ i, M.IsBase (↑((U.filter (fun z => co z = i)).image w) : Set α))
    (hπ : ∀ z ∈ U, π (w z) ∈ M.E ∧ M.closure {π (w z)} = M.closure {w z})
    (hp : P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α)) ∨
      P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α))✶) :
    (∃ C, Layout U co (rank M) C ∧ ∀ j, M.IsBase (↑((C j).image w) : Set α)) ∨
      PeakObstruction β α m := by
  classical
  by_cases hex : PeakObstruction β α m
  · exact Or.inr hex
  left
  have solve : ExcludePeak β α m := by
    intro E col v r G Z i j obs peak
    exact hex ⟨E,col,v,r,G,Z,i,j,obs,peak⟩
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
    obtain ⟨C,l,hv',hn⟩ := direction_full (N:=N) (E:=U) (col:=co) (v:=v) solve rfl
      (rank_eq.le.trans hr) hp (fun i => (hdir i).1) hN
    have conv (j) (h : N.IsBase (↑((C j).image v) : Set α)) :
        M.IsBase (↑((C j).image w) : Set α) := by
      have h₀ : (↑((R i₀).image v) : Set α) ⊆ D := (hN i₀).subset_ground
      have h₁ : M.IsBase (↑((R i₀).image v) : Set α) := by rw [coe_image];exact (hdir i₀).2
      have h₂ := ((h₁.spanning_of_superset h₀ hd).isBase_restrict_iff.mp h).1
      rw [coe_image] at h₂ ⊢
      exact (parallel_image (C j).finite_toSet (hv' j) h₂ (g:=w)
        (fun z hz => ⟨hw' z (l.inside j hz),(hπ z (l.inside j hz)).2.symm⟩)).2
    exact ⟨C,rank_eq ▸ l,fun j => conv j (hn j)⟩
  · have hnone (i : Fin m) : False := hm (Nat.zero_le i.val |>.trans_lt i.isLt)
    obtain ⟨C,l,h⟩ := initial_bimatching (E:=U) (col:=co) (v:=v) (r:=rank M)
      (fun i => (hnone i).elim) hr (fun i => (hnone i).elim)
    exact ⟨C,l,fun i => (hnone i).elim⟩


#print axioms repeated_alternative
end RotaSeries.P04
