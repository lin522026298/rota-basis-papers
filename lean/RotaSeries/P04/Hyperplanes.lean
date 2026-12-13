module
public import RotaSeries.P04.Radius
public import RotaSeries.P03.Base

/-! # Hyperplane constraints of a finite paving matroid -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

open Matroid RotaSeries.Common.FinMatroid
variable {M : Matroid α} [M.Finite]

/-- The capacity r-1 cuts indexed by hyperplanes describe all bases
of a paving matroid, including ranks zero and one. -/
theorem paving_cuts (hp : P03.IsPaving M) (hE : M.E = (E : Set α)) :
    ∃ A : Cuts α (rank M), PavingCuts A ∧
      ∀ T ⊆ E, T.card = rank M → (A.Good T ↔ M.IsBase (T : Set α)) := by
  classical
  by_cases hz : rank M = 0
  · let A : Cuts α (rank M) := ⟨∅,fun _ => 0,by simp,by simp⟩
    refine ⟨A,by simp [PavingCuts,A],fun T _ ht => ?_⟩
    have he := card_eq_zero.mp (ht.trans hz)
    subst T
    exact iff_of_true (by simp [Cuts.Good,A])
      ((isBase_iff_indep_ncard (∅ : Finset α).finite_toSet).mpr
        ⟨by simp,by simp [hz]⟩)
  let L := E.powerset.filter (fun U : Finset α => M.IsFlat (U : Set α) ∧ rk M (U : Set α) = rank M - 1)
  have hlink (U) (hu : U ∈ L) (V) (hv : V ∈ L) (hn : U ≠ V) :
      (U ∩ V).card + rank M ≤ rank M - 1 + (rank M - 1) := by
    obtain ⟨hu',hu''⟩ := (mem_filter.mp hu).2
    obtain ⟨hv',hv''⟩ := (mem_filter.mp hv).2
    have he : (U : Set α) ≠ (V : Set α) := fun he => hn (coe_injective he)
    by_cases h₂ : 2 ≤ rank M
    · have ht := P03.paving_distinct_hyperplanes_inter_le hp rfl h₂ hu' hv' hu'' hv'' he
        (U ∩ V) (coe_subset.mpr inter_subset_left) (coe_subset.mpr inter_subset_right)
      omega
    have h₁ := closure_eq_closure_of_subset_of_rk_ge (M:=M) (Set.empty_subset (U : Set α))
      (by rw [rk_empty];omega)
    have h₃ := closure_eq_closure_of_subset_of_rk_ge (M:=M) (Set.empty_subset (V : Set α))
      (by rw [rk_empty];omega)
    rw [hu'.closure] at h₁
    rw [hv'.closure] at h₃
    exact False.elim (he (h₁.symm.trans h₃))
  let A : Cuts α (rank M) := ⟨L,fun _ => rank M - 1,fun _ _ => by omega,hlink⟩
  refine ⟨A,fun _ _ => by dsimp [A];omega,fun T ht hcard => ?_⟩
  have hsub : (T : Set α) ⊆ M.E := by rw [hE];exact coe_subset.mpr ht
  constructor
  · intro hg
    by_contra hbad
    have h := (P03.paving_bad_rk_and_closure hp rfl (by omega) hsub hcard hbad).1
    let H := (M.ground_finite.subset (M.closure_subset_ground (T : Set α))).toFinset
    have hc : (H : Set α) = M.closure (T : Set α) := Set.Finite.coe_toFinset _
    have hH : H ∈ L := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (coe_subset.mp ?_),?_⟩
      · rw [hc,← hE];exact M.closure_subset_ground _
      · rw [hc,rk_closure]; exact ⟨M.isFlat_closure _,h⟩
    have hs : T ⊆ H := coe_subset.mp (by rw [hc];exact M.subset_closure _ hsub)
    have hh := hg H hH
    rw [inter_eq_left.mpr hs,hcard] at hh
    dsimp [A] at hh
    omega
  · intro hb H hH
    have hr := (mem_filter.mp (show H ∈ L from hH)).2.2
    have hm := rk_mono (M:=M) (coe_subset.mpr (show T ∩ H ⊆ H from inter_subset_right))
    rw [rk_eq_card_of_indep (hb.indep.subset (coe_subset.mpr inter_subset_left)), hr] at hm
    exact hm
end RotaSeries.P04
