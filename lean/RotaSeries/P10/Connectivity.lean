module
public import RotaSeries.P10.Minors

/-!
# Circuit and separator descriptions of connectedness

Strong circuit elimination makes 'lie on a common circuit' transitive.
This identifies its classes with the rank separators of connected components.
-/

@[expose] public section
namespace RotaSeries.P10
open Matroid RotaSeries.Common.FinMatroid

variable {α : Type*} {M : Matroid α} [M.Finite]
variable {C D : Set α} {x y z : α}

/-- Two circuits with a common element supply a circuit through any two
chosen elements, one from each. -/
theorem circuit_trans (hc : M.IsCircuit C) (hd : M.IsCircuit D)
    (hx : x ∈ C) (hy : y ∈ D) (hzc : z ∈ C) (hzd : z ∈ D) :
    ∃ K, M.IsCircuit K ∧ x ∈ K ∧ y ∈ K := by
  classical
  generalize hsize : (C ∪ D).ncard = n
  induction n using Nat.strong_induction_on generalizing C D z with
  | ind n ih =>
    by_cases hxd : x ∈ D
    · exact ⟨D,hd,hxd,hy⟩
    by_cases hyc : y ∈ C
    · exact ⟨C,hc,hx,hyc⟩
    have small (A B : Set α) (ha : M.IsCircuit A) (hb : M.IsCircuit B)
        (hxa : x ∈ A) (hyb : y ∈ B) (hit : ∃ w, w ∈ A ∧ w ∈ B)
        (hsub : A ∪ B ⊂ C ∪ D) : ∃ K, M.IsCircuit K ∧ x ∈ K ∧ y ∈ K := by
      obtain ⟨w,hwa,hwb⟩ := hit
      have hlt := Set.ncard_lt_ncard hsub
        (M.ground_finite.subset (Set.union_subset hc.subset_ground hd.subset_ground))
      rw [hsize] at hlt
      exact ih _ hlt ha hb hxa hyb hwa hwb rfl
    obtain ⟨A,hA,ha,hxa⟩ := hc.strong_elimination hd hzc hzd hx hxd
    obtain ⟨B,hB,hb,hyb⟩ := hd.strong_elimination hc hzd hzc hy hyc
    rw [Set.union_comm D C] at hB
    have ns : ¬ B ⊆ D := by
      intro hs
      exact hb.not_indep ((hd.sdiff_singleton_indep hzd).subset
        (fun i hi => ⟨hs hi,(hB hi).2⟩))
    obtain ⟨w,hw,hwD⟩ := Set.not_subset.mp ns
    by_cases hwA : w ∈ A
    · -- The two new circuits meet and both omit z.
      apply small A B ha hb hxa hyb ⟨w,hwA,hw⟩
      refine ⟨Set.union_subset (hA.trans Set.sdiff_subset) (hB.trans Set.sdiff_subset),?_⟩
      intro h
      rcases h (show z ∈ C ∪ D from Or.inl hzc) with h|h
      · exact (hA h).2 rfl
      · exact (hB h).2 rfl
    · -- A must meet D, since it cannot lie in the independent set C - z.
      -- Its union with D omits w.
      have na : ¬ A ⊆ C := by
        intro hs
        exact ha.not_indep ((hc.sdiff_singleton_indep hzc).subset
          (fun i hi => ⟨hs hi,(hA hi).2⟩))
      obtain ⟨v,hv,hvC⟩ := Set.not_subset.mp na
      apply small A D ha hd hxa hy ⟨v,hv,((hA hv).1).resolve_left hvC⟩
      refine ⟨Set.union_subset (hA.trans Set.sdiff_subset) Set.subset_union_right,?_⟩
      intro h
      exact hwA ((h (hB hw).1).resolve_right hwD)

/-- If no circuit crosses a cut, bases of its parts have independent union. -/
theorem separator_of_circuits {X : Set α} (hX : X ⊆ M.E)
    (h : ∀ K, M.IsCircuit K → K ⊆ X ∨ K ⊆ M.E \ X) : IsSeparator M X := by
  obtain ⟨I,hi⟩ := M.exists_isBasis X hX
  obtain ⟨J,hj⟩ := M.exists_isBasis (M.E \ X) Set.sdiff_subset
  have hIE := hi.indep.subset_ground
  have hJE := hj.indep.subset_ground
  have hI := M.ground_finite.subset hIE
  have hJ := M.ground_finite.subset hJE
  have hdis : Disjoint I J :=
    Set.disjoint_left.mpr (fun _ hx hy => (hj.subset hy).2 (hi.subset hx))
  have hu : M.Indep (I ∪ J) := by
    apply indep_iff_forall_subset_not_isCircuit'.mpr
    refine ⟨?_,Set.union_subset hIE hJE⟩
    intro K hk hc
    rcases h K hc with hL|hR
    · exact hc.not_indep (hi.indep.subset (fun k h =>
        (hk h).resolve_right (fun h' => (hj.subset h').2 (hL h))))
    · exact hc.not_indep (hj.indep.subset (fun k h =>
        (hk h).resolve_left (fun h' => (hR h).2 (hi.subset h'))))
  refine ⟨hX, le_antisymm ?_ (rk_add_rk_compl_ge hX)⟩
  have h₁ := ((isBasis_iff_indep_ncard hI hi.subset hX).mp hi).2
  have h₂ := ((isBasis_iff_indep_ncard hJ hj.subset Set.sdiff_subset).mp hj).2
  rw [← h₁,← h₂,← Set.ncard_union_eq hdis hI hJ,← rk_eq_ncard_of_indep hu]
  exact rk_le_rank _

/-- Triviality of all separators implies the common-circuit property. -/
theorem circuit_of_no_sep (h : ∀ X : Set α, IsSeparator M X → X = ∅ ∨ X = M.E) :
    CircuitConnected M := by
  intro x hx y hy hne
  let X := {w | w = x ∨ ∃ K, M.IsCircuit K ∧ x ∈ K ∧ w ∈ K}
  have hX : X ⊆ M.E := by
    rintro w (rfl|⟨K,hK,_,hw⟩)
    · exact hx
    · exact hK.subset_ground hw
  have sep : IsSeparator M X := by
    apply separator_of_circuits hX
    intro K hk
    by_cases hit : ∃ w, w ∈ K ∧ w ∈ X
    · obtain ⟨w,hw,hmem⟩ := hit
      left
      intro t ht
      right
      rcases hmem with rfl|⟨D,hd,hxd,hwd⟩
      · exact ⟨K,hk,hw,ht⟩
      · exact circuit_trans hd hk hxd ht hwd hw
    · exact Or.inr (fun w hw => ⟨hk.subset_ground hw,fun hw' => hit ⟨w,hw,hw'⟩⟩)
  have hxX : x ∈ X := Or.inl rfl
  have hfull : X = M.E := (h X sep).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x,hxX⟩)
  have hyX : y ∈ X := hfull.symm ▸ hy
  exact hyX.resolve_left hne.symm

theorem no_sep_of_circuit (h : CircuitConnected M) :
    ∀ X : Set α, IsSeparator M X → X = ∅ ∨ X = M.E := by
  intro X hX
  by_cases h0 : X = ∅
  · exact Or.inl h0
  right
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h0
  refine Set.Subset.antisymm hX.1 ?_
  intro y hy
  by_contra hyX
  obtain ⟨C,hc,hxc,hyc⟩ := h x (hX.1 hx) y hy (fun e => hyX (e ▸ hx))
  refine hc.not_indep ((hX.indep_iff hc.subset_ground).mpr ⟨?_,?_⟩)
  · exact (hc.sdiff_singleton_indep hyc).subset
      (fun i hi => ⟨hi.1,fun e => hyX (e ▸ hi.2)⟩)
  · exact (hc.sdiff_singleton_indep hxc).subset
      (fun i hi => ⟨hi.1,fun e => hi.2 (e.symm ▸ hx)⟩)

end RotaSeries.P10
