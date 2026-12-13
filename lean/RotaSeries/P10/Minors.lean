module
public import RotaSeries.P10.Criterion

/-! Connected minors supply the simultaneous completions used in the width-two test. -/
@[expose] public section
namespace RotaSeries.P10
open Finset Matroid RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
variable {A E : Finset α} {x y : α}

/-- Circuit formulation of connectedness, including the one-element case. -/
def CircuitConnected (M : Matroid α) : Prop :=
  ∀ x ∈ M.E, ∀ y ∈ M.E, x ≠ y → ∃ D, M.IsCircuit D ∧ x ∈ D ∧ y ∈ D

theorem alternatives (h : CircuitConnected M) (hx : x ∈ M.E) (hy : y ∈ M.E) (hne : x ≠ y) :
    ∃ U : Finset α, x ∉ U ∧ y ∉ U ∧ M.IsBase ((insert x U : Finset α) : Set α) ∧
      M.IsBase ((insert y U : Finset α) : Set α) := by
  obtain ⟨D,hd,xd,yd⟩ := h _ hx _ hy hne
  obtain ⟨B,hb,sub⟩ := (hd.sdiff_singleton_indep xd).exists_isBase_superset
  have yb : y ∈ B := sub ⟨yd,hne.symm⟩
  have xb : x ∉ B := by
    intro f
    apply hd.not_indep
    refine hb.indep.subset ?_
    intro z hz
    by_cases e : z = x
    · exact e.symm ▸ f
    exact sub ⟨hz,e⟩
  have dc : D = M.fundCircuit x B := by
    apply hd.eq_fundCircuit_of_subset hb.indep
    intro z hz
    by_cases e : z = x
    · exact Or.inl e
    exact Or.inr (sub ⟨hz,e⟩)
  have dep := (hb.indep.mem_fundCircuit_iff (by rw [hb.closure_eq];exact hx) xb).mp
    (show y ∈ M.fundCircuit x B by rw [← dc];exact yd)
  have bf := M.ground_finite.subset hb.subset_ground
  let U := bf.toFinset.erase y
  have yu : y ∉ U := notMem_erase _ _
  have xu : x ∉ U := fun t => xb (bf.mem_toFinset.mp (mem_erase.mp t).2)
  have eq : ((insert y U : Finset α) : Set α) = B := by
    rw [show U = bf.toFinset.erase y by rfl,insert_erase (bf.mem_toFinset.mpr yb),bf.coe_toFinset]
  refine ⟨U,xu,yu,?_,eq.symm ▸ hb⟩
  refine (isBase_iff_indep_ncard (insert x U).finite_toSet).mpr ⟨?_,?_⟩
  · have e : ((insert x U : Finset α) : Set α) = insert x B \ {y} := by
      ext z
      simp only [mem_coe,mem_insert,U,mem_erase,Set.Finite.mem_toFinset,
        Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind
    rw [e]
    exact dep
  rw [← ncard_eq_rank_of_isBase hb,← eq,Set.ncard_coe_finset,Set.ncard_coe_finset,
    card_insert_of_notMem xu,card_insert_of_notMem yu]

lemma join_minors {I J : Finset α} (ha : (A : Set α) ⊆ M.E)
    (hi : (M ↾ (A : Set α)).IsBase (I : Set α))
    (hj : (M ／ (A : Set α)).IsBase (J : Set α)) :
    M.IsBase ((I ∪ J : Finset α) : Set α) := by
  have ht := (Matroid.isBase_restrict_iff ha).mp hi
  obtain ⟨ind,d⟩ := ht.contract_indep_iff.mp hj.indep
  refine (isBase_iff_indep_ncard (I ∪ J).finite_toSet).mpr ⟨?_,?_⟩
  · rwa [coe_union,Set.union_comm]
  have dis : Disjoint I J := disjoint_coe.mp (d.mono_left ht.subset)
  rw [Set.ncard_coe_finset,card_union_of_disjoint dis,card_eq_rank_of_isBase hi,
    rank_restrict,card_eq_rank_of_isBase hj,add_comm,rank_contract_add]

theorem corners_of_minors (he : (E : Set α) = M.E) (ha : A ⊆ E)
    (hl : CircuitConnected (M ↾ (A : Set α)))
    (hr : CircuitConnected (M ／ (A : Set α))) :
    Corners E (fun B => M.IsBase (B : Set α)) A (rk M A) := by
  intro u hu v hv huv w hw q hq hwq
  have ae : (A : Set α) ⊆ M.E := he ▸ coe_subset.mpr ha
  let : (M ↾ (A : Set α)).Finite := finite_restrict _ A.finite_toSet
  have ctr : (M ／ (A : Set α)).E = ((E \ A : Finset α) : Set α) := by
    rw [contract_ground,coe_sdiff,he]
  obtain ⟨I,ui,vi,bi,bi'⟩ := alternatives hl (x:=u) (y:=v) hu hv huv
  obtain ⟨J,wj,qj,bj,bj'⟩ := alternatives hr (x:=w) (y:=q) (by rw [ctr];exact hw)
    (by rw [ctr];exact hq) hwq
  have ia : I ⊆ A := fun x hx => bi.subset_ground (mem_insert_of_mem hx)
  have ja : J ⊆ E \ A := by
    intro x hx
    have h := bj.subset_ground (show x ∈ ((insert w J : Finset α) : Set α) from mem_insert_of_mem hx)
    rwa [ctr] at h
  refine ⟨I ∪ J,union_subset (ia.trans ha) (ja.trans sdiff_subset),?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun h => (mem_sdiff.mp (ja ((mem_union.mp h).resolve_left ui))).2 hu
  · exact fun h => (mem_sdiff.mp (ja ((mem_union.mp h).resolve_left vi))).2 hv
  · exact fun h => (mem_sdiff.mp hw).2 (ia ((mem_union.mp h).resolve_right wj))
  · exact fun h => (mem_sdiff.mp hq).2 (ia ((mem_union.mp h).resolve_right qj))
  · have eq : (I ∪ J) ∩ A = I := by
      ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_right (fun t => (mem_sdiff.mp (ja t)).2 h.2),
        fun t => ⟨Or.inl t,ia t⟩⟩
    rw [eq,← card_insert_of_notMem ui,card_eq_rank_of_isBase bi,rank_restrict]
  · simpa only [insert_union,union_insert,insert_comm] using join_minors ae bi bj'
  · simpa only [insert_union,union_insert,insert_comm] using join_minors ae bi' bj
end RotaSeries.P10
