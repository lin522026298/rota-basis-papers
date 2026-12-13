module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite Matroid Helper Library (`ℕ`-valued Rank, Contraction, Symmetric Exchange, Components)

Shared foundation for Papers 01, 03, 04, 06, and 10 built directly on Mathlib's `Matroid`.
-/

@[expose] public section

open Set Matroid

namespace RotaSeries.Common

namespace FinMatroid

variable {α : Type*} {M : Matroid α} {X Y I J B C S : Set α} {e f x y : α}

/-! ## Section 1: `ℕ`-valued Rank for `RankFinite` / `Finite` Matroids -/

/-- `ℕ`-valued rank of a subset `X` in `M`. -/
noncomputable def rk (M : Matroid α) (X : Set α) : ℕ :=
  (M.eRk X).toNat

/-- `ℕ`-valued rank of `M`. -/
noncomputable def rank (M : Matroid α) : ℕ :=
  M.eRank.toNat

lemma rk_coe [M.RankFinite] (X : Set α) : (rk M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (M.eRk_ne_top_iff.mpr (Matroid.RankFinite.isRkFinite X))

lemma rank_coe [M.RankFinite] : (rank M : ℕ∞) = M.eRank :=
  ENat.natCast_toNat ((Matroid.eRank_ne_top_iff M).mpr ‹M.RankFinite›)

@[simp] lemma rk_ground (M : Matroid α) : rk M M.E = rank M := by
  simp [rk, rank]

@[simp] lemma rk_empty (M : Matroid α) : rk M ∅ = 0 := by
  simp [rk]

@[simp] lemma rk_closure (M : Matroid α) (X : Set α) : rk M (M.closure X) = rk M X := by
  simp [rk]

@[simp] lemma rk_inter_ground (M : Matroid α) (X : Set α) : rk M (X ∩ M.E) = rk M X := by
  simp [rk]

lemma rk_mono [M.RankFinite] {X Y : Set α} (h : X ⊆ Y) : rk M X ≤ rk M Y := by
  exact_mod_cast (by rw [rk_coe, rk_coe]; exact M.eRk_mono h : (rk M X : ℕ∞) ≤ rk M Y)

lemma rk_le_rank [M.RankFinite] (X : Set α) : rk M X ≤ rank M := by
  exact_mod_cast (by rw [rk_coe, rank_coe]; exact M.eRk_le_eRank X : (rk M X : ℕ∞) ≤ rank M)

lemma rk_submod [M.RankFinite] (X Y : Set α) :
    rk M (X ∩ Y) + rk M (X ∪ Y) ≤ rk M X + rk M Y := by
  have h := M.eRk_submod X Y
  rw [← rk_coe, ← rk_coe, ← rk_coe, ← rk_coe] at h
  exact_mod_cast h

lemma rk_union_le [M.RankFinite] (X Y : Set α) :
    rk M (X ∪ Y) ≤ rk M X + rk M Y := by
  have h := rk_submod (M := M) X Y
  omega

lemma rk_le_ncard [M.RankFinite] {X : Set α} (hfin : X.Finite) : rk M X ≤ X.ncard := by
  have h := M.eRk_le_encard X
  rw [← rk_coe, hfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card X hfin] at h
  exact_mod_cast h

lemma rk_le_card [M.RankFinite] (s : Finset α) : rk M (s : Set α) ≤ s.card := by
  simpa [Set.ncard_coe_finset] using rk_le_ncard (M := M) s.finite_toSet

lemma rk_eq_ncard_of_indep [M.RankFinite] (hI : M.Indep I) : rk M I = I.ncard := by
  have h := hI.eRk_eq_encard
  rw [← rk_coe, hI.finite.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card I hI.finite] at h
  exact_mod_cast h

lemma rk_eq_card_of_indep [M.RankFinite] {s : Finset α} (hI : M.Indep (s : Set α)) :
    rk M (s : Set α) = s.card := by
  simpa [Set.ncard_coe_finset] using rk_eq_ncard_of_indep hI

lemma ncard_eq_rank_of_isBase [M.RankFinite] (hB : M.IsBase B) : B.ncard = rank M := by
  have h := hB.encard_eq_eRank
  rw [← rank_coe, hB.finite.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card B hB.finite] at h
  exact_mod_cast h

lemma card_eq_rank_of_isBase [M.RankFinite] {s : Finset α} (hB : M.IsBase (s : Set α)) :
    s.card = rank M := by
  simpa [Set.ncard_coe_finset] using ncard_eq_rank_of_isBase hB

lemma indep_iff_rk_eq_ncard [M.RankFinite] {X : Set α} (hfin : X.Finite) (hXE : X ⊆ M.E) :
    M.Indep X ↔ rk M X = X.ncard := by
  constructor
  · exact rk_eq_ncard_of_indep
  · intro hr
    obtain ⟨I, hI⟩ := M.exists_isBasis X
    have hIfin : I.Finite := hfin.subset hI.subset
    have hcard : I.ncard = X.ncard := by
      have h1 : rk M I = rk M X := by
        have := hI.eRk_eq_eRk
        rw [← rk_coe, ← rk_coe] at this
        exact_mod_cast this
      rw [← rk_eq_ncard_of_indep hI.indep, h1, hr]
    have heq : I = X := Set.eq_of_subset_of_ncard_le hI.subset (le_of_eq hcard.symm) hfin
    exact heq ▸ hI.indep

lemma isBase_iff_indep_ncard [M.RankFinite] {B : Set α} (hfin : B.Finite) :
    M.IsBase B ↔ M.Indep B ∧ B.ncard = rank M := by
  constructor
  · intro hB
    exact ⟨hB.indep, ncard_eq_rank_of_isBase hB⟩
  · rintro ⟨hI, hcard⟩
    refine hI.isBase_of_eRk_ge hfin ?_
    rw [← rank_coe, ← rk_coe, rk_eq_ncard_of_indep hI, hcard]

lemma isBasis_iff_indep_ncard [M.RankFinite] {I X : Set α} (hIfin : I.Finite) (hIX : I ⊆ X)
    (hXE : X ⊆ M.E) :
    M.IsBasis I X ↔ M.Indep I ∧ I.ncard = rk M X := by
  constructor
  · intro h
    refine ⟨h.indep, ?_⟩
    rw [← rk_eq_ncard_of_indep h.indep]
    have := h.eRk_eq_eRk
    rw [← rk_coe, ← rk_coe] at this
    exact_mod_cast this
  · rintro ⟨hI, hcard⟩
    refine hI.isBasis_of_eRk_ge hIfin hIX ?_ hXE
    rw [← rk_coe, ← rk_coe, rk_eq_ncard_of_indep hI, hcard]

lemma rk_insert_le [M.RankFinite] (e : α) (X : Set α) : rk M (insert e X) ≤ rk M X + 1 := by
  have h := M.eRk_insert_le_add_one e X
  rw [← rk_coe, ← rk_coe] at h
  exact_mod_cast h

lemma rk_insert_eq_add_one [M.RankFinite] {e : α} {X : Set α} (he : e ∈ M.E \ M.closure X) :
    rk M (insert e X) = rk M X + 1 := by
  have h := M.eRk_insert_eq_add_one he
  rw [← rk_coe, ← rk_coe] at h
  exact_mod_cast h

lemma rk_insert_eq_of_mem_closure [M.RankFinite] {e : α} {X : Set α} (he : e ∈ M.closure X) :
    rk M (insert e X) = rk M X := by
  simp only [rk]
  rw [← M.eRk_insert_closure_eq, insert_eq_of_mem he, M.eRk_closure_eq]

lemma rk_restrict [M.RankFinite] (R X : Set α) :
    rk (M ↾ R) X = rk M (X ∩ R) := by
  simp [rk, Matroid.restrict_eRk_eq']

lemma rk_restrict_of_subset [M.RankFinite] {R X : Set α} (hXR : X ⊆ R) :
    rk (M ↾ R) X = rk M X := by
  rw [rk_restrict, inter_eq_self_of_subset_left hXR]

lemma rank_restrict [M.RankFinite] (R : Set α) :
    rank (M ↾ R) = rk M R := by
  simp [rank, rk]

lemma rk_eq_zero_iff [M.RankFinite] (hX : X ⊆ M.E) :
    rk M X = 0 ↔ X ⊆ M.loops := by
  rw [← Matroid.eRk_eq_zero_iff hX, ← rk_coe]
  exact (Nat.cast_eq_zero (R := ℕ∞)).symm

lemma rk_singleton_le [M.RankFinite] (e : α) : rk M {e} ≤ 1 := by
  have h := M.eRk_singleton_le e
  rw [← rk_coe] at h
  exact_mod_cast h

lemma rk_singleton_eq_one_iff [M.RankFinite] : rk M {e} = 1 ↔ M.IsNonloop e := by
  rw [← Matroid.eRk_singleton_eq_one_iff, ← rk_coe]
  exact (Nat.cast_eq_one (R := ℕ∞)).symm

lemma closure_eq_closure_of_subset_of_rk_ge [M.RankFinite] (hXY : X ⊆ Y) (hr : rk M Y ≤ rk M X) :
    M.closure X = M.closure Y := by
  refine (Matroid.RankFinite.isRkFinite X).closure_eq_closure_of_subset_of_eRk_ge_eRk hXY ?_
  rw [← rk_coe, ← rk_coe]
  exact_mod_cast hr

/-! ## Section 2: Contraction Rank Formula -/

instance rankFinite_contract [M.RankFinite] (C : Set α) : (M ／ C).RankFinite := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' C
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hB' : (M ／ C).IsBase (B \ C) := by
    have hbas := hB.isBasis_ground.contract_isBasis_of_isBasis' hI
      (by
        have hsub : B \ C ∪ I ⊆ B := union_subset sdiff_subset hIB
        exact hB.indep.subset hsub)
    exact Matroid.isBasis_ground_iff.mp (by simpa [Matroid.contract_ground] using hbas)
  exact hB'.rankFinite_of_finite hB.finite.sdiff

instance finite_contract [M.Finite] (C : Set α) : (M ／ C).Finite :=
  ⟨M.ground_finite.sdiff⟩

lemma finite_restrict [M.Finite] (R : Set α) (hR : R.Finite) : (M ↾ R).Finite :=
  ⟨hR⟩

/-- Exact rank formula for contraction in a finite-rank matroid:
`rk (M ／ C) X + rk M C = rk M (X ∪ C)` for `Disjoint X C`. -/
lemma rk_contract_add [M.RankFinite] {X C : Set α} (_hdj : Disjoint X C) :
    rk (M ／ C) X + rk M C = rk M (X ∪ C) := by
  obtain ⟨IC, hIC⟩ := M.exists_isBasis' C
  obtain ⟨IX, hIX⟩ := (M ／ C).exists_isBasis' X
  have hIC_fin : IC.Finite := hIC.indep.finite
  have hIX_fin : IX.Finite := hIX.indep.finite
  have hdj_IX_C : Disjoint IX C := (hIC.contract_indep_iff.mp hIX.indep).2.symm
  have hdj_IX_IC : Disjoint IX IC := hdj_IX_C.mono_right hIC.subset
  have hIX_ind : M.Indep (IX ∪ IC) := (hIC.contract_indep_iff.mp hIX.indep).1
  have hbas_union : M.IsBasis' (IX ∪ IC) (X ∪ C) := by
    refine ⟨⟨hIX_ind, union_subset_union hIX.subset hIC.subset⟩, ?_⟩
    rintro K ⟨hK, hKsub⟩ hsub
    have hK_C_sub : K \ C ⊆ X := by
      intro x hx
      rcases hKsub hx.1 with hxX | hxC
      · exact hxX
      · exact absurd hxC hx.2
    have hK_IC : M.Indep (K \ C ∪ IC) := hK.subset (union_subset sdiff_subset (subset_union_right.trans hsub))
    have hK_eq : K = K \ C ∪ IC := by
      refine subset_antisymm ?_ (union_subset sdiff_subset (subset_union_right.trans hsub))
      intro x hxK
      by_cases hxC : x ∈ C
      · right
        by_contra hxIC
        have hxcl : x ∈ M.closure IC := hIC.isBasis_inter_ground.subset_closure ⟨hxC, hK.subset_ground hxK⟩
        have hdep : M.Dep (insert x IC) := (hIC.indep.insert_dep_iff.mpr ⟨hxcl, hxIC⟩)
        exact hdep.not_indep (hK.subset (insert_subset hxK (subset_union_right.trans hsub)))
      · exact Or.inl ⟨hxK, hxC⟩
    have hKC_ind : (M ／ C).Indep (K \ C) :=
      hIC.contract_indep_iff.mpr ⟨hK_IC, disjoint_sdiff_right⟩
    have hIX_sub_KC : IX ⊆ K \ C :=
      subset_sdiff.mpr ⟨subset_union_left.trans hsub, hdj_IX_C⟩
    have hKC_eq : IX = K \ C := hIX.eq_of_subset_indep hKC_ind hIX_sub_KC hK_C_sub
    rw [hK_eq, ← hKC_eq]
  have h1 : rk (M ／ C) X = IX.ncard := by
    have := hIX.eRk_eq_encard
    rw [← rk_coe, hIX_fin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hIX_fin] at this
    exact_mod_cast this
  have h2 : rk M C = IC.ncard := by
    have := hIC.eRk_eq_encard
    rw [← rk_coe, hIC_fin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hIC_fin] at this
    exact_mod_cast this
  have h3 : rk M (X ∪ C) = (IX ∪ IC).ncard := by
    have := hbas_union.eRk_eq_encard
    rw [← rk_coe, (hIX_fin.union hIC_fin).encard_eq_coe_toFinset_card,
      ← Set.ncard_eq_toFinset_card _ (hIX_fin.union hIC_fin)] at this
    exact_mod_cast this
  rw [h1, h2, h3, Set.ncard_union_eq hdj_IX_IC hIX_fin hIC_fin]

lemma rank_contract_add [M.RankFinite] (C : Set α) :
    rank (M ／ C) + rk M C = rank M := by
  have h := rk_contract_add (M := M) (X := M.E \ C) (C := C) disjoint_sdiff_left
  rw [← rk_ground, Matroid.contract_ground] at *
  have hu : M.E \ C ∪ C = M.E ∪ C := sdiff_union_self
  rw [hu] at h
  have hE : rk M (M.E ∪ C) = rank M := by
    have := M.eRk_ground_union C
    rw [← rk_coe, ← rank_coe] at this
    exact_mod_cast this
  rw [hE] at h
  simpa [rk_ground] using h

lemma rk_contract_eq_sub [M.RankFinite] {X C : Set α} (hdj : Disjoint X C) :
    rk (M ／ C) X = rk M (X ∪ C) - rk M C := by
  have h := rk_contract_add (M := M) hdj
  omega

/-- Contracting a nonloop decreases rank by 1. -/
lemma rank_contractElem_of_isNonloop [M.RankFinite] {x : α} (hx : M.IsNonloop x) :
    rank (M ／ {x}) + 1 = rank M := by
  have h := rank_contract_add (M := M) {x}
  rwa [(rk_singleton_eq_one_iff (M := M)).mpr hx] at h

/-! ## Section 3: Symmetric Basis Exchange (Brualdi) -/

/-- **Symmetric Basis Exchange** (Brualdi): for any two bases `B₁, B₂` of `M` and any
`x ∈ B₁`, there exists `y ∈ B₂` such that BOTH `insert y (B₁ \ {x})` and
`insert x (B₂ \ {y})` are bases of `M`. -/
theorem symmetric_basis_exchange {B₁ B₂ : Set α} (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    {x : α} (hx : x ∈ B₁) :
    ∃ y ∈ B₂, M.IsBase (insert y (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {y})) := by
  by_cases hx2 : x ∈ B₂
  · refine ⟨x, hx2, ?_, ?_⟩
    · rwa [insert_sdiff_singleton, insert_eq_of_mem hx]
    · rwa [insert_sdiff_singleton, insert_eq_of_mem hx2]
  · -- Consider the fundamental circuit C = M.fundCircuit x B₂
    have hxE : x ∈ M.E := hB₁.subset_ground hx
    have hxcl2 : x ∈ M.closure B₂ := by rw [hB₂.closure_eq]; exact hxE
    have hC : M.IsCircuit (M.fundCircuit x B₂) := hB₂.fundCircuit_isCircuit hxE hx2
    have hnot_sub : ¬ (M.fundCircuit x B₂ \ {x} ⊆ M.closure (B₁ \ {x})) := by
      intro hsub
      have hx_in_C : x ∈ M.fundCircuit x B₂ := M.mem_fundCircuit x B₂
      have hx_clC : x ∈ M.closure (M.fundCircuit x B₂ \ {x}) :=
        hC.mem_closure_sdiff_singleton_of_mem hx_in_C
      have hx_clB1 : x ∈ M.closure (B₁ \ {x}) :=
        (M.closure_subset_closure_of_subset_closure hsub) hx_clC
      have hind_ins : M.Indep (insert x (B₁ \ {x})) := by
        rw [insert_sdiff_singleton, insert_eq_of_mem hx]; exact hB₁.indep
      have hnotmem : x ∉ M.closure (B₁ \ {x}) := by
        have := (hB₁.indep.sdiff {x}).insert_indep_iff.mp hind_ins
        rcases this with ⟨_, hnc⟩ | hmem
        · exact hnc
        · exact absurd rfl hmem.2
      exact hnotmem hx_clB1
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨y, hyCdiff, hynotcl⟩
    have hyB2 : y ∈ B₂ := by
      have hyins := M.fundCircuit_subset_insert x B₂ hyCdiff.1
      rcases mem_insert_iff.mp hyins with rfl | hy2
      · exact absurd rfl hyCdiff.2
      · exact hy2
    have hyne : y ≠ x := hyCdiff.2
    have hyE : y ∈ M.E := hB₂.subset_ground hyB2
    refine ⟨y, hyB2, ?_, ?_⟩
    · -- B₁ - x + y is a base since y ∉ cl(B₁ \ {x})!
      exact hB₁.exchange_base_of_notMem_closure hx hynotcl hyE
    · -- B₂ - y + x is a base since y ∈ fundCircuit x B₂ \ {x}!
      have hind2 : M.Indep (insert x (B₂ \ {y})) := by
        have h := (hB₂.indep.mem_fundCircuit_iff hxcl2 hx2).mp hyCdiff.1
        rwa [← insert_sdiff_singleton_comm hyne.symm] at h
      have hy_cl_new : y ∈ M.closure (insert x (B₂ \ {y})) := by
        have h1 : y ∈ M.closure (M.fundCircuit x B₂ \ {y}) :=
          hC.mem_closure_sdiff_singleton_of_mem hyCdiff.1
        have hsub : M.fundCircuit x B₂ \ {y} ⊆ insert x (B₂ \ {y}) := by
          intro z ⟨hzC, hzy⟩
          rcases mem_insert_iff.mp (M.fundCircuit_subset_insert x B₂ hzC) with rfl | hzB2
          · exact Or.inl rfl
          · exact Or.inr ⟨hzB2, hzy⟩
        exact M.closure_subset_closure hsub h1
      have hB2_sub : B₂ ⊆ M.closure (insert x (B₂ \ {y})) := by
        intro z hz
        by_cases hzy : z = y
        · exact hzy ▸ hy_cl_new
        · exact M.subset_closure (insert x (B₂ \ {y})) (insert_subset hxE (sdiff_subset.trans hB₂.subset_ground))
            (Or.inr ⟨hz, hzy⟩)
      exact hind2.isBase_of_spanning (by
        rw [Matroid.spanning_iff_closure_eq]
        exact (M.closure_subset_ground _).antisymm (by
          rw [← hB₂.closure_eq]; exact M.closure_subset_closure_of_subset_closure hB2_sub))

/-! ## Section 4: Separators and Connected Components of a Finite Matroid -/

/-- A subset `S ⊆ M.E` is a separator (direct-sum factor) of `M` if `rk S + rk (E \ S) = rank M`. -/
def IsSeparator (M : Matroid α) (S : Set α) : Prop :=
  S ⊆ M.E ∧ rk M S + rk M (M.E \ S) = rank M

lemma isSeparator_empty (M : Matroid α) : IsSeparator M ∅ := by
  simp [IsSeparator]

lemma isSeparator_ground (M : Matroid α) : IsSeparator M M.E := by
  simp [IsSeparator]

lemma IsSeparator.compl (hS : IsSeparator M S) : IsSeparator M (M.E \ S) := by
  refine ⟨sdiff_subset, ?_⟩
  rw [sdiff_sdiff_eq_self hS.1, add_comm]
  exact hS.2

lemma rk_add_rk_compl_ge [M.RankFinite] (hS : S ⊆ M.E) :
    rank M ≤ rk M S + rk M (M.E \ S) := by
  have hu : S ∪ (M.E \ S) = M.E := union_sdiff_cancel hS
  have h := rk_union_le (M := M) S (M.E \ S)
  rwa [hu, rk_ground] at h

lemma IsSeparator.union_and_inter [M.RankFinite] {S T : Set α}
    (hS : IsSeparator M S) (hT : IsSeparator M T) :
    IsSeparator M (S ∪ T) ∧ IsSeparator M (S ∩ T) := by
  have hsub1 := rk_submod (M := M) S T
  have hsub2 := rk_submod (M := M) (M.E \ S) (M.E \ T)
  have h1 : (M.E \ S) ∩ (M.E \ T) = M.E \ (S ∪ T) := by ext a; simp; tauto
  have h2 : (M.E \ S) ∪ (M.E \ T) = M.E \ (S ∩ T) := by ext a; simp; tauto
  rw [h1, h2] at hsub2
  have hge1 := rk_add_rk_compl_ge (M := M) (S := S ∪ T) (union_subset hS.1 hT.1)
  have hge2 := rk_add_rk_compl_ge (M := M) (S := S ∩ T) (inter_subset_left.trans hS.1)
  have hS2 := hS.2
  have hT2 := hT.2
  exact ⟨⟨union_subset hS.1 hT.1, by omega⟩, ⟨inter_subset_left.trans hS.1, by omega⟩⟩

lemma IsSeparator.union [M.RankFinite] {S T : Set α}
    (hS : IsSeparator M S) (hT : IsSeparator M T) : IsSeparator M (S ∪ T) :=
  (hS.union_and_inter hT).1

lemma IsSeparator.inter [M.RankFinite] {S T : Set α}
    (hS : IsSeparator M S) (hT : IsSeparator M T) : IsSeparator M (S ∩ T) :=
  (hS.union_and_inter hT).2

/-- Rank splits additively across any separator `S`. -/
lemma IsSeparator.rk_eq_add [M.RankFinite] (hS : IsSeparator M S) (hX : X ⊆ M.E) :
    rk M X = rk M (X ∩ S) + rk M (X \ S) := by
  have hle : rk M X ≤ rk M (X ∩ S) + rk M (X \ S) := by
    have := rk_union_le (M := M) (X ∩ S) (X \ S)
    rwa [inter_union_sdiff] at this
  -- Upper bound via submodularity with S and M.E \ S
  have hsub1 := rk_submod (M := M) X S
  have hsub2 := rk_submod (M := M) (X ∪ S) (M.E \ S)
  have h1 : (X ∪ S) ∪ (M.E \ S) = M.E := by
    ext a; simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((ha | ha) | ⟨ha, _⟩)
      · exact hX ha
      · exact hS.1 ha
      · exact ha
    · intro ha
      by_cases haS : a ∈ S
      · exact Or.inl (Or.inr haS)
      · exact Or.inr ⟨ha, haS⟩
  have h2 : (X ∪ S) ∩ (M.E \ S) = X \ S := by
    ext a; simp only [mem_inter_iff, mem_union, mem_sdiff]
    constructor
    · rintro ⟨haX | haS, _, haNS⟩
      · exact ⟨haX, haNS⟩
      · exact absurd haS haNS
    · rintro ⟨haX, haNS⟩
      exact ⟨Or.inl haX, hX haX, haNS⟩
  rw [h1, h2, rk_ground] at hsub2
  have hS2 := hS.2
  omega

/-- A subset `I ⊆ M.E` is independent iff its intersections with `S` and `E \ S` are independent. -/
lemma IsSeparator.indep_iff [M.Finite] (hS : IsSeparator M S) {I : Set α} (hIE : I ⊆ M.E) :
    M.Indep I ↔ M.Indep (I ∩ S) ∧ M.Indep (I \ S) := by
  have hIfin : I.Finite := M.ground_finite.subset hIE
  have h1fin : (I ∩ S).Finite := hIfin.subset inter_subset_left
  have h2fin : (I \ S).Finite := hIfin.subset sdiff_subset
  rw [indep_iff_rk_eq_ncard hIfin hIE,
      indep_iff_rk_eq_ncard h1fin (inter_subset_left.trans hIE),
      indep_iff_rk_eq_ncard h2fin (sdiff_subset.trans hIE),
      hS.rk_eq_add hIE]
  have hcard : I.ncard = (I ∩ S).ncard + (I \ S).ncard := by
    rw [← Set.ncard_union_eq disjoint_inf_sdiff h1fin h2fin, inter_union_sdiff]
  have hle1 := rk_le_ncard (M := M) h1fin
  have hle2 := rk_le_ncard (M := M) h2fin
  omega

/-- Every base `B` intersects a separator `S` in a base of `M ↾ S` (of size `rk M S`). -/
lemma IsSeparator.isBase_iff [M.Finite] (hS : IsSeparator M S) {B : Set α} (hBE : B ⊆ M.E) :
    M.IsBase B ↔ (M ↾ S).IsBase (B ∩ S) ∧ (M ↾ (M.E \ S)).IsBase (B \ S) := by
  have hBfin : B.Finite := M.ground_finite.subset hBE
  have h1fin : (B ∩ S).Finite := hBfin.subset inter_subset_left
  have h2fin : (B \ S).Finite := hBfin.subset sdiff_subset
  have hcard : B.ncard = (B ∩ S).ncard + (B \ S).ncard := by
    rw [← Set.ncard_union_eq disjoint_inf_sdiff h1fin h2fin, inter_union_sdiff]
  rw [isBase_iff_indep_ncard hBfin, hS.indep_iff hBE,
      isBase_iff_indep_ncard h1fin, isBase_iff_indep_ncard h2fin,
      Matroid.restrict_indep_iff, Matroid.restrict_indep_iff,
      rank_restrict, rank_restrict]
  have hsub1 : B ∩ S ⊆ S := inter_subset_right
  have hsub2 : B \ S ⊆ M.E \ S := sdiff_subset_sdiff_left hBE
  simp only [hsub1, hsub2, and_true]
  constructor
  · rintro ⟨⟨hI1, hI2⟩, hBc⟩
    have h1 := rk_eq_ncard_of_indep hI1
    have h2 := rk_eq_ncard_of_indep hI2
    have hle1 := rk_mono (M := M) hsub1
    have hle2 := rk_mono (M := M) hsub2
    have hS2 := hS.2
    exact ⟨⟨hI1, by omega⟩, ⟨hI2, by omega⟩⟩
  · rintro ⟨⟨hI1, hc1⟩, ⟨hI2, hc2⟩⟩
    have hS2 := hS.2
    exact ⟨⟨hI1, hI2⟩, by omega⟩

/-- Two ground elements lie in the same connected component if no separator separates them. -/
def SameComp (M : Matroid α) (e f : α) : Prop :=
  e ∈ M.E ∧ f ∈ M.E ∧ ∀ S, IsSeparator M S → (e ∈ S ↔ f ∈ S)

lemma SameComp.refl {e : α} (he : e ∈ M.E) : SameComp M e e :=
  ⟨he, he, fun _ _ => Iff.rfl⟩

lemma SameComp.symm {e f : α} (h : SameComp M e f) : SameComp M f e :=
  ⟨h.2.1, h.1, fun S hS => (h.2.2 S hS).symm⟩

lemma SameComp.trans {e f g : α} (h1 : SameComp M e f) (h2 : SameComp M f g) : SameComp M e g :=
  ⟨h1.1, h2.2.1, fun S hS => (h1.2.2 S hS).trans (h2.2.2 S hS)⟩

/-- Connected component of an element `e` in `M`. -/
def comp (M : Matroid α) (e : α) : Set α :=
  {f | SameComp M e f}

lemma mem_comp_self {e : α} (he : e ∈ M.E) : e ∈ comp M e :=
  SameComp.refl he

lemma comp_subset_ground (M : Matroid α) (e : α) : comp M e ⊆ M.E :=
  fun _ hf => hf.2.1

lemma comp_eq_of_mem {e f : α} (h : f ∈ comp M e) : comp M e = comp M f := by
  ext g; exact ⟨fun heg => h.symm.trans heg, fun hfg => h.trans hfg⟩

/-- In a finite matroid, each connected component `comp M e` (`e ∈ M.E`) is itself a separator! -/
lemma comp_isSeparator [M.Finite] {e : α} (he : e ∈ M.E) : IsSeparator M (comp M e) := by
  classical
  -- Intersect all separators containing e (finitely many since M.E is finite!)
  let Efin : Finset α := M.ground_finite.toFinset
  let seps : Finset (Finset α) :=
    Efin.powerset.filter (fun s => IsSeparator M (s : Set α) ∧ e ∈ s)
  have hE_mem : Efin ∈ seps := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_, ?_⟩
    · simpa [Efin] using isSeparator_ground M
    · exact M.ground_finite.mem_toFinset.mpr he
  -- Prove by induction on any nonempty subset of seps that its intersection is a separator
  have hinter_sep : ∀ (F : Finset (Finset α)), F.Nonempty →
      (∀ s ∈ F, IsSeparator M (s : Set α)) →
      IsSeparator M (⋂ s ∈ F, (s : Set α)) := by
    intro F
    induction F using Finset.induction with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert s F hs ih =>
      intro _ hall
      by_cases hFe : F = ∅
      · subst hFe; simpa using hall s (Finset.mem_insert_self _ _)
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
        have h1 := hall s (Finset.mem_insert_self _ _)
        have h2 := ih hFne (fun t ht => hall t (Finset.mem_insert_of_mem ht))
        have heq : (⋂ t ∈ insert s F, (t : Set α)) = (s : Set α) ∩ (⋂ t ∈ F, (t : Set α)) := by
          ext x; simp
        rw [heq]
        exact h1.inter h2
  have hsep_inter : IsSeparator M (⋂ s ∈ seps, (s : Set α)) :=
    hinter_sep seps ⟨Efin, hE_mem⟩ (fun s hs => (Finset.mem_filter.mp hs).2.1)
  -- Show comp M e = ⋂ s ∈ seps, (s : Set α)
  have hcomp_eq : comp M e = ⋂ s ∈ seps, (s : Set α) := by
    ext f
    simp only [comp, mem_ofPred_eq, mem_iInter, Finset.mem_coe]
    constructor
    · intro hsame s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hSsep, hes⟩
      exact (hsame.2.2 (s : Set α) hSsep).mp hes
    · intro hall
      have hfE : f ∈ M.E := M.ground_finite.mem_toFinset.mp (hall Efin hE_mem)
      refine ⟨he, hfE, fun S hS => ?_⟩
      constructor
      · intro heS
        let s : Finset α := (M.ground_finite.subset hS.1).toFinset
        have hs_coe : (s : Set α) = S := Set.Finite.coe_toFinset _
        have hs_mem : s ∈ seps := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
          · intro x hx
            exact M.ground_finite.mem_toFinset.mpr (hS.1 ((Set.Finite.mem_toFinset _).mp hx))
          · rwa [hs_coe]
          · exact (Set.Finite.mem_toFinset _).mpr heS
        exact hs_coe ▸ hall s hs_mem
      · intro hfS
        by_contra heNS
        have heC : e ∈ M.E \ S := ⟨he, heNS⟩
        have hSC := hS.compl
        let s : Finset α := (M.ground_finite.subset hSC.1).toFinset
        have hs_coe : (s : Set α) = M.E \ S := Set.Finite.coe_toFinset _
        have hs_mem : s ∈ seps := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
          · intro x hx
            exact M.ground_finite.mem_toFinset.mpr (hSC.1 ((Set.Finite.mem_toFinset _).mp hx))
          · rwa [hs_coe]
          · exact (Set.Finite.mem_toFinset _).mpr heC
        have hfC : f ∈ M.E \ S := hs_coe ▸ hall s hs_mem
        exact hfC.2 hfS
  rwa [hcomp_eq]

/-- No separator can properly split a connected component `comp M e`. -/
lemma comp_not_split_by_separator {e : α} {S : Set α} (hS : IsSeparator M S) :
    comp M e ⊆ S ∨ Disjoint (comp M e) S := by
  by_cases he : e ∈ S
  · left; intro f hf; exact (hf.2.2 S hS).mp he
  · right; rw [Set.disjoint_left]; intro f hf hfS; exact he ((hf.2.2 S hS).mpr hfS)

/-- The finite set of connected components of a finite matroid `M` (as `Finset α`s). -/
noncomputable def compFinset (M : Matroid α) [M.Finite] (e : α) : Finset α :=
  (M.ground_finite.subset (comp_subset_ground M e)).toFinset

lemma mem_compFinset [M.Finite] (e f : α) : f ∈ compFinset M e ↔ SameComp M e f := by
  simp [compFinset, comp]

lemma coe_compFinset [M.Finite] (e : α) : (compFinset M e : Set α) = comp M e :=
  Set.Finite.coe_toFinset _

noncomputable def components (M : Matroid α) [M.Finite] [DecidableEq α] : Finset (Finset α) :=
  M.ground_finite.toFinset.image (compFinset M)

lemma mem_components_iff [M.Finite] [DecidableEq α] {C : Finset α} :
    C ∈ components M ↔ ∃ e ∈ M.E, compFinset M e = C := by
  simp [components, Set.Finite.mem_toFinset]

lemma components_isSeparator [M.Finite] [DecidableEq α] {C : Finset α} (hC : C ∈ components M) :
    IsSeparator M (C : Set α) := by
  rcases mem_components_iff.mp hC with ⟨e, he, rfl⟩
  rw [coe_compFinset]
  exact comp_isSeparator he

lemma components_nonempty [M.Finite] [DecidableEq α] {C : Finset α} (hC : C ∈ components M) :
    C.Nonempty := by
  rcases mem_components_iff.mp hC with ⟨e, he, rfl⟩
  exact ⟨e, (mem_compFinset e e).mpr (SameComp.refl he)⟩

lemma components_pairwiseDisjoint [M.Finite] [DecidableEq α] :
    Set.PairwiseDisjoint (components M : Set (Finset α)) (fun C => C) := by
  intro C₁ h1 C₂ h2 hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro x hx1 hx2
  rcases mem_components_iff.mp h1 with ⟨e₁, _, rfl⟩
  rcases mem_components_iff.mp h2 with ⟨e₂, _, rfl⟩
  have h1x : SameComp M e₁ x := (mem_compFinset e₁ x).mp hx1
  have h2x : SameComp M e₂ x := (mem_compFinset e₂ x).mp hx2
  apply hne
  ext y
  simp only [mem_compFinset]
  exact ⟨fun h => (h2x.trans h1x.symm).trans h, fun h => (h1x.trans h2x.symm).trans h⟩

lemma components_biUnion_eq [M.Finite] [DecidableEq α] :
    ((components M).biUnion id : Set α) = M.E := by
  ext e
  simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, id_eq]
  constructor
  · rintro ⟨C, hC, heC⟩
    exact (components_isSeparator hC).1 heC
  · intro he
    refine ⟨compFinset M e, mem_components_iff.mpr ⟨e, he, rfl⟩, (mem_compFinset e e).mpr (SameComp.refl he)⟩

/-- Direct-sum gluing over any disjoint family of separators: if `F` is a finite pairwise
disjoint collection of separators, then `⋃ C ∈ F, C` is a separator and `rk` is additive over `F`. -/
lemma isSeparator_biUnion_and_sum_rk [M.Finite] [DecidableEq α] (F : Finset (Finset α))
    (hsep : ∀ C ∈ F, IsSeparator M (C : Set α))
    (hdisj : Set.PairwiseDisjoint (F : Set (Finset α)) (fun C => C)) :
    IsSeparator M (F.biUnion id : Set α) ∧
    rk M (F.biUnion id : Set α) = ∑ C ∈ F, rk M (C : Set α) := by
  induction F using Finset.induction with
  | empty => simp [isSeparator_empty]
  | @insert C F hCF ih =>
    have hsepF : ∀ D ∈ F, IsSeparator M (D : Set α) := fun D hD => hsep D (Finset.mem_insert_of_mem hD)
    have hdisjF : Set.PairwiseDisjoint (F : Set (Finset α)) (fun D => D) :=
      hdisj.subset (Finset.subset_insert C F)
    rcases ih hsepF hdisjF with ⟨hFsep, hFrk⟩
    have hCsep : IsSeparator M (C : Set α) := hsep C (Finset.mem_insert_self C F)
    have hbi : ((insert C F).biUnion id : Set α) = (C : Set α) ∪ (F.biUnion id : Set α) := by
      simp [Finset.biUnion_insert]
    have hdj : Disjoint (C : Set α) (F.biUnion id : Set α) := by
      rw [Set.disjoint_left]
      intro x hxC hxF
      simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, id_eq] at hxF
      rcases hxF with ⟨D, hDF, hxD⟩
      have hne : C ≠ D := fun h => hCF (h ▸ hDF)
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self C F) (Finset.mem_insert_of_mem hDF) hne) hxC hxD
    rw [hbi, Finset.sum_insert hCF]
    refine ⟨hCsep.union hFsep, ?_⟩
    have hadd := hCsep.rk_eq_add (union_subset hCsep.1 hFsep.1)
    have hint : ((C : Set α) ∪ (F.biUnion id : Set α)) ∩ (C : Set α) = (C : Set α) := by
      ext x; simp
    have hsdiff : ((C : Set α) ∪ (F.biUnion id : Set α)) \ (C : Set α) = (F.biUnion id : Set α) := by
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h2, hnc⟩
        · exact absurd h1 hnc
        · exact h2
      · intro h2; exact ⟨Or.inr h2, fun h1 => Set.disjoint_left.mp hdj h1 h2⟩
    rw [hadd, hint, hsdiff, hFrk]

/-- The rank of `M` equals the sum of the ranks of its connected components. -/
theorem sum_rk_components [M.Finite] [DecidableEq α] :
    (∑ C ∈ components M, rk M (C : Set α)) = rank M := by
  have h := (isSeparator_biUnion_and_sum_rk (components M)
    (fun C hC => components_isSeparator hC) components_pairwiseDisjoint).2
  rw [components_biUnion_eq, rk_ground] at h
  exact h.symm

/-- Direct-sum characterization of bases across connected components: `B ⊆ M.E` is a base
of `M` iff for every component `C ∈ components M`, `B ∩ C` is a base of `M ↾ C`. -/
theorem isBase_iff_forall_component [M.Finite] [DecidableEq α] {B : Set α} (hBE : B ⊆ M.E) :
    M.IsBase B ↔ ∀ C ∈ components M, (M ↾ (C : Set α)).IsBase (B ∩ (C : Set α)) := by
  constructor
  · intro hB C hC
    exact ((components_isSeparator hC).isBase_iff hBE).mp hB |>.1
  · intro hall
    -- Prove by induction on F ⊆ components M that B ∩ (F.biUnion id) is a base of M ↾ (F.biUnion id)!
    suffices hgen : ∀ F : Finset (Finset α), F ⊆ components M →
        (M ↾ (F.biUnion id : Set α)).IsBase (B ∩ (F.biUnion id : Set α)) by
      have h := hgen (components M) (Finset.Subset.refl _)
      rw [components_biUnion_eq, Matroid.restrict_ground_eq_self, inter_eq_self_of_subset_left hBE] at h
      exact h
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      simp [Matroid.restrict_empty]
    | @insert C F hCF ih =>
      intro hsub
      have hC : C ∈ components M := hsub (Finset.mem_insert_self C F)
      have hFsub : F ⊆ components M := (Finset.subset_insert C F).trans hsub
      have hB1 : (M ↾ (C : Set α)).IsBase (B ∩ (C : Set α)) := hall C hC
      have hB2 : (M ↾ (F.biUnion id : Set α)).IsBase (B ∩ (F.biUnion id : Set α)) := ih hFsub
      have hCsep : IsSeparator M (C : Set α) := components_isSeparator hC
      have hFsep : IsSeparator M (F.biUnion id : Set α) :=
        (isSeparator_biUnion_and_sum_rk F (fun D hD => components_isSeparator (hFsub hD))
          (components_pairwiseDisjoint.subset hFsub)).1
      have hdj : Disjoint (C : Set α) (F.biUnion id : Set α) := by
        rw [Set.disjoint_left]; intro x hxC hxF
        simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, id_eq] at hxF
        rcases hxF with ⟨D, hDF, hxD⟩
        have hne : C ≠ D := fun h => hCF (h ▸ hDF)
        exact Finset.disjoint_left.mp
          (components_pairwiseDisjoint hC (hFsub hDF) hne) hxC hxD
      have hU : ((insert C F).biUnion id : Set α) = (C : Set α) ∪ (F.biUnion id : Set α) := by
        simp [Finset.biUnion_insert]
      rw [hU]
      -- Use hCsep.indep_iff on B ∩ (C ∪ U_F) and cardinality!
      set U := (F.biUnion id : Set α)
      have hBU_sub : B ∩ ((C : Set α) ∪ U) ⊆ M.E := inter_subset_left.trans hBE
      have h1_eq : (B ∩ ((C : Set α) ∪ U)) ∩ (C : Set α) = B ∩ (C : Set α) := by
        ext x; simp; tauto
      have h2_eq : (B ∩ ((C : Set α) ∪ U)) \ (C : Set α) = B ∩ U := by
        ext x; simp only [mem_sdiff, mem_inter_iff, mem_union]
        constructor
        · rintro ⟨⟨hxB, hxC | hxU⟩, hnxC⟩
          · exact absurd hxC hnxC
          · exact ⟨hxB, hxU⟩
        · rintro ⟨hxB, hxU⟩
          exact ⟨⟨hxB, Or.inr hxU⟩, fun hxC => Set.disjoint_left.mp hdj hxC hxU⟩
      have hind : M.Indep (B ∩ ((C : Set α) ∪ U)) := by
        rw [hCsep.indep_iff hBU_sub, h1_eq, h2_eq]
        exact ⟨(Matroid.restrict_indep_iff.mp hB1.indep).1, (Matroid.restrict_indep_iff.mp hB2.indep).1⟩
      have hfin : (B ∩ ((C : Set α) ∪ U)).Finite := M.ground_finite.subset hBU_sub
      rw [isBase_iff_indep_ncard hfin, Matroid.restrict_indep_iff, rank_restrict]
      refine ⟨⟨hind, inter_subset_right⟩, ?_⟩
      have h1fin : (B ∩ (C : Set α)).Finite := hfin.subset (by rw [← h1_eq]; exact inter_subset_left)
      have h2fin : (B ∩ U).Finite := hfin.subset (by rw [← h2_eq]; exact sdiff_subset)
      have hcard : (B ∩ ((C : Set α) ∪ U)).ncard = (B ∩ (C : Set α)).ncard + (B ∩ U).ncard := by
        rw [← Set.ncard_union_eq (hdj.mono inter_subset_right inter_subset_right) h1fin h2fin,
          ← inter_union_distrib_left]
      have hc1 : (B ∩ (C : Set α)).ncard = rk M (C : Set α) := by
        have := ncard_eq_rank_of_isBase hB1; rwa [rank_restrict] at this
      have hc2 : (B ∩ U).ncard = rk M U := by
        have := ncard_eq_rank_of_isBase hB2; rwa [rank_restrict] at this
      have hrkU : rk M ((C : Set α) ∪ U) = rk M (C : Set α) + rk M U := by
        have h := hCsep.rk_eq_add (union_subset hCsep.1 hFsep.1)
        have hint' : ((C : Set α) ∪ U) ∩ (C : Set α) = (C : Set α) := by ext x; simp
        have hdiff' : ((C : Set α) ∪ U) \ (C : Set α) = U := by
          ext x; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun hx => ⟨Or.inr hx, fun hc => Set.disjoint_left.mp hdj hc hx⟩⟩
        rwa [hint', hdiff'] at h
      rw [hcard, hc1, hc2, hrkU]

end FinMatroid

end RotaSeries.Common
