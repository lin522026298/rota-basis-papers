module

public import RotaSeries.Common

@[expose] public section

namespace RotaSeries.P03
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Matroid RotaSeries.Common RotaSeries.Common.FinMatroid

variable {α : Type*} [DecidableEq α]

/-! ## Section 1: Paving Matroids and Sharpness at `m = 2` -/

/-- A finite-rank matroid `M` is *paving* if every finite subset of its ground set of size strictly
less than `rank M` is independent. -/
def IsPaving (M : Matroid α) [M.RankFinite] : Prop :=
  ∀ I : Finset α, (I : Set α) ⊆ M.E → I.card < rank M → M.Indep (I : Set α)

set_option maxRecDepth 99999
set_option maxHeartbeats 12000000
/-- **Sharpness for `m = 2`**: On the 6 edges of `K_4`, the graphic matroid `M(K_4)` (which is paving
of rank 3) and the opposite-edge partition matroid (rank 3) each partition into 2 bases, yet there is
no common 2-colouring into independent sets. -/
theorem example_m_eq_two_sharp :
    ∃ (M N : Matroid (Fin 6)), ∃ (_ : M.Finite) (_ : N.Finite),
      M.E = Set.univ ∧ N.E = Set.univ ∧
      IsPaving M ∧
      (∃ A : Fin 2 → Finset (Fin 6), (∀ i, M.Indep (A i : Set (Fin 6))) ∧
        Finset.univ.biUnion A = Finset.univ) ∧
      (∃ B : Fin 2 → Finset (Fin 6), (∀ i, N.Indep (B i : Set (Fin 6))) ∧
        Finset.univ.biUnion B = Finset.univ) ∧
      ¬ ∃ C : Fin 2 → Finset (Fin 6),
          (∀ i, M.Indep (C i : Set (Fin 6)) ∧ N.Indep (C i : Set (Fin 6))) ∧
          Finset.univ.biUnion C = Finset.univ := by
  -- Edges of K_4: 0={0,1}, 1={2,3}, 2={0,2}, 3={1,3}, 4={0,3}, 5={1,2}.
  -- Triangles (dependent 3-sets): {0,2,5}, {0,3,4}, {1,2,4}, {1,3,5}.
  -- Opposite pairs for N: {0,1}, {2,3}, {4,5}.
  let isTri : Finset (Fin 6) → Bool := fun I =>
    decide (I = {0, 2, 5} ∨ I = {0, 3, 4} ∨ I = {1, 2, 4} ∨ I = {1, 3, 5})
  let mIndep : Finset (Fin 6) → Bool := fun I =>
    decide (I.card ≤ 3) && !isTri I
  let pairOf : Fin 6 → Fin 3 := fun e => ⟨e.val / 2, by omega⟩
  have hm_ex : mIndep ∅ = true := by decide
  have hm_sub : ∀ I J : Finset (Fin 6), mIndep J = true → I ⊆ J → mIndep I = true := by
    decide +kernel
  have hm_aug : ∀ I J : Finset (Fin 6), mIndep I = true → mIndep J = true → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ mIndep (insert e I) = true := by
    decide +kernel
  let M : Matroid (Fin 6) :=
    (IndepMatroid.ofFinset (E := (Set.univ : Set (Fin 6))) (Indep := fun I => mIndep I = true)
      hm_ex (fun _ _ => hm_sub _ _) (fun _ _ => hm_aug _ _) (fun _ _ => Set.subset_univ _)).matroid
  let N : Matroid (Fin 6) := partitionMatroid Finset.univ pairOf (fun _ => 1)
  have hMfin : M.Finite := ⟨Set.finite_univ⟩
  have hNfin : N.Finite := ⟨Set.toFinite N.E⟩
  have hME : M.E = Set.univ := rfl
  have hNE : N.E = Set.univ := by simp [N, partitionMatroid_ground]
  have hM_ind : ∀ I : Finset (Fin 6), M.Indep (I : Set (Fin 6)) ↔ mIndep I = true := fun I => by
    simp only [M, IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
  have hN_ind : ∀ I : Finset (Fin 6), N.Indep (I : Set (Fin 6)) ↔
      ∀ c : Fin 3, (I.filter (fun e => pairOf e = c)).card ≤ 1 := fun I => by
    simp only [N, partitionMatroid_indep_finset_iff, Finset.subset_univ, true_and]
  have hMrank : rank M = 3 := by
    apply le_antisymm
    · obtain ⟨B, hB⟩ := M.exists_isBase
      have hBfin : B.Finite := Set.toFinite B
      let Bf := hBfin.toFinset
      have hBcoe : (Bf : Set (Fin 6)) = B := hBfin.coe_toFinset
      have hBi : mIndep Bf = true := (hM_ind Bf).mp (hBcoe ▸ hB.indep)
      have hcard : Bf.card = rank M := by rw [← ncard_eq_rank_of_isBase hB, ← hBcoe, Set.ncard_coe_finset]
      have hle : Bf.card ≤ 3 := by
        have := (Bool.and_eq_true _ _).mp hBi
        exact of_decide_eq_true this.1
      omega
    · have hind : M.Indep (({0, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := (hM_ind _).mpr (by decide)
      have hle := rk_le_rank (M := M) (({0, 2, 3} : Finset (Fin 6)) : Set (Fin 6))
      rw [rk_eq_card_of_indep hind] at hle
      exact le_trans (by decide) hle
  have hMpaving : IsPaving M := by
    intro I _ hlt
    rw [hMrank] at hlt
    rw [hM_ind]
    have hsmall : ∀ X : Finset (Fin 6), X.card < 3 → mIndep X = true := by decide +kernel
    exact hsmall _ hlt
  refine ⟨M, N, hMfin, hNfin, hME, hNE, hMpaving, ?_, ?_, ?_⟩
  · refine ⟨fun i => if i = 0 then {0, 2, 3} else {1, 4, 5}, ?_, by decide⟩
    intro i; fin_cases i <;> rw [hM_ind] <;> decide
  · refine ⟨fun i => if i = 0 then {0, 2, 4} else {1, 3, 5}, ?_, by decide⟩
    intro i; fin_cases i <;> rw [hN_ind] <;> decide
  · rintro ⟨C, hCind, hCcov⟩
    have h0M : mIndep (C 0) = true := (hM_ind _).mp (hCind 0).1
    have h1M : mIndep (C 1) = true := (hM_ind _).mp (hCind 1).1
    have h0N : ∀ c : Fin 3, ((C 0).filter (fun e => pairOf e = c)).card ≤ 1 := (hN_ind _).mp (hCind 0).2
    have h1N : ∀ c : Fin 3, ((C 1).filter (fun e => pairOf e = c)).card ≤ 1 := (hN_ind _).mp (hCind 1).2
    have hU : C 0 ∪ C 1 = Finset.univ := by
      ext e; have := Finset.ext_iff.mp hCcov e
      simpa [Fin.exists_fin_two] using this
    have hno : ∀ A B : Finset (Fin 6),
        mIndep A = true → mIndep B = true →
        (∀ c : Fin 3, (A.filter (fun e => pairOf e = c)).card ≤ 1) →
        (∀ c : Fin 3, (B.filter (fun e => pairOf e = c)).card ≤ 1) →
        A ∪ B ≠ Finset.univ := by
      decide +kernel
    exact hno (C 0) (C 1) h0M h1M h0N h1N hU
end RotaSeries.P03
