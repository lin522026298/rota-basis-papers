module
public import RotaSeries.P03.Sharp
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

set_option linter.unusedSectionVars false

/-! ## Section 2: Equitable Independent Partitions, Truncation/Extension Reduction, and Rank 2 -/

/-- Any cover of `E` by `m` independent sets of `M` yields an equitable partition of `E` into `m`
pairwise disjoint independent sets whose sizes differ by at most `1`. -/
lemma exists_equitable_indep_partition {M : Matroid α} [M.Finite] (E : Finset α)
    (hE : M.E = (E : Set α)) {m : ℕ} (hm : 0 < m)
    (hcov : ∃ A : Fin m → Finset α, (∀ i, M.Indep (A i : Set α)) ∧ Finset.univ.biUnion A = E) :
    ∃ A : Fin m → Finset α,
      (∀ i, M.Indep (A i : Set α)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      Finset.univ.biUnion A = E ∧
      (∀ i j : Fin m, (A i).card ≤ (A j).card + 1) := by
  classical
  -- Step 1: Make the cover disjoint by assigning each element to its first containing part.
  rcases hcov with ⟨A0, hA0_ind, hA0_cov⟩
  let A1 : Fin m → Finset α := fun i =>
    (A0 i).filter (fun e => ∀ j : Fin m, j.val < i.val → e ∉ A0 j)
  have hA1_ind : ∀ i, M.Indep (A1 i : Set α) := fun i =>
    (hA0_ind i).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hA1_disj : Pairwise (fun i j => Disjoint (A1 i) (A1 j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (Finset.mem_filter.mp hj).2 i hlt (Finset.mem_filter.mp hi).1
    · exact (Finset.mem_filter.mp hi).2 j hgt (Finset.mem_filter.mp hj).1
  have hA1_cov : Finset.univ.biUnion A1 = E := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; rw [← hA0_cov]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).1⟩
    · intro he
      rw [← hA0_cov] at he
      rcases Finset.mem_biUnion.mp he with ⟨i0, _, hi0⟩
      have hex : ∃ k : ℕ, ∃ hk : k < m, e ∈ A0 ⟨k, hk⟩ := ⟨i0.val, i0.isLt, hi0⟩
      let k := Nat.find hex
      rcases Nat.find_spec hex with ⟨hk, hek⟩
      refine ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨hek, fun j hj hmem => ?_⟩⟩
      exact Nat.find_min hex hj ⟨j.isLt, hmem⟩
  -- Step 2: Minimize Φ(A) = ∑ i, (A i).card ^ 2 over all independent partitions!
  let Good (A : Fin m → Finset α) : Prop :=
    (∀ i, M.Indep (A i : Set α)) ∧
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    Finset.univ.biUnion A = E
  let Φ (A : Fin m → Finset α) : ℕ := ∑ i : Fin m, (A i).card ^ 2
  have hex_val : ∃ v : ℕ, ∃ A : Fin m → Finset α, Good A ∧ Φ A = v :=
    ⟨Φ A1, A1, ⟨hA1_ind, hA1_disj, hA1_cov⟩, rfl⟩
  let v₀ := Nat.find hex_val
  rcases Nat.find_spec hex_val with ⟨A, ⟨hA_ind, hA_disj, hA_cov⟩, hΦ⟩
  refine ⟨A, hA_ind, hA_disj, hA_cov, fun i j => ?_⟩
  by_contra hnot
  have hlt : (A j).card + 1 < (A i).card := by omega
  have hij : i ≠ j := fun h => by subst h; omega
  have hlt_enc : ((A j : Finset α) : Set α).encard < ((A i : Finset α) : Set α).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (show (A j).card < (A i).card by omega)
  obtain ⟨e, heI, heInd⟩ := (hA_ind j).augment (hA_ind i) hlt_enc
  have he_in_i : e ∈ A i := Finset.mem_coe.mp heI.1
  have he_not_j : e ∉ A j := fun h => heI.2 (Finset.mem_coe.mpr h)
  let A' : Fin m → Finset α := fun k =>
    if k = i then (A i).erase e else if k = j then insert e (A j) else A k
  have hA'_good : Good A' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hki : k = i
      · subst hki; simp only [A', ↓reduceIte]
        exact (hA_ind k).subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      · by_cases hkj : k = j
        · subst hkj; simp only [A', hki, ↓reduceIte, Finset.coe_insert]; exact heInd
        · simp only [A', hki, hkj, ↓reduceIte]; exact hA_ind k
    · intro k1 k2 hne
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hmemA : ∀ k, x ∈ A' k → (x = e ∧ k = j) ∨ (x ≠ e ∧ x ∈ A k) := by
        intro k hk
        by_cases hki : k = i
        · subst hki; simp only [A', ↓reduceIte, Finset.mem_erase] at hk
          exact Or.inr ⟨hk.1, hk.2⟩
        · by_cases hkj : k = j
          · subst hkj; simp only [A', hki, ↓reduceIte, Finset.mem_insert] at hk
            rcases hk with rfl | hxAj
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨fun h => he_not_j (h ▸ hxAj), hxAj⟩
          · simp only [A', hki, hkj, ↓reduceIte] at hk
            exact Or.inr ⟨fun h => Finset.disjoint_left.mp (hA_disj hki) (h ▸ hk) he_in_i, hk⟩
      rcases hmemA k1 hx1 with ⟨rfl, rfl⟩ | ⟨hne1, h1⟩
      · rcases hmemA k2 hx2 with ⟨_, rfl⟩ | ⟨hne2, _⟩
        · exact hne rfl
        · exact hne2 rfl
      · rcases hmemA k2 hx2 with ⟨rfl, _⟩ | ⟨_, h2⟩
        · exact hne1 rfl
        · exact Finset.disjoint_left.mp (hA_disj hne) h1 h2
    · rw [← hA_cov]; ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hki : k = i
        · subst hki; simp only [A', ↓reduceIte, Finset.mem_erase] at hk; exact ⟨k, hk.2⟩
        · by_cases hkj : k = j
          · subst hkj; simp only [A', hki, ↓reduceIte, Finset.mem_insert] at hk
            rcases hk with rfl | hxAj; exact ⟨i, he_in_i⟩; exact ⟨k, hxAj⟩
          · simp only [A', hki, hkj, ↓reduceIte] at hk; exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        by_cases hxe : x = e
        · subst hxe; exact ⟨j, by simp [A', hij.symm]⟩
        · by_cases hki : k = i
          · subst hki; exact ⟨k, by simp [A', hxe, hk]⟩
          · by_cases hkj : k = j
            · subst hkj; exact ⟨k, by simp [A', hki, hk]⟩
            · exact ⟨k, by simp [A', hki, hkj, hk]⟩
  -- Check Φ A' < Φ A!
  have hΦ_lt : Φ A' < Φ A := by
    have hsplit : ∀ f : Fin m → ℕ, ∑ k : Fin m, f k =
        f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]; omega
    simp only [Φ]
    rw [hsplit (fun k => (A' k).card ^ 2), hsplit (fun k => (A k).card ^ 2)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (A' k).card ^ 2 =
        ∑ k ∈ (Finset.univ.erase i).erase j, (A k).card ^ 2 := by
      apply Finset.sum_congr rfl; intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [A', hki, hkj]
    rw [hrest]
    have hci : (A' i).card = (A i).card - 1 := by
      simp only [A', ↓reduceIte, Finset.card_erase_of_mem he_in_i]
    have hcj : (A' j).card = (A j).card + 1 := by
      simp only [A', hij.symm, ↓reduceIte, Finset.card_insert_of_notMem he_not_j]
    rw [hci, hcj]
    have ha : (A i).card ≥ 1 := Finset.card_pos.mpr ⟨e, he_in_i⟩
    have hsq : ((A i).card - 1) ^ 2 + ((A j).card + 1) ^ 2 < (A i).card ^ 2 + (A j).card ^ 2 := by
      zify [ha]; nlinarith
    omega
  exact Nat.find_min hex_val (hΦ ▸ hΦ_lt) ⟨A', hA'_good, rfl⟩

/-- Rank-2 common colouring: if `M, N` have rank `2` on `E` of size `2 m` (`m ≥ 1`), each
partitionable into `m` bases, then `E` partitions into `m` common bases. -/
lemma common_base_partition_rank_two {M N : Matroid α} [M.Finite] [N.Finite] (E : Finset α)
    (hEM : M.E = (E : Set α)) (hEN : N.E = (E : Set α))
    (hrM : rank M = 2) (hrN : rank N = 2)
    {m : ℕ} (hm : 0 < m)
    (hpartM : ∃ A : Fin m → Finset α, (∀ i, M.IsBase (A i : Set α)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = E)
    (hpartN : ∃ B : Fin m → Finset α, (∀ i, N.IsBase (B i : Set α)) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = E) :
    ∃ C : Fin m → Finset α,
      (∀ i, M.IsBase (C i : Set α) ∧ N.IsBase (C i : Set α)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      Finset.univ.biUnion C = E := by
  classical
  -- Neither M nor N has any loops!
  have hM_nl : ∀ e ∈ E, M.IsNonloop e := by
    intro e he; rcases hpartM with ⟨A, hAb, _, hAc⟩
    rcases Finset.mem_biUnion.mp (hAc.symm ▸ he) with ⟨i, _, hi⟩
    exact (hAb i).indep.isNonloop_of_mem (Finset.mem_coe.mpr hi)
  have hN_nl : ∀ e ∈ E, N.IsNonloop e := by
    intro e he; rcases hpartN with ⟨B, hBb, _, hBc⟩
    rcases Finset.mem_biUnion.mp (hBc.symm ▸ he) with ⟨i, _, hi⟩
    exact (hBb i).indep.isNonloop_of_mem (Finset.mem_coe.mpr hi)
  -- Parallel class of e in a loopless matroid: cl({e}) as a Finset α!
  let parM (e : α) : Finset α := E.filter (fun x => x ∈ M.closure {e})
  let parN (e : α) : Finset α := E.filter (fun x => x ∈ N.closure {e})
  have hpar_eq : ∀ {K : Matroid α} [K.Finite], K.E = (E : Set α) → (∀ e ∈ E, K.IsNonloop e) →
      ∀ x ∈ E, ∀ y ∈ E, (x ∈ K.closure {y} ↔ K.closure {x} = K.closure {y}) := by
    intro K _ hEK hKnl x hx y hy
    constructor
    · intro hxy
      have hx1 : rk K {x} = 1 := rk_singleton_eq_one_iff.mpr (hKnl x hx)
      have hy1 : rk K {y} = 1 := rk_singleton_eq_one_iff.mpr (hKnl y hy)
      have hsub : K.closure {x} ⊆ K.closure {y} := K.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr hxy)
      have hr1 : rk K (K.closure {x}) = 1 := by simp only [rk, Matroid.eRk_closure_eq]; exact hx1
      have hr2 : rk K (K.closure {y}) = 1 := by simp only [rk, Matroid.eRk_closure_eq]; exact hy1
      have heq := closure_eq_closure_of_subset_of_rk_ge (M := K) hsub (by omega)
      simpa using heq
    · intro heq
      rw [← heq]
      exact K.mem_closure_self x (hEK.symm ▸ Finset.mem_coe.mpr hx)
  -- Two distinct elements x, y ∈ E form a base of K (rank 2, no loops) iff parK x ≠ parK y!
  have hpair_base : ∀ {K : Matroid α} [K.Finite], K.E = (E : Set α) → rank K = 2 →
      (∀ e ∈ E, K.IsNonloop e) →
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
        (K.IsBase (({x, y} : Finset α) : Set α) ↔
          E.filter (fun z => z ∈ K.closure {x}) ≠ E.filter (fun z => z ∈ K.closure {y})) := by
    intro K _ hEK hrK hKnl x hx y hy hxy
    constructor
    · intro hb heq
      have hy_mem : y ∈ E.filter (fun z => z ∈ K.closure {y}) :=
        Finset.mem_filter.mpr ⟨hy, K.mem_closure_self y (hEK.symm ▸ Finset.mem_coe.mpr hy)⟩
      rw [← heq] at hy_mem
      have hy_clx : y ∈ K.closure {x} := (Finset.mem_filter.mp hy_mem).2
      have hr2 : rk K (({x, y} : Finset α) : Set α) = 2 := by
        rw [rk_eq_card_of_indep hb.indep, Finset.card_pair hxy]
      have hr1 : rk K (insert y ({x} : Set α)) = rk K {x} := rk_insert_eq_of_mem_closure hy_clx
      have hx1 : rk K {x} = 1 := rk_singleton_eq_one_iff.mpr (hKnl x hx)
      have hpair_eq : (({x, y} : Finset α) : Set α) = insert y ({x} : Set α) := by
        ext z; simp [or_comm]
      rw [hpair_eq, hr1, hx1] at hr2; omega
    · intro hne
      have hy_not : y ∉ K.closure {x} := by
        intro hy_cl
        apply hne
        have heq := (hpar_eq hEK hKnl y hy x hx).mp hy_cl
        ext z; simp only [Finset.mem_filter, heq]
      have hx_ind : K.Indep ({x} : Set α) := (hKnl x hx).indep
      have hpair_ind : K.Indep (({x, y} : Finset α) : Set α) := by
        have hpair_eq : (({x, y} : Finset α) : Set α) = insert y ({x} : Set α) := by ext z; simp [or_comm]
        rw [hpair_eq]
        exact (hx_ind.insert_indep_iff_of_notMem (Set.notMem_singleton_iff.mpr hxy.symm)).mpr
          ⟨hEK.symm ▸ Finset.mem_coe.mpr hy, hy_not⟩
      rw [isBase_iff_indep_ncard ({x, y} : Finset α).finite_toSet, Set.ncard_coe_finset,
        Finset.card_pair hxy, hrK]
      exact ⟨hpair_ind, rfl⟩
  -- Parallel class degrees are at most m (each base takes at most 1 element from each parallel class)!
  have hdeg_le : ∀ {K : Matroid α} [K.Finite], K.E = (E : Set α) → rank K = 2 →
      (∀ e ∈ E, K.IsNonloop e) →
      (∃ A : Fin m → Finset α, (∀ i, K.IsBase (A i : Set α)) ∧
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = E) →
      ∀ P : Finset α, (E.filter (fun e => E.filter (fun z => z ∈ K.closure {e}) = P)).card ≤ m := by
    intro K _ hEK hrK hKnl ⟨A, hAb, hAd, hAc⟩ P
    let S := E.filter (fun e => E.filter (fun z => z ∈ K.closure {e}) = P)
    have hbi : Finset.univ.biUnion (fun i : Fin m => S ∩ A i) = S := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨_, heS, _⟩ => heS, fun heS =>
        let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hAc.symm ▸ (Finset.mem_filter.mp heS).1); ⟨i, heS, hi⟩⟩
    have hdj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun i => S ∩ A i) :=
      fun i1 _ i2 _ hne => (hAd hne).mono Finset.inter_subset_right Finset.inter_subset_right
    change S.card ≤ m
    rw [← hbi, Finset.card_biUnion hdj]
    have hle1 : ∀ i : Fin m, (S ∩ A i).card ≤ 1 := by
      intro i
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      by_contra hne
      have hxE : x ∈ E := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
      have hyE : y ∈ E := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).1
      have hxP : E.filter (fun z => z ∈ K.closure {x}) = P := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      have hyP : E.filter (fun z => z ∈ K.closure {y}) = P := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
      have hsub : ({x, y} : Finset α) ⊆ A i :=
        Finset.insert_subset (Finset.mem_inter.mp hx).2 (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hy).2)
      have hbas : K.IsBase (({x, y} : Finset α) : Set α) := by
        rw [isBase_iff_indep_ncard ({x, y} : Finset α).finite_toSet, Set.ncard_coe_finset,
          Finset.card_pair hne, hrK]
        exact ⟨(hAb i).indep.subset (Finset.coe_subset.mpr hsub), rfl⟩
      exact ((hpair_base hEK hrK hKnl x hxE y hyE hne).mp hbas) (hxP.trans hyP.symm)
    calc ∑ i : Fin m, (S ∩ A i).card ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hle1 i
      _ = m := by simp
  -- Build FinBipartite on parallel classes of M and N with edge set E!
  let L := Finset α
  let R := Finset α
  let Bip : FinBipartite L R α := { left := parM, right := parN }
  have hdegL : ∀ u : L, Bip.degL E u ≤ m := hdeg_le hEM hrM hM_nl hpartM
  have hdegR : ∀ v : R, Bip.degR E v ≤ m := hdeg_le hEN hrN hN_nl hpartN
  obtain ⟨col, hprop, heq_card⟩ := FinBipartite.equitable_bipartite_edge_coloring Bip hm E hdegL hdegR
  -- E has size 2 * m, so every colour class has size 2!
  have hEcard : E.card = 2 * m := by
    rcases hpartM with ⟨A, hAb, hAd, hAc⟩
    rw [← hAc, Finset.card_biUnion (fun i _ j _ hne => hAd hne)]
    have : ∀ i : Fin m, (A i).card = 2 := fun i => by rw [card_eq_rank_of_isBase (hAb i), hrM]
    simp [this, mul_comm]
  let C : Fin m → Finset α := fun i => E.filter (fun e => col e = i)
  have hC_disj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij; rw [Finset.disjoint_left]; intro e hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have hC_cov : Finset.univ.biUnion C = E := by ext e; simp [C]
  have hC_card : ∀ i : Fin m, (C i).card = 2 := by
    have hsum : ∑ j : Fin m, (C j).card = 2 * m := by
      rw [← Finset.card_biUnion (fun i _ j _ hne => hC_disj hne), hC_cov, hEcard]
    intro i
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle2 : ∀ j : Fin m, (C j).card ≤ 2 := fun j => by have := heq_card j i; change ∀ i j, (C i).card ≤ (C j).card + 1 at heq_card; have := heq_card j i; omega
      have hsum_lt := Finset.sum_lt_sum (fun j _ => hle2 j) ⟨i, Finset.mem_univ i, hlt⟩
      simp [mul_comm] at hsum_lt; omega
    · have hge2 : ∀ j : Fin m, 2 ≤ (C j).card := fun j => by have := heq_card i j; change ∀ i j, (C i).card ≤ (C j).card + 1 at heq_card; have := heq_card i j; omega
      have hsum_gt := Finset.sum_lt_sum (fun j _ => hge2 j) ⟨i, Finset.mem_univ i, hgt⟩
      simp [mul_comm] at hsum_gt; omega
  refine ⟨C, fun i => ?_, hC_disj, hC_cov⟩
  rcases Finset.card_eq_two.mp (hC_card i) with ⟨x, y, hxy, hCi⟩
  have hxE : x ∈ E := (Finset.mem_filter.mp (hCi.symm ▸ Finset.mem_insert_self x {y})).1
  have hyE : y ∈ E := (Finset.mem_filter.mp (hCi.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
  have hcx : col x = i := by
    have h : x ∈ C i := by simp [hCi]
    have ht := (Finset.mem_filter.mp h).2; exact ht
  have hcy : col y = i := by
    have h : y ∈ C i := by simp [hCi]
    have ht := (Finset.mem_filter.mp h).2; exact ht
  have hpr := hprop x hxE y hyE hxy
  rw [hCi]
  exact ⟨(hpair_base hEM hrM hM_nl x hxE y hyE hxy).mpr (fun h => hpr.1 h (hcx.trans hcy.symm)),
         (hpair_base hEN hrN hN_nl x hxE y hyE hxy).mpr (fun h => hpr.2 h (hcx.trans hcy.symm))⟩

/-! ## Section 3–5: Equal-Rank Base Partitions in Rank `r ≥ 3` (`one`, `matching`, `third`) -/

section BasePartition

variable {M N : Matroid α} [M.Finite] [N.Finite] {E : Finset α} {m r : ℕ}

/-- A partition of `E` into `m` bases of `N`. -/
structure NPartition (N : Matroid α) (E : Finset α) (m : ℕ) where
  parts : Fin m → Finset α
  isBase : ∀ i, N.IsBase (parts i : Set α)
  disj : Pairwise (fun i j => Disjoint (parts i) (parts j))
  cover : Finset.univ.biUnion parts = E

lemma NPartition.subset_E (P : NPartition N E m) (i : Fin m) : P.parts i ⊆ E := by
  exact (Finset.subset_biUnion_of_mem P.parts (Finset.mem_univ i)).trans P.cover.subset

lemma NPartition.card_part (P : NPartition N E m) (hrN : rank N = r) (i : Fin m) :
    (P.parts i).card = r := by
  rw [card_eq_rank_of_isBase (P.isBase i), hrN]

/-- Swap `x ∈ P.parts i` and `y ∈ P.parts j` (`i ≠ j`) in an `NPartition`. -/
def NPartition.swap (P : NPartition N E m) {i j : Fin m} (hij : i ≠ j)
    {x y : α} (hx : x ∈ P.parts i) (hy : y ∈ P.parts j)
    (hi' : N.IsBase ((insert y ((P.parts i).erase x) : Finset α) : Set α))
    (hj' : N.IsBase ((insert x ((P.parts j).erase y) : Finset α) : Set α)) :
    NPartition N E m where
  parts := fun k =>
    if k = i then insert y ((P.parts i).erase x)
    else if k = j then insert x ((P.parts j).erase y)
    else P.parts k
  isBase := by
    intro k
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte]; exact hi'
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte]; exact hj'
      · simp [hki, hkj, P.isBase k]
  disj := by
    intro k1 k2 hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hclass : ∀ k, z ∈ (if k = i then insert y ((P.parts i).erase x)
        else if k = j then insert x ((P.parts j).erase y) else P.parts k) →
        (z = y ∧ k = i) ∨ (z = x ∧ k = j) ∨ (z ≠ x ∧ z ≠ y ∧ z ∈ P.parts k) := by
      intro k hk
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hk
        rcases hk with rfl | ⟨hzx, hzi⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨hzx, fun h => Finset.disjoint_left.mp (P.disj hij) hzi (h ▸ hy), hzi⟩)
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hk
          rcases hk with rfl | ⟨hzy, hzj⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨fun h => Finset.disjoint_left.mp (P.disj hij) (h ▸ hx) hzj, hzy, hzj⟩)
        · simp only [hki, hkj, ↓reduceIte] at hk
          exact Or.inr (Or.inr ⟨fun h => Finset.disjoint_left.mp (P.disj hki) hk (h ▸ hx),
            fun h => Finset.disjoint_left.mp (P.disj hkj) hk (h ▸ hy), hk⟩)
    rcases hclass k1 hz1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hnx, hny, h1⟩
    · rcases hclass k2 hz2 with ⟨_, rfl⟩ | ⟨hxy, _⟩ | ⟨_, hny, _⟩
      · exact hne rfl
      · exact Finset.disjoint_left.mp (P.disj hij) (hxy ▸ hx) hy
      · exact hny rfl
    · rcases hclass k2 hz2 with ⟨hxy, _⟩ | ⟨_, rfl⟩ | ⟨hnx, _, _⟩
      · exact Finset.disjoint_left.mp (P.disj hij) hx (hxy ▸ hy)
      · exact hne rfl
      · exact hnx rfl
    · rcases hclass k2 hz2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, h2⟩
      · exact hny rfl
      · exact hnx rfl
      · exact Finset.disjoint_left.mp (P.disj hne) h1 h2
  cover := by
    refine Eq.trans ?_ P.cover
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hk
        rcases hk with rfl | ⟨_, hzi⟩; exact ⟨j, hy⟩; exact ⟨k, hzi⟩
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hk
          rcases hk with rfl | ⟨_, hzj⟩; exact ⟨i, hx⟩; exact ⟨k, hzj⟩
        · simp only [hki, hkj, ↓reduceIte] at hk; exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hzx : z = x
      · subst hzx; exact ⟨j, by simp [hij.symm]⟩
      · by_cases hzy : z = y
        · subst hzy; exact ⟨i, by simp⟩
        · by_cases hki : k = i
          · subst hki; exact ⟨k, by simp [hzx, hk]⟩
          · by_cases hkj : k = j
            · subst hkj; exact ⟨k, by simp [hki, hzy, hk]⟩
            · exact ⟨k, by simp [hki, hkj, hk]⟩

/-- Symmetric basis exchange for Finsets of `N`: for disjoint bases `X, Y` of `N` and `x ∈ X`,
there exists `y ∈ Y` such that `insert y (X.erase x)` and `insert x (Y.erase y)` are both bases of `N`. -/
lemma exists_allowed_partner {X Y : Finset α} (hX : N.IsBase (X : Set α)) (hY : N.IsBase (Y : Set α))
    (hdj : Disjoint X Y) {x : α} (hx : x ∈ X) :
    ∃ y ∈ Y,
      N.IsBase ((insert y (X.erase x) : Finset α) : Set α) ∧
      N.IsBase ((insert x (Y.erase y) : Finset α) : Set α) := by
  have hx' : x ∈ (X : Set α) \ (Y : Set α) := ⟨Finset.mem_coe.mpr hx, fun h => Finset.disjoint_left.mp hdj hx (Finset.mem_coe.mp h)⟩
  obtain ⟨y, hy, h1, h2⟩ := symmetric_basis_exchange hX hY hx'.1
  have hyY : y ∈ Y := Finset.mem_coe.mp hy
  refine ⟨y, hyY, ?_, ?_⟩
  · simpa [Finset.coe_insert, Finset.coe_erase] using h1
  · simpa [Finset.coe_insert, Finset.coe_erase] using h2

/-! ### Paving Hyperplane Geometry (rank `r ≥ 3`) -/

/-- In a paving matroid `M` of rank `r ≥ 1`, an `r`-subset `A ⊆ M.E` is a base iff it is independent;
if it is NOT a base ("bad"), then `rk M A = r - 1` and for every `a ∈ A`, `M.closure (A.erase a) = M.closure A`. -/
lemma paving_bad_rk_and_closure (hMpav : IsPaving M) (hrM : rank M = r) (hr1 : 1 ≤ r)
    {A : Finset α} (hAE : (A : Set α) ⊆ M.E) (hAcard : A.card = r)
    (hbad : ¬ M.IsBase (A : Set α)) :
    rk M (A : Set α) = r - 1 ∧ ∀ a ∈ A, M.closure ((A.erase a : Finset α) : Set α) = M.closure (A : Set α) := by
  have hnot_ind : ¬ M.Indep (A : Set α) := fun hI =>
    hbad ((isBase_iff_indep_ncard A.finite_toSet).mpr ⟨hI, by rw [Set.ncard_coe_finset, hAcard, hrM]⟩)
  have hrk_lt : rk M (A : Set α) < r := by
    have hle := rk_le_card (M := M) A
    by_contra hge
    have heq : rk M (A : Set α) = A.card := by omega
    exact hnot_ind ((indep_iff_rk_eq_ncard A.finite_toSet hAE).mpr (by rw [Set.ncard_coe_finset]; exact heq))
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases hAne with ⟨a₀, ha₀⟩
  have her_ind : ∀ a ∈ A, M.Indep ((A.erase a : Finset α) : Set α) := fun a ha =>
    hMpav (A.erase a) ((Finset.coe_subset.mpr (Finset.erase_subset a A)).trans hAE)
      (by rw [Finset.card_erase_of_mem ha, hAcard, hrM]; omega)
  have hrk_ge : r - 1 ≤ rk M (A : Set α) := by
    calc r - 1 = (A.erase a₀).card := by rw [Finset.card_erase_of_mem ha₀, hAcard]
      _ = rk M ((A.erase a₀ : Finset α) : Set α) := (rk_eq_card_of_indep (her_ind a₀ ha₀)).symm
      _ ≤ rk M (A : Set α) := rk_mono (Finset.coe_subset.mpr (Finset.erase_subset a₀ A))
  have hrk_eq : rk M (A : Set α) = r - 1 := by omega
  refine ⟨hrk_eq, fun a ha => ?_⟩
  apply closure_eq_closure_of_subset_of_rk_ge (Finset.coe_subset.mpr (Finset.erase_subset a A))
  rw [hrk_eq, rk_eq_card_of_indep (her_ind a ha), Finset.card_erase_of_mem ha, hAcard]

/-- In a paving matroid `M` of rank `r`, an `(r - 1)`-subset `I ⊆ M.E` is independent, its closure `H = cl(I)`
has rank `r - 1`, and for any `x ∈ M.E`, `insert x I` is a base of `M` iff `x ∉ cl(I)`. -/
lemma paving_insert_isBase_iff (hMpav : IsPaving M) (hrM : rank M = r) (hr1 : 1 ≤ r)
    {I : Finset α} (hIE : (I : Set α) ⊆ M.E) (hIcard : I.card = r - 1)
    {x : α} (hxE : x ∈ M.E) :
    M.IsBase ((insert x I : Finset α) : Set α) ↔ x ∉ M.closure (I : Set α) := by
  have hIind : M.Indep (I : Set α) := hMpav I hIE (by rw [hIcard, hrM]; omega)
  constructor
  · intro hb hxcl
    by_cases hxI : x ∈ I
    · have hcard : (insert x I).card = r - 1 := by rw [Finset.insert_eq_of_mem hxI, hIcard]
      have hcard' : (insert x I).card = r := by rw [card_eq_rank_of_isBase hb, hrM]
      omega
    · exact ((hIind.insert_indep_iff_of_notMem (Finset.mem_coe.not.mpr hxI)).mp
        (Finset.coe_insert x I ▸ hb.indep)).2 hxcl
  · intro hxnot
    have hxI : x ∉ I := fun h => hxnot (M.subset_closure (I : Set α) hIE (Finset.mem_coe.mpr h))
    rw [isBase_iff_indep_ncard (insert x I).finite_toSet, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem hxI, hIcard, hrM, Finset.coe_insert]
    exact ⟨(hIind.insert_indep_iff_of_notMem (Finset.mem_coe.not.mpr hxI)).mpr ⟨hxE, hxnot⟩, by omega⟩

/-- Two distinct rank-`(r - 1)` flats in a paving matroid `M` of rank `r` intersect in at most `r - 2` elements! -/
lemma paving_distinct_hyperplanes_inter_le (hMpav : IsPaving M) (hrM : rank M = r) (hr2 : 2 ≤ r)
    {H₁ H₂ : Set α} (hH₁ : M.IsFlat H₁) (hH₂ : M.IsFlat H₂)
    (hr1 : rk M H₁ = r - 1) (hr2' : rk M H₂ = r - 1) (hne : H₁ ≠ H₂)
    (S : Finset α) (hS1 : (S : Set α) ⊆ H₁) (hS2 : (S : Set α) ⊆ H₂) :
    S.card ≤ r - 2 := by
  by_contra hgt
  have hge : r - 1 ≤ S.card := by omega
  obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq hge
  have hIE : (I : Set α) ⊆ M.E := (Finset.coe_subset.mpr hIS).trans (hS1.trans hH₁.subset_ground)
  have hIind : M.Indep (I : Set α) := hMpav I hIE (by rw [hIcard, hrM]; omega)
  have hIrk : rk M (I : Set α) = r - 1 := by rw [rk_eq_card_of_indep hIind, hIcard]
  have hcl1 : M.closure (I : Set α) = H₁ := by
    have := closure_eq_closure_of_subset_of_rk_ge (M := M) ((Finset.coe_subset.mpr hIS).trans hS1) (by omega)
    rwa [hH₁.closure] at this
  have hcl2 : M.closure (I : Set α) = H₂ := by
    have := closure_eq_closure_of_subset_of_rk_ge (M := M) ((Finset.coe_subset.mpr hIS).trans hS2) (by omega)
    rwa [hH₂.closure] at this
  exact hne (hcl1.symm.trans hcl2)

/-- For a base `B` of `M` (rank `r ≥ 2`) and distinct `b₁, b₂ ∈ B`, the hyperplanes `cl(B \ {b₁})`
and `cl(B \ {b₂})` are distinct and their portions outside `B` are disjoint! -/
lemma paving_base_hyperplanes_disjoint_outside (hMpav : IsPaving M) (hrM : rank M = r) (hr2 : 2 ≤ r)
    {B : Finset α} (hB : M.IsBase (B : Set α)) {b₁ b₂ : α}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hne : b₁ ≠ b₂) :
    M.closure ((B.erase b₁ : Finset α) : Set α) ≠ M.closure ((B.erase b₂ : Finset α) : Set α) ∧
    ∀ x : α, x ∉ B → x ∈ M.closure ((B.erase b₁ : Finset α) : Set α) →
      x ∉ M.closure ((B.erase b₂ : Finset α) : Set α) := by
  have hBcard : B.card = r := by rw [card_eq_rank_of_isBase hB, hrM]
  have hBE : (B : Set α) ⊆ M.E := hB.subset_ground
  have hb₁_not : b₁ ∉ M.closure ((B.erase b₁ : Finset α) : Set α) := by
    have h1 := (paving_insert_isBase_iff hMpav hrM (by omega)
      ((Finset.coe_subset.mpr (Finset.erase_subset b₁ B)).trans hBE)
      (by rw [Finset.card_erase_of_mem hb₁, hBcard]) (hBE (Finset.mem_coe.mpr hb₁))).mp
    rw [Finset.insert_erase hb₁] at h1
    exact h1 hB
  have hb₁_in2 : b₁ ∈ M.closure ((B.erase b₂ : Finset α) : Set α) :=
    M.subset_closure _ ((Finset.coe_subset.mpr (Finset.erase_subset b₂ B)).trans hBE)
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hb₁⟩))
  have hneq : M.closure ((B.erase b₁ : Finset α) : Set α) ≠ M.closure ((B.erase b₂ : Finset α) : Set α) :=
    fun h => hb₁_not (h ▸ hb₁_in2)
  refine ⟨hneq, fun x hxB hx1 hx2 => ?_⟩
  let S : Finset α := insert x ((B.erase b₁).erase b₂)
  have hx_not : x ∉ (B.erase b₁).erase b₂ := fun h => hxB (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
  have hScard : S.card = r - 1 := by
    have hb₂_in : b₂ ∈ B.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, hb₂⟩
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hb₂_in,
      Finset.card_erase_of_mem hb₁, hBcard]
    omega
  have hS1 : (S : Set α) ⊆ M.closure ((B.erase b₁ : Finset α) : Set α) := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
    · exact hx1
    · exact M.subset_closure _ ((Finset.coe_subset.mpr (Finset.erase_subset b₁ B)).trans hBE)
        (Finset.mem_coe.mpr (Finset.erase_subset _ _ hz'))
  have hS2 : (S : Set α) ⊆ M.closure ((B.erase b₂ : Finset α) : Set α) := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
    · exact hx2
    · exact M.subset_closure _ ((Finset.coe_subset.mpr (Finset.erase_subset b₂ B)).trans hBE)
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz').2).2⟩))
  have hr1 : rk M (M.closure ((B.erase b₁ : Finset α) : Set α)) = r - 1 := by
    rw [rk_closure]
    rw [rk_eq_card_of_indep (hB.indep.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))),
      Finset.card_erase_of_mem hb₁, hBcard]
  have hr22 : rk M (M.closure ((B.erase b₂ : Finset α) : Set α)) = r - 1 := by
    rw [rk_closure]
    rw [rk_eq_card_of_indep (hB.indep.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))),
      Finset.card_erase_of_mem hb₂, hBcard]
  have hle := paving_distinct_hyperplanes_inter_le hMpav hrM hr2
    (M.isFlat_closure _) (M.isFlat_closure _) hr1 hr22 hneq S hS1 hS2
  omega

/-- **Two-element repair observation**: If `A` is bad in `H = cl(A)` and `B` (disjoint from `A`, base of `N`)
has `|(B \ H)| = 2`, then swapping either `b ∈ B \ H` with an allowed partner `a ∈ A` makes BOTH parts good! -/
lemma paving_two_outside_repair (hMpav : IsPaving M) (hEM : M.E = (E : Set α))
    (hrM : rank M = r) (hrN : rank N = r) (hr3 : 3 ≤ r)
    {A B : Finset α} (hAN : N.IsBase (A : Set α)) (hBN : N.IsBase (B : Set α))
    (hdj : Disjoint A B) (hAE : A ⊆ E) (hBE : B ⊆ E)
    (hAbad : ¬ M.IsBase (A : Set α))
    (h2 : (B.filter (fun b => b ∉ M.closure (A : Set α))).card = 2) :
    ∃ a ∈ A, ∃ b ∈ B,
      N.IsBase ((insert b (A.erase a) : Finset α) : Set α) ∧
      N.IsBase ((insert a (B.erase b) : Finset α) : Set α) ∧
      M.IsBase ((insert b (A.erase a) : Finset α) : Set α) ∧
      M.IsBase ((insert a (B.erase b) : Finset α) : Set α) := by
  classical
  have hAcard : A.card = r := by rw [card_eq_rank_of_isBase hAN, hrN]
  have hBcard : B.card = r := by rw [card_eq_rank_of_isBase hBN, hrN]
  have hAM : (A : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr hAE
  have hBM : (B : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr hBE
  rcases paving_bad_rk_and_closure hMpav hrM (by omega) hAM hAcard hAbad with ⟨hArk, hAcl⟩
  rcases Finset.card_eq_two.mp h2 with ⟨b₁, b₂, hbne, hfilt⟩
  have hb₁_mem : b₁ ∈ B.filter (fun b => b ∉ M.closure (A : Set α)) := by rw [hfilt]; exact Finset.mem_insert_self _ _
  have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁_mem).1
  have hb₁_notH : b₁ ∉ M.closure (A : Set α) := (Finset.mem_filter.mp hb₁_mem).2
  have hb₂_mem : b₂ ∈ B.filter (fun b => b ∉ M.closure (A : Set α)) := by
    rw [hfilt]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp hb₂_mem).1
  have hb₂_notH : b₂ ∉ M.closure (A : Set α) := (Finset.mem_filter.mp hb₂_mem).2
  obtain ⟨a, haA, hBN', hAN'⟩ := exists_allowed_partner hBN hAN hdj.symm hb₁B
  refine ⟨a, haA, b₁, hb₁B, hAN', hBN', ?_, ?_⟩
  · -- A - a + b₁ is a base of M because b₁ ∉ cl(A) = cl(A - a)!
    rw [paving_insert_isBase_iff hMpav hrM (by omega)
      ((Finset.coe_subset.mpr (Finset.erase_subset a A)).trans hAM)
      (by rw [Finset.card_erase_of_mem haA, hAcard]) (hBM (Finset.mem_coe.mpr hb₁B)),
      hAcl a haA]
    exact hb₁_notH
  · -- B - b₁ + a has r - 1 elements in H = cl(A) and b₂ ∉ H, so it is a base of M!
    have hB'_subH : ((insert a (B.erase b₁)).erase b₂ : Set α) ⊆ M.closure (A : Set α) := by
      intro x hx
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hx) with ⟨hxb₂, hx'⟩
      rcases Finset.mem_insert.mp hx' with rfl | hxer
      · exact M.subset_closure _ hAM (Finset.mem_coe.mpr haA)
      · rcases Finset.mem_erase.mp hxer with ⟨hxb₁, hxB⟩
        by_contra hxnotH
        have : x ∈ ({b₁, b₂} : Finset α) := by
          rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hxB, hxnotH⟩
        rcases Finset.mem_insert.mp this with rfl | h2'
        · exact hxb₁ rfl
        · exact hxb₂ (Finset.mem_singleton.mp h2')
    have hb₂_in : b₂ ∈ insert a (B.erase b₁) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbne.symm, hb₂B⟩)
    have hB'card : (insert a (B.erase b₁)).card = r := by rw [card_eq_rank_of_isBase hBN', hrN]
    have hS_card : ((insert a (B.erase b₁)).erase b₂).card = r - 1 := by
      rw [Finset.card_erase_of_mem hb₂_in, hB'card]
    have hS_ind : M.Indep (((insert a (B.erase b₁)).erase b₂ : Finset α) : Set α) :=
      hMpav _ ((Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans
        (Finset.coe_insert a _ ▸ Set.insert_subset (hAM (Finset.mem_coe.mpr haA))
          ((Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hBM))) (by rw [hS_card, hrM]; omega)
    have hcl_eq : M.closure (((insert a (B.erase b₁)).erase b₂ : Finset α) : Set α) = M.closure (A : Set α) := by
      have h1 := closure_eq_closure_of_subset_of_rk_ge (M := M) hB'_subH (by
        rw [show rk M (M.closure (A : Set α)) = rk M (A : Set α) by simp only [rk, Matroid.eRk_closure_eq],
          hArk, rk_eq_card_of_indep hS_ind, hS_card])
      simpa using h1
    rw [← Finset.insert_erase hb₂_in, paving_insert_isBase_iff hMpav hrM (by omega)
      ((Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans
        (Finset.coe_insert a _ ▸ Set.insert_subset (hAM (Finset.mem_coe.mpr haA))
          ((Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hBM)))
      hS_card (hBM (Finset.mem_coe.mpr hb₂B)), hcl_eq]
    exact hb₂_notH

/-- Number of bad parts (parts of `P` that are not bases of `M`). -/
noncomputable abbrev badParts (M : Matroid α) (P : NPartition N E m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ¬ M.IsBase (P.parts i : Set α))

/-- A *separated pair* `(i, j)` in an `NPartition P`: `i` is the unique bad part, `j ≠ i`, and
`P.parts j` is disjoint from `M.closure (P.parts i)`. -/
def IsSeparated (M : Matroid α) (P : NPartition N E m) (i j : Fin m) : Prop :=
  badParts M P = {i} ∧ i ≠ j ∧ ∀ b ∈ P.parts j, b ∉ M.closure (P.parts i : Set α)

/-- **Lemma 3.1 (`one`)**: Assume `M` is paving, `rank M = rank N = r ≥ 3`, `m ≥ 3`, `M` and `N` each
partition into `m` bases on `E`, and there is NO common base partition. Then there exists an `NPartition P`
and indices `i, j : Fin m` forming a separated pair `(i, j)`. -/
theorem lemma_one (hMpav : IsPaving M) (hEM : M.E = (E : Set α)) (hEN : N.E = (E : Set α))
    (hrM : rank M = r) (hrN : rank N = r) (hr3 : 3 ≤ r) (hm3 : 3 ≤ m)
    (hpartM : ∃ A : Fin m → Finset α, (∀ i, M.IsBase (A i : Set α)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = E)
    (hpartN : Nonempty (NPartition N E m))
    (hno : ∀ P : NPartition N E m, (badParts M P).Nonempty) :
    ∃ (P : NPartition N E m) (i j : Fin m), IsSeparated M P i j := by
  classical
  -- Step 1: Show there exists an NPartition P with exactly ONE bad part!
  have hex_one : ∃ P : NPartition N E m, (badParts M P).card = 1 := by
    let hex_k : ∃ k : ℕ, ∃ P : NPartition N E m, (badParts M P).card = k :=
      ⟨(badParts M (Classical.choice hpartN)).card, Classical.choice hpartN, rfl⟩
    let k₀ := Nat.find hex_k
    rcases Nat.find_spec hex_k with ⟨P, hPk⟩
    have hk_pos : 0 < k₀ := lt_of_lt_of_eq (Finset.card_pos.mpr (hno P)) hPk
    by_cases hk1 : k₀ = 1
    · exact ⟨P, hPk.trans hk1⟩
    · exfalso
      have hk2 : 2 ≤ k₀ := by omega
      -- Helper: no two bad parts in a minimal-bad partition can have different hyperplanes!
      have hsame_H : ∀ (Q : NPartition N E m), (badParts M Q).card = k₀ →
          ∀ i ∈ badParts M Q, ∀ j ∈ badParts M Q,
            M.closure (Q.parts i : Set α) = M.closure (Q.parts j : Set α) := by
        intro Q hQk i hi j hj
        by_contra hne
        have hij : i ≠ j := fun h => hne (by rw [h])
        have hi_bad : ¬ M.IsBase (Q.parts i : Set α) := (Finset.mem_filter.mp hi).2
        have hj_bad : ¬ M.IsBase (Q.parts j : Set α) := (Finset.mem_filter.mp hj).2
        have hiE : (Q.parts i : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (Q.subset_E i)
        have hjE : (Q.parts j : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (Q.subset_E j)
        rcases paving_bad_rk_and_closure hMpav hrM (by omega) hiE (Q.card_part hrN i) hi_bad with ⟨_, hicl⟩
        -- Q.parts j cannot be contained in cl(Q.parts i), otherwise cl(Q.parts j) = cl(Q.parts i)!
        have hex_b : ∃ b ∈ Q.parts j, b ∉ M.closure (Q.parts i : Set α) := by
          by_contra hall; push Not at hall
          have hsub : (Q.parts j : Set α) ⊆ M.closure (Q.parts i : Set α) := fun z hz => hall z (Finset.mem_coe.mp hz)
          rcases paving_bad_rk_and_closure hMpav hrM (by omega) hiE (Q.card_part hrN i) hi_bad with ⟨hri, _⟩
          rcases paving_bad_rk_and_closure hMpav hrM (by omega) hjE (Q.card_part hrN j) hj_bad with ⟨hrj, _⟩
          have h1 := closure_eq_closure_of_subset_of_rk_ge (M := M) hsub (by
            rw [show rk M (M.closure (Q.parts i : Set α)) = rk M (Q.parts i : Set α) by simp only [rk, Matroid.eRk_closure_eq], hri, hrj])
          exact hne (by simpa using h1.symm)
        rcases hex_b with ⟨b, hbJ, hbnot⟩
        obtain ⟨a, haI, hJN', hIN'⟩ := exists_allowed_partner (Q.isBase j) (Q.isBase i) (Q.disj hij.symm) hbJ
        let Q' := Q.swap hij haI hbJ hIN' hJN'
        -- Now Q'.parts i is GOOD, and only j could remain bad, so badParts Q' ⊆ (badParts Q).erase i!
        have hi_good : M.IsBase (Q'.parts i : Set α) := by
          simp only [Q', NPartition.swap, ↓reduceIte]
          rw [paving_insert_isBase_iff hMpav hrM (by omega)
            ((Finset.coe_subset.mpr (Finset.erase_subset a _)).trans hiE)
            (by rw [Finset.card_erase_of_mem haI, Q.card_part hrN i]) (hjE (Finset.mem_coe.mpr hbJ)),
            hicl a haI]
          exact hbnot
        have hsub : badParts M Q' ⊆ (badParts M Q).erase i := by
          intro t ht
          have ht_bad := (Finset.mem_filter.mp ht).2
          have hti : t ≠ i := fun h => ht_bad (h ▸ hi_good)
          refine Finset.mem_erase.mpr ⟨hti, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩⟩
          by_cases htj : t = j
          · subst htj; exact hj_bad
          · simpa [Q', NPartition.swap, hti, htj] using ht_bad
        have hlt : (badParts M Q').card < k₀ := by
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi, hQk] at this; omega
        exact Nat.find_min hex_k hlt ⟨Q', rfl⟩
      -- Pick a bad part i₀ and let H = cl(P.parts i₀)!
      rcases hno P with ⟨i₀, hi₀⟩
      let H := M.closure (P.parts i₀ : Set α)
      -- Count elements of E outside H: since M partitions into m bases and each base has ≥ 1 element outside H,
      -- |(E \ H)| ≥ m!
      have hout_ge : m ≤ (E.filter (fun e => e ∉ H)).card := by
        rcases hpartM with ⟨A, hAb, hAd, hAc⟩
        have hbi : Finset.univ.biUnion (fun t : Fin m => (A t).filter (fun e => e ∉ H)) =
            E.filter (fun e => e ∉ H) := by
          rw [← hAc]; ext e; simp
        have hdj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
            (fun t => (A t).filter (fun e => e ∉ H)) :=
          fun t1 _ t2 _ hne => (hAd hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [← hbi, Finset.card_biUnion hdj]
        have hge1 : ∀ t : Fin m, 1 ≤ ((A t).filter (fun e => e ∉ H)).card := by
          intro t
          refine Finset.card_pos.mpr ?_
          by_contra hemp
          have hsub : (A t : Set α) ⊆ H := fun e he => by
            by_contra hnot; exact hemp ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp he, hnot⟩⟩
          have hr1 : rk M (A t : Set α) = r := by rw [rk_eq_card_of_indep (hAb t).indep, card_eq_rank_of_isBase (hAb t), hrM]
          have hrH : rk M H = r - 1 := by
            simp only [H, rk, Matroid.eRk_closure_eq]
            have hi₀E : (P.parts i₀ : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E i₀)
            exact (paving_bad_rk_and_closure hMpav hrM (by omega) hi₀E (P.card_part hrN i₀)
              (Finset.mem_filter.mp hi₀).2).1
          have hle := rk_mono (M := M) hsub
          omega
        calc m = ∑ _t : Fin m, 1 := by simp
          _ ≤ ∑ t : Fin m, ((A t).filter (fun e => e ∉ H)).card := Finset.sum_le_sum fun t _ => hge1 t
      -- Every bad part is contained in H (by hsame_H), so all ≥ m elements outside H live in the m - k₀ good parts!
      -- Since k₀ ≥ 2, m - k₀ < m, so by pigeonhole some good part j has ≥ 2 elements outside H!
      have hbad_in_H : ∀ i ∈ badParts M P, ((P.parts i).filter (fun e => e ∉ H)).card = 0 := by
        intro i hi
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hnot
        have hEq := hsame_H P hPk i hi i₀ hi₀
        have hiE : (P.parts i : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E i)
        apply hnot; unfold H; rw [← hEq]; exact M.subset_closure _ hiE (Finset.mem_coe.mpr he)
      have hsum_out : ∑ j ∈ Finset.univ \ badParts M P, ((P.parts j).filter (fun e => e ∉ H)).card =
          (E.filter (fun e => e ∉ H)).card := by
        have htot : ∑ j : Fin m, ((P.parts j).filter (fun e => e ∉ H)).card =
            (E.filter (fun e => e ∉ H)).card := by
          rw [← Finset.card_biUnion (fun i _ j _ hne =>
            (P.disj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          congr 1; conv => rhs; rw [← P.cover]
          ext e; simp
        rw [← htot, ← Finset.sum_sdiff (Finset.subset_univ (badParts M P))]
        have h0 : ∑ i ∈ badParts M P, ((P.parts i).filter (fun e => e ∉ H)).card = 0 :=
          Finset.sum_eq_zero hbad_in_H
        omega
      have hex_good2 : ∃ j ∉ badParts M P, 2 ≤ ((P.parts j).filter (fun e => e ∉ H)).card := by
        by_contra hno2; push Not at hno2
        have hle1 : ∀ j ∈ Finset.univ \ badParts M P, ((P.parts j).filter (fun e => e ∉ H)).card ≤ 1 := fun j hj => by
          have := hno2 j (Finset.mem_sdiff.mp hj).2; omega
        have hsum_le : (E.filter (fun e => e ∉ H)).card ≤ (Finset.univ \ badParts M P).card := by
          rw [← hsum_out]
          calc ∑ j ∈ Finset.univ \ badParts M P, ((P.parts j).filter (fun e => e ∉ H)).card
              ≤ ∑ _j ∈ Finset.univ \ badParts M P, 1 := Finset.sum_le_sum hle1
            _ = (Finset.univ \ badParts M P).card := by simp
        have hcard_sdiff : (Finset.univ \ badParts M P).card = m - k₀ := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hPk]
        omega
      rcases hex_good2 with ⟨j, hj_good, hj2⟩
      have hij : i₀ ≠ j := fun h => hj_good (h ▸ hi₀)
      -- Pick a second bad part i₁ ≠ i₀!
      have hex_i1 : ∃ i₁ ∈ badParts M P, i₁ ≠ i₀ := by
        by_contra hno1; push Not at hno1
        have hsub : badParts M P ⊆ {i₀} := fun t ht => Finset.mem_singleton.mpr (hno1 t ht)
        have := Finset.card_le_card hsub; simp at this; omega
      rcases hex_i1 with ⟨i₁, hi₁, hi₁_ne⟩
      -- Swap one of the ≥ 2 elements b ∈ P.parts j \ H into P.parts i₀!
      rcases Finset.card_pos.mp (show 0 < ((P.parts j).filter (fun e => e ∉ H)).card by omega) with ⟨b, hb⟩
      have hbJ : b ∈ P.parts j := (Finset.mem_filter.mp hb).1
      have hbnotH : b ∉ H := (Finset.mem_filter.mp hb).2
      obtain ⟨a, haI, hJN', hIN'⟩ := exists_allowed_partner (P.isBase j) (P.isBase i₀) (P.disj hij.symm) hbJ
      let P' := P.swap hij haI hbJ hIN' hJN'
      have hi₀E : (P.parts i₀ : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E i₀)
      have hjE : (P.parts j : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E j)
      rcases paving_bad_rk_and_closure hMpav hrM (by omega) hi₀E (P.card_part hrN i₀)
        (Finset.mem_filter.mp hi₀).2 with ⟨_, hi₀cl⟩
      have hi₀_good' : M.IsBase (P'.parts i₀ : Set α) := by
        simp only [P', NPartition.swap, ↓reduceIte]
        rw [paving_insert_isBase_iff hMpav hrM (by omega)
          ((Finset.coe_subset.mpr (Finset.erase_subset a _)).trans hi₀E)
          (by rw [Finset.card_erase_of_mem haI, P.card_part hrN i₀]) (hjE (Finset.mem_coe.mpr hbJ)),
          hi₀cl a haI]
        exact hbnotH
      by_cases hj_good' : M.IsBase (P'.parts j : Set α)
      · -- Both i₀ and j are good in P', strictly decreasing badParts.card!
        have hsub : badParts M P' ⊆ (badParts M P).erase i₀ := by
          intro t ht
          have ht_bad := (Finset.mem_filter.mp ht).2
          have hti : t ≠ i₀ := fun h => ht_bad (h ▸ hi₀_good')
          have htj : t ≠ j := fun h => ht_bad (h ▸ hj_good')
          refine Finset.mem_erase.mpr ⟨hti, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩⟩
          simpa [P', NPartition.swap, hti, htj] using ht_bad
        have hlt : (badParts M P').card < k₀ := by
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hi₀, hPk] at this; omega
        exact Nat.find_min hex_k hlt ⟨P', rfl⟩
      · -- P'.parts j is bad, so badParts M P' = insert j ((badParts M P).erase i₀) has card k₀!
        have hbad_eq : badParts M P' = insert j ((badParts M P).erase i₀) := by
          ext t; simp only [badParts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
          by_cases hti : t = i₀
          · subst hti; simp [hi₀_good', hij]
          · by_cases htj : t = j
            · subst htj; simp [hj_good']
            · simp [P', NPartition.swap, hti, htj]
        have hcardP' : (badParts M P').card = k₀ := by
          rw [hbad_eq, Finset.card_insert_of_notMem (fun h => hj_good (Finset.mem_erase.mp h).2),
            Finset.card_erase_of_mem hi₀, hPk]; omega
        -- But P'.parts j STILL contains a second element b₂ ∈ P.parts j \ H, so cl(P'.parts j) ≠ H = cl(P'.parts i₁)!
        have hi₁_bad' : i₁ ∈ badParts M P' := by
          rw [hbad_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hi₁_ne, hi₁⟩)
        have hj_bad' : j ∈ badParts M P' := by rw [hbad_eq]; exact Finset.mem_insert_self _ _
        have hEqH := hsame_H P' hcardP' j hj_bad' i₁ hi₁_bad'
        have hi₁_ne_j : i₁ ≠ j := fun h => hj_good (h ▸ hi₁)
        have hP'i1 : P'.parts i₁ = P.parts i₁ := by simp [P', NPartition.swap, hi₁_ne, hi₁_ne_j]
        rw [hP'i1, hsame_H P hPk i₁ hi₁ i₀ hi₀] at hEqH
        -- Find b₂ ≠ b in P.parts j \ H!
        have hex_b2 : ∃ b₂ ∈ (P.parts j).filter (fun e => e ∉ H), b₂ ≠ b := by
          by_contra hno2; push Not at hno2
          have hsub : (P.parts j).filter (fun e => e ∉ H) ⊆ {b} := fun x hx => Finset.mem_singleton.mpr (hno2 x hx)
          have := Finset.card_le_card hsub; simp at this; omega
        rcases hex_b2 with ⟨b₂, hb₂, hb₂ne⟩
        have hb₂_in' : b₂ ∈ P'.parts j := by
          simp only [P', NPartition.swap, hij.symm, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb₂ne, (Finset.mem_filter.mp hb₂).1⟩)
        have hb₂_cl : b₂ ∈ M.closure (P'.parts j : Set α) :=
          M.subset_closure _ (by rw [hEM]; exact Finset.coe_subset.mpr (P'.subset_E j)) (Finset.mem_coe.mpr hb₂_in')
        rw [hEqH] at hb₂_cl; exact (Finset.mem_filter.mp hb₂).2 hb₂_cl
  -- Step 2: Over all partitions P with a unique bad part i and all j ≠ i, maximize q = |(P.parts j \ cl(P.parts i))|!
  let Score (P : NPartition N E m) (i j : Fin m) : ℕ :=
    ((P.parts j).filter (fun b => b ∉ M.closure (P.parts i : Set α))).card
  have hex_q : ∃ q : ℕ, ∃ (P : NPartition N E m) (i j : Fin m),
      badParts M P = {i} ∧ i ≠ j ∧ Score P i j = q := by
    rcases hex_one with ⟨P, hP1⟩
    rcases Finset.card_eq_one.mp hP1 with ⟨i, hi⟩
    have hex_j : ∃ j : Fin m, i ≠ j := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have := congrArg Fin.val h; simp at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hex_j with ⟨j, hij⟩
    exact ⟨Score P i j, P, i, j, hi, hij, rfl⟩
  -- Every Score is bounded by r, so take the maximum!
  have hq_le_r : ∀ q, (∃ (P : NPartition N E m) (i j : Fin m),
      badParts M P = {i} ∧ i ≠ j ∧ Score P i j = q) → q ≤ r := by
    rintro q ⟨P, i, j, _, _, rfl⟩
    calc Score P i j ≤ (P.parts j).card := Finset.card_filter_le _ _
      _ = r := P.card_part hrN j
  -- Pick maximum q by Nat.find on (r - q)!
  have hex_gap : ∃ d : ℕ, ∃ (P : NPartition N E m) (i j : Fin m),
      badParts M P = {i} ∧ i ≠ j ∧ Score P i j + d = r := by
    rcases hex_q with ⟨q, P, i, j, h1, h2, h3⟩
    have hle := hq_le_r q ⟨P, i, j, h1, h2, h3⟩
    exact ⟨r - q, P, i, j, h1, h2, by omega⟩
  let d₀ := Nat.find hex_gap
  rcases Nat.find_spec hex_gap with ⟨P, i, j, hPbad, hij, hScore_gap⟩
  let q := Score P i j
  have hq_max : ∀ (Q : NPartition N E m) (i' j' : Fin m),
      badParts M Q = {i'} → i' ≠ j' → Score Q i' j' ≤ q := by
    intro Q i' j' h1 h2
    have hle : Score Q i' j' ≤ r := hq_le_r _ ⟨Q, i', j', h1, h2, rfl⟩
    by_contra hgt
    have hd_lt : r - Score Q i' j' < d₀ := by omega
    exact Nat.find_min hex_gap hd_lt ⟨Q, i', j', h1, h2, by omega⟩
  -- If q = r, (P, i, j) is already a separated pair!
  by_cases hqr : q = r
  · refine ⟨P, i, j, hPbad, hij, fun b hbB => ?_⟩
    have hcard_eq : ((P.parts j).filter (fun x => x ∉ M.closure (P.parts i : Set α))).card = (P.parts j).card := by
      rw [P.card_part hrN j]; exact hqr
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_eq.symm)
    have : b ∈ (P.parts j).filter (fun x => x ∉ M.closure (P.parts i : Set α)) := heq.symm ▸ hbB
    exact (Finset.mem_filter.mp this).2
  -- Otherwise derive a contradiction from q < r!
  exfalso
  let H := M.closure (P.parts i : Set α)
  have hi_bad : ¬ M.IsBase (P.parts i : Set α) := by
    have : i ∈ badParts M P := by rw [hPbad]; exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp this).2
  have hiE : (P.parts i : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E i)
  have hjE : (P.parts j : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E j)
  rcases paving_bad_rk_and_closure hMpav hrM (by omega) hiE (P.card_part hrN i) hi_bad with ⟨hri, hicl⟩
  -- First, q ≥ 2 by the outside-H count (≥ m elements outside H in m - 1 good parts)!
  have hq_ge2 : 2 ≤ q := by
    have hout_ge : m ≤ (E.filter (fun e => e ∉ H)).card := by
      rcases hpartM with ⟨A, hAb, hAd, hAc⟩
      have hbi : Finset.univ.biUnion (fun t : Fin m => (A t).filter (fun e => e ∉ H)) =
          E.filter (fun e => e ∉ H) := by rw [← hAc]; ext e; simp
      have hdj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun t => (A t).filter (fun e => e ∉ H)) :=
        fun t1 _ t2 _ hne => (hAd hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← hbi, Finset.card_biUnion hdj]
      have hge1 : ∀ t : Fin m, 1 ≤ ((A t).filter (fun e => e ∉ H)).card := by
        intro t; refine Finset.card_pos.mpr ?_; by_contra hemp
        have hsub : (A t : Set α) ⊆ H := fun e he => by
          by_contra hnot; exact hemp ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp he, hnot⟩⟩
        have hr1 : rk M (A t : Set α) = r := by rw [rk_eq_card_of_indep (hAb t).indep, card_eq_rank_of_isBase (hAb t), hrM]
        have hrH : rk M H = r - 1 := by simp only [H, rk, Matroid.eRk_closure_eq]; exact hri
        have := rk_mono (M := M) hsub; omega
      calc m = ∑ _t : Fin m, 1 := by simp
        _ ≤ ∑ t : Fin m, ((A t).filter (fun e => e ∉ H)).card := Finset.sum_le_sum fun t _ => hge1 t
    have hi_out0 : ((P.parts i).filter (fun e => e ∉ H)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hnot; exact hnot (M.subset_closure _ hiE (Finset.mem_coe.mpr he))
    have hsum_out : ∑ t ∈ Finset.univ.erase i, Score P i t = (E.filter (fun e => e ∉ H)).card := by
      have htot : ∑ t : Fin m, ((P.parts t).filter (fun e => e ∉ H)).card = (E.filter (fun e => e ∉ H)).card := by
        rw [← Finset.card_biUnion (fun t1 _ t2 _ hne => (P.disj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        congr 1; conv => rhs; rw [← P.cover]
        ext e; simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_out0, zero_add] at htot
      exact htot
    by_contra hlt2
    have hle1 : ∀ t ∈ Finset.univ.erase i, Score P i t ≤ 1 := fun t ht => by
      have := hq_max P i t hPbad (Finset.mem_erase.mp ht).1.symm; omega
    have hsum_le : (E.filter (fun e => e ∉ H)).card ≤ m - 1 := by
      rw [← hsum_out]
      calc ∑ t ∈ Finset.univ.erase i, Score P i t ≤ ∑ _t ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum hle1
        _ = m - 1 := by simp
    omega
  -- Second, q ≠ 2 by the two-element repair observation!
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    obtain ⟨a, haA, b, hbB, hAN', hBN', hAM', hBM'⟩ :=
      paving_two_outside_repair hMpav hEM hrM hrN hr3 (P.isBase i) (P.isBase j)
        (P.disj hij) (P.subset_E i) (P.subset_E j) hi_bad hq2
    let P' := P.swap hij haA hbB hAN' hBN'
    rcases hno P' with ⟨t, ht⟩
    have ht_bad := (Finset.mem_filter.mp ht).2
    have hti : t ≠ i := fun h => ht_bad (by subst h; simpa [P', NPartition.swap] using hAM')
    have htj : t ≠ j := fun h => ht_bad (by subst h; simpa [P', NPartition.swap, hij.symm] using hBM')
    have ht_badP : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P', NPartition.swap, hti, htj] using ht_bad⟩
    rw [hPbad] at ht_badP
    exact hti (Finset.mem_singleton.mp ht_badP)
  have hq_ge3 : 3 ≤ q := by omega
  have hq_lt_r : q < r := by omega
  -- For each b ∈ B \ H, pick an allowed partner a_b ∈ A; then A_b is good and B_b is bad in K_b = cl(B - b)!
  let Bout : Finset α := (P.parts j).filter (fun b => b ∉ H)
  have hBout_card : Bout.card = q := rfl
  have hBj_good : M.IsBase (P.parts j : Set α) := by
    by_contra hbad
    have : j ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩
    rw [hPbad] at this; exact hij (Finset.mem_singleton.mp this).symm
  have hex_ab : ∀ b, (hb : b ∈ Bout) → ∃ a, ∃ ha : a ∈ P.parts i,
      ∃ (hAN' : N.IsBase ((insert b ((P.parts i).erase a) : Finset α) : Set α))
        (hBN' : N.IsBase ((insert a ((P.parts j).erase b) : Finset α) : Set α)),
      let P' := P.swap hij ha (Finset.mem_filter.mp hb).1 hAN' hBN'
      badParts M P' = {j} ∧
      M.closure (P'.parts j : Set α) = M.closure (((P.parts j).erase b : Finset α) : Set α) ∧
      a ∈ M.closure (((P.parts j).erase b : Finset α) : Set α) := by
    intro b hb
    have hbB : b ∈ P.parts j := (Finset.mem_filter.mp hb).1
    have hbnotH : b ∉ H := (Finset.mem_filter.mp hb).2
    obtain ⟨a, haA, hBN', hAN'⟩ := exists_allowed_partner (P.isBase j) (P.isBase i) (P.disj hij.symm) hbB
    let P' := P.swap hij haA hbB hAN' hBN'
    have hi_good' : M.IsBase (P'.parts i : Set α) := by
      simp only [P', NPartition.swap, ↓reduceIte]
      rw [paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset a _)).trans hiE)
        (by rw [Finset.card_erase_of_mem haA, P.card_part hrN i]) (hjE (Finset.mem_coe.mpr hbB)),
        hicl a haA]
      exact hbnotH
    have hj_bad' : ¬ M.IsBase (P'.parts j : Set α) := by
      intro hgood
      rcases hno P' with ⟨t, ht⟩
      have ht_bad := (Finset.mem_filter.mp ht).2
      have hti : t ≠ i := fun h => ht_bad (h ▸ hi_good')
      have htj : t ≠ j := fun h => ht_bad (h ▸ hgood)
      have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P', NPartition.swap, hti, htj] using ht_bad⟩
      rw [hPbad] at this; exact hti (Finset.mem_singleton.mp this)
    have hP'bad : badParts M P' = {j} := by
      ext t; simp only [badParts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hti : t = i
      · subst hti; simp [hi_good', hij]
      · by_cases htj : t = j
        · subst htj; simp [hj_bad']
        · have ht_goodP : M.IsBase (P.parts t : Set α) := by
            by_contra hbad; have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hbad⟩
            rw [hPbad] at this; exact hti (Finset.mem_singleton.mp this)
          simp [P', NPartition.swap, hti, htj, ht_goodP]
    have hP'j_eq : P'.parts j = insert a ((P.parts j).erase b) := by simp [P', NPartition.swap, hij.symm]
    have hP'jE : (P'.parts j : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P'.subset_E j)
    have ha_in_Kb : a ∈ M.closure (((P.parts j).erase b : Finset α) : Set α) := by
      by_contra hnot
      apply hj_bad'; rw [hP'j_eq]
      exact (paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset b _)).trans hjE)
        (by rw [Finset.card_erase_of_mem hbB, P.card_part hrN j]) (hiE (Finset.mem_coe.mpr haA))).mpr hnot
    have hcl_eq : M.closure (P'.parts j : Set α) = M.closure (((P.parts j).erase b : Finset α) : Set α) := by
      rcases paving_bad_rk_and_closure hMpav hrM (by omega) hP'jE (P'.card_part hrN j) hj_bad' with ⟨_, hcl'⟩
      have ha_mem : a ∈ P'.parts j := by rw [hP'j_eq]; exact Finset.mem_insert_self _ _
      have ha_not : a ∉ (P.parts j).erase b := fun h => Finset.disjoint_left.mp (P.disj hij) haA (Finset.erase_subset _ _ h)
      have her : (P'.parts j).erase a = (P.parts j).erase b := by rw [hP'j_eq, Finset.erase_insert ha_not]
      rw [← hcl' a ha_mem, her]
    exact ⟨a, haA, hAN', hBN', hP'bad, hcl_eq, ha_in_Kb⟩
  -- For distinct b1, b2 ∈ Bout, K_{b1} and K_{b2} are disjoint outside P.parts j!
  let Kb (b : α) : Set α := M.closure (((P.parts j).erase b : Finset α) : Set α)
  have hKb_disj : ∀ {b₁ b₂ : α}, b₁ ∈ Bout → b₂ ∈ Bout → b₁ ≠ b₂ →
      ∀ x : α, x ∉ P.parts j → x ∈ Kb b₁ → x ∉ Kb b₂ := fun hb1 hb2 hne =>
    (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hBj_good
      (Finset.mem_filter.mp hb1).1 (Finset.mem_filter.mp hb2).1 hne).2
  -- Pick a third part k ∉ {i, j} (exists since m ≥ 3)!
  have hex_k : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := fun t _ => by
      by_cases hti : t = i; exact Finset.mem_insert.mpr (.inl hti)
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall t hti))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij] at hc; omega
  rcases hex_k with ⟨k, hki, hkj⟩
  -- Case 1: 3 ≤ q ≤ r - 2: then each C ∩ Kb has ≥ r - q elements (by maximality of q), so q * (r - q) ≤ r!
  by_cases hq_le : q ≤ r - 2
  · have hC_in_Kb : ∀ b ∈ Bout, r - q ≤ ((P.parts k).filter (fun c => c ∈ Kb b)).card := by
      intro b hb
      rcases hex_ab b hb with ⟨a, haA, hAN', hBN', hP'bad, hcl_eq, _⟩
      let P' := P.swap hij haA (Finset.mem_filter.mp hb).1 hAN' hBN'
      have hsc := hq_max P' j k hP'bad hkj.symm
      have hPk' : P'.parts k = P.parts k := by simp [P', NPartition.swap, hki, hkj]
      simp only [Score, hPk'] at hsc
      have hcl' : M.closure (P'.parts j : Set α) = Kb b := hcl_eq
      rw [hcl'] at hsc
      have hpart := Finset.card_filter_add_card_filter_not (s := P.parts k) (p := fun c => c ∈ Kb b)
      rw [P.card_part hrN k] at hpart
      omega
    have hdj_C : Set.PairwiseDisjoint (Bout : Set α) (fun b => (P.parts k).filter (fun c => c ∈ Kb b)) := by
      intro b1 hb1 b2 hb2 hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro c ⟨hcK, hc1⟩ ⟨_, hc2⟩
      exact hKb_disj hb1 hb2 hne c (fun hcJ => Finset.disjoint_left.mp (P.disj hkj) hcK hcJ) hc1 hc2
    have hsum_le_r : ∑ b ∈ Bout, ((P.parts k).filter (fun c => c ∈ Kb b)).card ≤ r := by
      rw [← Finset.card_biUnion hdj_C]
      have hsub : Bout.biUnion (fun b => (P.parts k).filter (fun c => c ∈ Kb b)) ⊆ P.parts k :=
        Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (le_of_eq (P.card_part hrN k))
    have hsum_ge : q * (r - q) ≤ ∑ b ∈ Bout, ((P.parts k).filter (fun c => c ∈ Kb b)).card := by
      calc q * (r - q) = ∑ _b ∈ Bout, (r - q) := by simp [hBout_card]
        _ ≤ ∑ b ∈ Bout, ((P.parts k).filter (fun c => c ∈ Kb b)).card := Finset.sum_le_sum hC_in_Kb
    -- Since 3 ≤ q ≤ r - 2, q * (r - q) ≥ 2 * (r - 2) > r (as r ≥ 5)!
    have hcontra : r < q * (r - q) := by
      have : r ≥ 5 := by omega
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hq_ge3
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r-q by omega)
      have hor : r = 3+a + (2+b) := by omega
      rw [hb, ha, hor]
      ring_nf
      omega
    omega
  · -- Case 2: q = r - 1: then A ∩ Kb has ≥ 2 elements for each b ∈ Bout, giving 2 * (r - 1) ≤ r, impossible for r ≥ 3!
    have hq_eq : q = r - 1 := by omega
    have hA_in_Kb : ∀ b ∈ Bout, 2 ≤ ((P.parts i).filter (fun a' => a' ∈ Kb b)).card := by
      intro b hb
      have hbB : b ∈ P.parts j := (Finset.mem_filter.mp hb).1
      rcases hex_ab b hb with ⟨a, haA, hAN', hBN', hP'bad, hcl_eq, ha_Kb⟩
      let P' := P.swap hij haA hbB hAN' hBN'
      have hsc := hq_max P' j i hP'bad hij.symm
      have hPi' : P'.parts i = insert b ((P.parts i).erase a) := by simp [P', NPartition.swap]
      simp only [Score, hPi'] at hsc
      have hcl' : M.closure (P'.parts j : Set α) = Kb b := hcl_eq
      rw [hcl'] at hsc
      -- Since q = r - 1, A_b = insert b (A.erase a) has at most r - 1 elements outside Kb b,
      -- hence at least 1 element INSIDE Kb b!
      have hpart := Finset.card_filter_add_card_filter_not
        (s := insert b ((P.parts i).erase a)) (p := fun x => x ∈ Kb b)
      have hcard' : (insert b ((P.parts i).erase a)).card = r := by
        rw [← hPi']; exact P'.card_part hrN i
      rw [hcard'] at hpart
      have hge1 : 1 ≤ ((insert b ((P.parts i).erase a)).filter (fun x => x ∈ Kb b)).card := by omega
      rcases Finset.card_pos.mp hge1 with ⟨a2, ha2⟩
      rcases Finset.mem_filter.mp ha2 with ⟨ha2_in, ha2_Kb⟩
      have hb_not_Kb : b ∉ Kb b := by
        have h1 := (paving_insert_isBase_iff hMpav hrM (by omega)
          ((Finset.coe_subset.mpr (Finset.erase_subset b _)).trans hjE)
          (by rw [Finset.card_erase_of_mem hbB, P.card_part hrN j]) (hjE (Finset.mem_coe.mpr hbB))).mp
        rw [Finset.insert_erase hbB] at h1
        exact h1 hBj_good
      have ha2_er : a2 ∈ (P.parts i).erase a := by
        rcases Finset.mem_insert.mp ha2_in with rfl | h'
        · exact absurd ha2_Kb hb_not_Kb
        · exact h'
      have hsub : ({a, a2} : Finset α) ⊆ (P.parts i).filter (fun x => x ∈ Kb b) :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨haA, ha_Kb⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ha2_er).2, ha2_Kb⟩))
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair (Finset.mem_erase.mp ha2_er).1.symm] at hcard2
      exact hcard2
    have hdj_A : Set.PairwiseDisjoint (Bout : Set α) (fun b => (P.parts i).filter (fun x => x ∈ Kb b)) := by
      intro b1 hb1 b2 hb2 hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro x ⟨hxA, hx1⟩ ⟨_, hx2⟩
      exact hKb_disj hb1 hb2 hne x (fun hxB => Finset.disjoint_left.mp (P.disj hij) hxA hxB) hx1 hx2
    have hsum_le_r : ∑ b ∈ Bout, ((P.parts i).filter (fun x => x ∈ Kb b)).card ≤ r := by
      rw [← Finset.card_biUnion hdj_A]
      have hsub : Bout.biUnion (fun b => (P.parts i).filter (fun x => x ∈ Kb b)) ⊆ P.parts i :=
        Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (le_of_eq (P.card_part hrN i))
    have hsum_ge : 2 * (r - 1) ≤ ∑ b ∈ Bout, ((P.parts i).filter (fun x => x ∈ Kb b)).card := by
      calc 2 * (r - 1) = ∑ _b ∈ Bout, 2 := by simp [hBout_card, hq_eq, mul_comm]
        _ ≤ ∑ b ∈ Bout, ((P.parts i).filter (fun x => x ∈ Kb b)).card := Finset.sum_le_sum hA_in_Kb
    omega

/-- **Lemma 3.2 (`matching`)**: For every separated pair `(i, j)` in `P` (assuming no common base
partition exists), the allowed swaps between `P.parts i` and `P.parts j` form a perfect matching:
for every `b ∈ P.parts j`, there is a UNIQUE `a ∈ P.parts i` with `a ∈ cl(B \ {b})`, that `a` is the
UNIQUE allowed partner of `b` in `P.parts i`, and swapping `(a, b)` produces a separated pair `(j, i)`! -/
theorem lemma_matching (hMpav : IsPaving M) (hEM : M.E = (E : Set α))
    (hrM : rank M = r) (hrN : rank N = r) (hr3 : 3 ≤ r)
    (hno : ∀ Q : NPartition N E m, (badParts M Q).Nonempty)
    {P : NPartition N E m} {i j : Fin m} (hsep : IsSeparated M P i j) :
    (∀ b ∈ P.parts j, ∃! a ∈ P.parts i,
      N.IsBase ((insert b ((P.parts i).erase a) : Finset α) : Set α) ∧
      N.IsBase ((insert a ((P.parts j).erase b) : Finset α) : Set α)) ∧
    (∀ a ∈ P.parts i, ∃! b ∈ P.parts j,
      N.IsBase ((insert b ((P.parts i).erase a) : Finset α) : Set α) ∧
      N.IsBase ((insert a ((P.parts j).erase b) : Finset α) : Set α)) ∧
    (∀ {a b : α} (ha : a ∈ P.parts i) (hb : b ∈ P.parts j)
      (hAN' : N.IsBase ((insert b ((P.parts i).erase a) : Finset α) : Set α))
      (hBN' : N.IsBase ((insert a ((P.parts j).erase b) : Finset α) : Set α)),
      a ∈ M.closure (((P.parts j).erase b : Finset α) : Set α) ∧
      IsSeparated M (P.swap hsep.2.1 ha hb hAN' hBN') j i ∧
      M.closure (((P.swap hsep.2.1 ha hb hAN' hBN').parts j : Finset α) : Set α) =
        M.closure (((P.parts j).erase b : Finset α) : Set α)) := by
  classical
  rcases hsep with ⟨hPbad, hij, hBmissH⟩
  have hi_bad : ¬ M.IsBase (P.parts i : Set α) := by
    have : i ∈ badParts M P := by rw [hPbad]; exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp this).2
  have hj_good : M.IsBase (P.parts j : Set α) := by
    by_contra hbad
    have : j ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩
    rw [hPbad] at this; exact hij (Finset.mem_singleton.mp this).symm
  have hiE : (P.parts i : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E i)
  have hjE : (P.parts j : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E j)
  rcases paving_bad_rk_and_closure hMpav hrM (by omega) hiE (P.card_part hrN i) hi_bad with ⟨_, hicl⟩
  let Kb (b : α) : Set α := M.closure (((P.parts j).erase b : Finset α) : Set α)
  -- Helper: any allowed swap (a, b) MUST have a ∈ Kb b!
  have hmust_Kb : ∀ {a b : α}, a ∈ P.parts i → b ∈ P.parts j →
      N.IsBase ((insert b ((P.parts i).erase a) : Finset α) : Set α) →
      N.IsBase ((insert a ((P.parts j).erase b) : Finset α) : Set α) →
      a ∈ Kb b := by
    intro a b ha hb hAN' hBN'
    by_contra hnot
    let P' := P.swap hij ha hb hAN' hBN'
    have hi_good' : M.IsBase (P'.parts i : Set α) := by
      simp only [P', NPartition.swap, ↓reduceIte]
      rw [paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset a _)).trans hiE)
        (by rw [Finset.card_erase_of_mem ha, P.card_part hrN i]) (hjE (Finset.mem_coe.mpr hb)),
        hicl a ha]
      exact hBmissH b hb
    have hj_good' : M.IsBase (P'.parts j : Set α) := by
      simp only [P', NPartition.swap, hij.symm, ↓reduceIte]
      exact (paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset b _)).trans hjE)
        (by rw [Finset.card_erase_of_mem hb, P.card_part hrN j]) (hiE (Finset.mem_coe.mpr ha))).mpr hnot
    rcases hno P' with ⟨t, ht⟩
    have ht_bad := (Finset.mem_filter.mp ht).2
    have hti : t ≠ i := fun h => ht_bad (h ▸ hi_good')
    have htj : t ≠ j := fun h => ht_bad (h ▸ hj_good')
    have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P', NPartition.swap, hti, htj] using ht_bad⟩
    rw [hPbad] at this; exact hti (Finset.mem_singleton.mp this)
  -- For every b ∈ P.parts j, A ∩ Kb b is nonempty (contains an allowed partner of b), and these r sets are
  -- pairwise disjoint inside A (which has card r), hence EVERY A ∩ Kb b is a singleton!
  have hA_Kb_ne : ∀ b ∈ P.parts j, 1 ≤ ((P.parts i).filter (fun a => a ∈ Kb b)).card := by
    intro b hb
    obtain ⟨a, haA, hBN', hAN'⟩ := exists_allowed_partner (P.isBase j) (P.isBase i) (P.disj hij.symm) hb
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, hmust_Kb haA hb hAN' hBN'⟩⟩
  have hdj_Kb : Set.PairwiseDisjoint (P.parts j : Set α) (fun b => (P.parts i).filter (fun a => a ∈ Kb b)) := by
    intro b1 hb1 b2 hb2 hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro a ⟨haA, h1⟩ ⟨_, h2⟩
    exact (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hj_good hb1 hb2 hne).2 a
      (fun haB => Finset.disjoint_left.mp (P.disj hij) haA haB) h1 h2
  have hsum_le : ∑ b ∈ P.parts j, ((P.parts i).filter (fun a => a ∈ Kb b)).card ≤ r := by
    rw [← Finset.card_biUnion hdj_Kb]
    exact (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)).trans
      (le_of_eq (P.card_part hrN i))
  have hA_Kb_one : ∀ b ∈ P.parts j, ((P.parts i).filter (fun a => a ∈ Kb b)).card = 1 := by
    intro b hb
    by_contra hne
    have hgt : 1 < ((P.parts i).filter (fun a => a ∈ Kb b)).card := Nat.lt_of_le_of_ne (hA_Kb_ne b hb) (Ne.symm hne)
    have hsum_gt := Finset.sum_lt_sum hA_Kb_ne ⟨b, hb, hgt⟩
    simp [P.card_part hrN j] at hsum_gt; omega
  have hA_biUnion : (P.parts j).biUnion (fun b => (P.parts i).filter (fun a => a ∈ Kb b)) = P.parts i := by
    apply Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    rw [Finset.card_biUnion hdj_Kb, Finset.sum_congr rfl hA_Kb_one]
    simp [P.card_part hrN j, P.card_part hrN i]
  refine ⟨?_, ?_, ?_⟩
  · -- ∀ b ∈ B, ∃! allowed partner a ∈ A
    intro b hb
    obtain ⟨a, haA, hBN', hAN'⟩ := exists_allowed_partner (P.isBase j) (P.isBase i) (P.disj hij.symm) hb
    refine ⟨a, ⟨haA, hAN', hBN'⟩, ?_⟩
    rintro a' ⟨ha'A, hAN'', hBN''⟩
    have h1 := Finset.mem_filter.mpr ⟨haA, hmust_Kb haA hb hAN' hBN'⟩
    have h2 := Finset.mem_filter.mpr ⟨ha'A, hmust_Kb ha'A hb hAN'' hBN''⟩
    exact Finset.card_le_one.mp (le_of_eq (hA_Kb_one b hb)) _ h2 _ h1
  · -- ∀ a ∈ A, ∃! allowed partner b ∈ B
    intro a ha
    obtain ⟨b, hbB, hAN', hBN'⟩ := exists_allowed_partner (P.isBase i) (P.isBase j) (P.disj hij) ha
    refine ⟨b, ⟨hbB, hAN', hBN'⟩, ?_⟩
    rintro b' ⟨hb'B, hAN'', hBN''⟩
    by_contra hne
    have h1 : a ∈ (P.parts i).filter (fun x => x ∈ Kb b) := Finset.mem_filter.mpr ⟨ha, hmust_Kb ha hbB hAN' hBN'⟩
    have h2 : a ∈ (P.parts i).filter (fun x => x ∈ Kb b') := Finset.mem_filter.mpr ⟨ha, hmust_Kb ha hb'B hAN'' hBN''⟩
    exact Finset.disjoint_left.mp (hdj_Kb hb'B hbB hne) h2 h1
  · -- Any allowed swap (a, b) produces a separated pair (j, i) with cl(P'.parts j) = Kb b!
    intro a b ha hb hAN' hBN'
    have ha_Kb : a ∈ Kb b := hmust_Kb ha hb hAN' hBN'
    let P' := P.swap hij ha hb hAN' hBN'
    have hi_good' : M.IsBase (P'.parts i : Set α) := by
      simp only [P', NPartition.swap, ↓reduceIte]
      rw [paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset a _)).trans hiE)
        (by rw [Finset.card_erase_of_mem ha, P.card_part hrN i]) (hjE (Finset.mem_coe.mpr hb)),
        hicl a ha]
      exact hBmissH b hb
    have hj_bad' : ¬ M.IsBase (P'.parts j : Set α) := by
      intro hgood
      rcases hno P' with ⟨t, ht⟩
      have ht_bad := (Finset.mem_filter.mp ht).2
      have hti : t ≠ i := fun h => ht_bad (h ▸ hi_good')
      have htj : t ≠ j := fun h => ht_bad (h ▸ hgood)
      have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P', NPartition.swap, hti, htj] using ht_bad⟩
      rw [hPbad] at this; exact hti (Finset.mem_singleton.mp this)
    have hP'bad : badParts M P' = {j} := by
      ext t; simp only [badParts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hti : t = i
      · subst hti; simp [hi_good', hij]
      · by_cases htj : t = j
        · subst htj; simp [hj_bad']
        · have ht_goodP : M.IsBase (P.parts t : Set α) := by
            by_contra hbad; have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hbad⟩
            rw [hPbad] at this; exact hti (Finset.mem_singleton.mp this)
          simp [P', NPartition.swap, hti, htj, ht_goodP]
    have hP'j_eq : P'.parts j = insert a ((P.parts j).erase b) := by simp [P', NPartition.swap, hij.symm]
    have hP'jE : (P'.parts j : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P'.subset_E j)
    have hcl_eq : M.closure (P'.parts j : Set α) = Kb b := by
      rcases paving_bad_rk_and_closure hMpav hrM (by omega) hP'jE (P'.card_part hrN j) hj_bad' with ⟨_, hcl'⟩
      have ha_mem : a ∈ P'.parts j := by rw [hP'j_eq]; exact Finset.mem_insert_self _ _
      have ha_not : a ∉ (P.parts j).erase b := fun h => Finset.disjoint_left.mp (P.disj hij) ha (Finset.erase_subset _ _ h)
      have her : (P'.parts j).erase a = (P.parts j).erase b := by rw [hP'j_eq, Finset.erase_insert ha_not]
      rw [← hcl' a ha_mem, her]
    refine ⟨ha_Kb, ⟨hP'bad, hij.symm, fun x hx => ?_⟩, hcl_eq⟩
    rw [hcl_eq]
    simp only [P', NPartition.swap, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hx
    rcases hx with rfl | ⟨hxa, hxA⟩
    · -- b ∉ Kb b since B is a base of M!
      have h1 := (paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset x _)).trans hjE)
        (by rw [Finset.card_erase_of_mem hb, P.card_part hrN j]) (hjE (Finset.mem_coe.mpr hb))).mp
      rw [Finset.insert_erase hb] at h1
      exact h1 hj_good
    · -- x ∈ A \ {a} cannot lie in Kb b since A ∩ Kb b = {a}!
      intro hxKb
      have h1 : a ∈ (P.parts i).filter (fun z => z ∈ Kb b) := Finset.mem_filter.mpr ⟨ha, ha_Kb⟩
      have h2 : x ∈ (P.parts i).filter (fun z => z ∈ Kb b) := Finset.mem_filter.mpr ⟨hxA, hxKb⟩
      exact hxa (Finset.card_le_one.mp (le_of_eq (hA_Kb_one b hb)) _ h2 _ h1)

/-- Reachable partitions of `D = P.parts i ∪ P.parts j` obtained by a finite sequence of allowed swaps
between slots `i` and `j`, keeping every other slot `t ∉ {i, j}` unchanged. -/
inductive ReachablePair (M : Matroid α) (P₀ : NPartition N E m) (i j : Fin m) :
    NPartition N E m → Fin m → Fin m → Prop
  | base (hsep : IsSeparated M P₀ i j) : ReachablePair M P₀ i j P₀ i j
  | step {P : NPartition N E m} {u v : Fin m}
      (hreach : ReachablePair M P₀ i j P u v)
      (hsep : IsSeparated M P u v)
      {a b : α} (ha : a ∈ P.parts u) (hb : b ∈ P.parts v)
      (hAN' : N.IsBase ((insert b ((P.parts u).erase a) : Finset α) : Set α))
      (hBN' : N.IsBase ((insert a ((P.parts v).erase b) : Finset α) : Set α)) :
      ReachablePair M P₀ i j (P.swap hsep.2.1 ha hb hAN' hBN') v u

lemma ReachablePair.invariants (hMpav : IsPaving M) (hEM : M.E = (E : Set α))
    (hrM : rank M = r) (hrN : rank N = r) (hr3 : 3 ≤ r)
    (hno : ∀ Q : NPartition N E m, (badParts M Q).Nonempty)
    {P₀ P : NPartition N E m} {i j u v : Fin m}
    (h : ReachablePair M P₀ i j P u v) :
    IsSeparated M P u v ∧
    ({u, v} : Finset (Fin m)) = {i, j} ∧
    P.parts u ∪ P.parts v = P₀.parts i ∪ P₀.parts j ∧
    (∀ k : Fin m, k ≠ i → k ≠ j → P.parts k = P₀.parts k) := by
  induction h with
  | base hsep => exact ⟨hsep, rfl, rfl, fun _ _ _ => rfl⟩
  | @step P u v _ hsep a b ha hb hAN' hBN' ih =>
    rcases ih with ⟨_, huv, hD, hfix⟩
    have hmatch := (lemma_matching hMpav hEM hrM hrN hr3 hno hsep).2.2 ha hb hAN' hBN'
    refine ⟨hmatch.2.1, ?_, ?_, ?_⟩
    · rw [← huv]; ext t; simp [or_comm]
    · rw [← hD]; ext x
      simp only [NPartition.swap, hsep.2.1.symm, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | ⟨_, hx⟩) | (rfl | ⟨_, hx⟩))
        · exact Or.inl ha
        · exact Or.inr hx
        · exact Or.inr hb
        · exact Or.inl hx
      · rintro (hx | hx)
        · by_cases hxa : x = a
          · subst hxa; exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hxa, hx⟩)
        · by_cases hxb : x = b
          · subst hxb; exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨hxb, hx⟩)
    · intro k hki hkj
      have hku : k ≠ u := by
        intro h; subst h
        have : k ∈ ({i, j} : Finset (Fin m)) := by rw [← huv]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp this with rfl | h2; exact hki rfl; exact hkj (Finset.mem_singleton.mp h2)
      have hkv : k ≠ v := by
        intro h; subst h
        have : k ∈ ({i, j} : Finset (Fin m)) := by rw [← huv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp this with rfl | h2; exact hki rfl; exact hkj (Finset.mem_singleton.mp h2)
      simp [NPartition.swap, hku, hkv, hfix k hki hkj]

/-- **Lemma 4.1 (`third`)**: For `r ≥ 4`, given a separated pair `(i, j)` in `P₀` and a third part `k ∉ {i, j}`
with `D = P₀.parts i ∪ P₀.parts j` and `T_c = D ∩ cl(C \ {c})`:
every `T_c` has size 2, every reachable part meets every `T_c` in exactly 1 element, and every allowed swap
between the two parts of a reachable partition exchanges the two members of a single `T_c`. -/
theorem lemma_third (hMpav : IsPaving M) (hEM : M.E = (E : Set α))
    (hrM : rank M = r) (hrN : rank N = r) (hr4 : 4 ≤ r)
    (hno : ∀ Q : NPartition N E m, (badParts M Q).Nonempty)
    {P₀ : NPartition N E m} {i j k : Fin m} (hsep₀ : IsSeparated M P₀ i j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    let D := P₀.parts i ∪ P₀.parts j
    let C := P₀.parts k
    let Tc (c : α) : Finset α := D.filter (fun x => x ∈ M.closure ((C.erase c : Finset α) : Set α))
    (∀ c ∈ C, (Tc c).card = 2) ∧
    (∀ {P : NPartition N E m} {u v : Fin m}, ReachablePair M P₀ i j P u v →
      ∀ c ∈ C, ((P.parts u) ∩ Tc c).card = 1 ∧ ((P.parts v) ∩ Tc c).card = 1) := by
  classical
  intro D C Tc
  have hC_good : M.IsBase (C : Set α) := by
    by_contra hbad
    have : k ∈ badParts M P₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hbad⟩
    rw [hsep₀.1] at this; exact hki (Finset.mem_singleton.mp this)
  have hCE : (C : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P₀.subset_E k)
  have hCcard : C.card = r := P₀.card_part hrN k
  have hDcard : D.card = 2 * r := by
    rw [Finset.card_union_of_disjoint (P₀.disj hsep₀.2.1), P₀.card_part hrN i, P₀.card_part hrN j]; omega
  have hD_dj_C : Disjoint D C :=
    Finset.disjoint_union_left.mpr ⟨P₀.disj hki.symm, P₀.disj hkj.symm⟩
  -- The r sets Tc c (c ∈ C) are pairwise disjoint inside D!
  have hTc_disj : Set.PairwiseDisjoint (C : Set α) Tc := by
    intro c1 hc1 c2 hc2 hne
    simp only [Function.onFun, Finset.disjoint_left, Tc, Finset.mem_filter]
    intro x ⟨hxD, h1⟩ ⟨_, h2⟩
    exact (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hC_good hc1 hc2 hne).2 x
      (fun hxC => Finset.disjoint_left.mp hD_dj_C hxD hxC) h1 h2
  -- Claim 1: If a reachable bad part P.parts u misses Tc c, then c ∈ cl(P.parts u)!
  have hmiss_bad : ∀ {P : NPartition N E m} {u v : Fin m}, ReachablePair M P₀ i j P u v →
      ∀ c ∈ C, Disjoint (P.parts u) (Tc c) → c ∈ M.closure (P.parts u : Set α) := by
    intro P u v hreach c hcC hdj_Tc
    rcases hreach.invariants hMpav hEM hrM hrN (by omega) hno with ⟨hsep, huv, hD_eq, hfix⟩
    have hPk : P.parts k = C := hfix k hki hkj
    have hku : k ≠ u := by
      intro h; subst h; have : k ∈ ({i, j} : Finset (Fin m)) := by rw [← huv]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with rfl | h2; exact hki rfl; exact hkj (Finset.mem_singleton.mp h2)
    by_contra hcnot
    obtain ⟨x, hxU, hKN', hUN'⟩ := exists_allowed_partner (P.isBase k) (P.isBase u) (P.disj hku) (hPk.symm ▸ hcC)
    let P' := P.swap hku.symm hxU (hPk.symm ▸ hcC) hUN' hKN'
    have hu_bad : ¬ M.IsBase (P.parts u : Set α) := by
      have hx : u ∈ badParts M P := by rw [hsep.1]; simp
      exact (Finset.mem_filter.mp hx).2
    have huE : (P.parts u : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E u)
    rcases paving_bad_rk_and_closure hMpav hrM (by omega) huE (P.card_part hrN u) hu_bad with ⟨_, hucl⟩
    have hu_good' : M.IsBase (P'.parts u : Set α) := by
      simp only [P', NPartition.swap, ↓reduceIte]
      rw [paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset x _)).trans huE)
        (by rw [Finset.card_erase_of_mem hxU, P.card_part hrN u]) (hCE (Finset.mem_coe.mpr hcC)),
        hucl x hxU]
      exact hcnot
    have hx_not_Lc : x ∉ M.closure ((C.erase c : Finset α) : Set α) := by
      intro hcl
      have hxD : x ∈ D := by unfold D; rw [← hD_eq]; exact Finset.mem_union_left _ hxU
      exact Finset.disjoint_left.mp hdj_Tc hxU (Finset.mem_filter.mpr ⟨hxD, hcl⟩)
    have hk_good' : M.IsBase (P'.parts k : Set α) := by
      simp only [P', NPartition.swap, hku, ↓reduceIte, hPk]
      exact (paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset c _)).trans hCE)
        (by rw [Finset.card_erase_of_mem hcC, hCcard]) (huE (Finset.mem_coe.mpr hxU))).mpr hx_not_Lc
    rcases hno P' with ⟨t, ht⟩
    have ht_bad := (Finset.mem_filter.mp ht).2
    have htu : t ≠ u := fun h => ht_bad (h ▸ hu_good')
    have htk : t ≠ k := fun h => ht_bad (h ▸ hk_good')
    have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P', NPartition.swap, htu, htk] using ht_bad⟩
    rw [hsep.1] at this; exact htu (Finset.mem_singleton.mp this)
  -- Claim 2: For any reachable good part Y = P.parts v, AT MOST ONE of its r bad neighbours (swapping b ∈ Y
  -- with its unique partner a_b ∈ X) can miss Tc c!
  have hgood_at_most_one : ∀ {P : NPartition N E m} {u v : Fin m} (hreach : ReachablePair M P₀ i j P u v)
      {c : α} (hcC : c ∈ C) {b₁ b₂ : α} (hb₁ : b₁ ∈ P.parts v) (hb₂ : b₂ ∈ P.parts v) (hne : b₁ ≠ b₂),
      ∀ (a₁ : α) (ha₁ : a₁ ∈ P.parts u)
        (hU1 : N.IsBase ((insert b₁ ((P.parts u).erase a₁) : Finset α) : Set α))
        (hV1 : N.IsBase ((insert a₁ ((P.parts v).erase b₁) : Finset α) : Set α))
        (a₂ : α) (ha₂ : a₂ ∈ P.parts u)
        (hU2 : N.IsBase ((insert b₂ ((P.parts u).erase a₂) : Finset α) : Set α))
        (hV2 : N.IsBase ((insert a₂ ((P.parts v).erase b₂) : Finset α) : Set α)),
        ¬ (Disjoint (insert a₁ ((P.parts v).erase b₁)) (Tc c) ∧
           Disjoint (insert a₂ ((P.parts v).erase b₂)) (Tc c)) := by
    intro P u v hreach c hcC b₁ b₂ hb₁ hb₂ hne a₁ ha₁ hU1 hV1 a₂ ha₂ hU2 hV2 ⟨hdj1, hdj2⟩
    rcases hreach.invariants hMpav hEM hrM hrN (by omega) hno with ⟨hsep, _, hD_eq, _⟩
    have hr1 : ReachablePair M P₀ i j (P.swap hsep.2.1 ha₁ hb₁ hU1 hV1) v u :=
      ReachablePair.step hreach hsep ha₁ hb₁ hU1 hV1
    have hr2 : ReachablePair M P₀ i j (P.swap hsep.2.1 ha₂ hb₂ hU2 hV2) v u :=
      ReachablePair.step hreach hsep ha₂ hb₂ hU2 hV2
    have hP1v : (P.swap hsep.2.1 ha₁ hb₁ hU1 hV1).parts v = insert a₁ ((P.parts v).erase b₁) := by
      simp [NPartition.swap, hsep.2.1.symm]
    have hP2v : (P.swap hsep.2.1 ha₂ hb₂ hU2 hV2).parts v = insert a₂ ((P.parts v).erase b₂) := by
      simp [NPartition.swap, hsep.2.1.symm]
    have hc1 : c ∈ M.closure (((P.parts v).erase b₁ : Finset α) : Set α) := by
      have hm := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep).2.2 ha₁ hb₁ hU1 hV1
      rw [← hm.2.2]
      exact hmiss_bad hr1 c hcC (hP1v.symm ▸ hdj1)
    have hc2 : c ∈ M.closure (((P.parts v).erase b₂ : Finset α) : Set α) := by
      have hm := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep).2.2 ha₂ hb₂ hU2 hV2
      rw [← hm.2.2]
      exact hmiss_bad hr2 c hcC (hP2v.symm ▸ hdj2)
    have hv_good : M.IsBase (P.parts v : Set α) := by
      by_contra hbad
      have : v ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hbad⟩
      rw [hsep.1] at this; exact hsep.2.1 (Finset.mem_singleton.mp this).symm
    have hc_not_Y : c ∉ P.parts v := fun hcY =>
      Finset.disjoint_left.mp hD_dj_C (by unfold D; rw [← hD_eq]; exact Finset.mem_union_right _ hcY) hcC
    exact (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hv_good hb₁ hb₂ hne).2 c hc_not_Y hc1 hc2
  -- Claim 3: Every reachable GOOD part meets every Tc c of size ≤ 2!
  have hgood_meets : ∀ {P : NPartition N E m} {u v : Fin m}, ReachablePair M P₀ i j P u v →
      ∀ c ∈ C, (Tc c).card ≤ 2 → ((P.parts v) ∩ Tc c).Nonempty := by
    intro P u v hreach c hcC hle2
    by_contra hemp
    have hdjY : Disjoint (P.parts v) (Tc c) := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hemp)
    rcases hreach.invariants hMpav hEM hrM hrN (by omega) hno with ⟨hsep, _, _, _⟩
    have hm := lemma_matching hMpav hEM hrM hrN (by omega) hno hsep
    -- Pick the unique partner a(b) ∈ P.parts u for each b ∈ P.parts v!
    let partner (b : α) : α :=
      if h : b ∈ P.parts v then Classical.choose (hm.1 b h) else b
    have hpartner_spec : ∀ b (hb : b ∈ P.parts v),
        partner b ∈ P.parts u ∧
        N.IsBase ((insert b ((P.parts u).erase (partner b)) : Finset α) : Set α) ∧
        N.IsBase ((insert (partner b) ((P.parts v).erase b) : Finset α) : Set α) := by
      intro b hb; simp only [partner, dite_eq_left hb]; exact (Classical.choose_spec (hm.1 b hb)).1
    have hpartner_inj : ∀ b₁ ∈ P.parts v, ∀ b₂ ∈ P.parts v, partner b₁ = partner b₂ → b₁ = b₂ := by
      intro b₁ hb₁ b₂ hb₂ heq
      rcases hpartner_spec b₁ hb₁ with ⟨ha1, hU1, hV1⟩
      rcases hpartner_spec b₂ hb₂ with ⟨ha2, hU2, hV2⟩
      rw [← heq] at hU2 hV2
      rcases hm.2.1 (partner b₁) ha1 with ⟨b0, _, huniq⟩
      exact (huniq b₁ ⟨hb₁, hU1, hV1⟩).trans (huniq b₂ ⟨hb₂, hU2, hV2⟩).symm
    -- At most 2 elements b ∈ P.parts v have partner b ∈ Tc c; since |P.parts v| = r ≥ 4,
    -- there are ≥ 2 elements b₁ ≠ b₂ ∈ P.parts v with partner b₁, partner b₂ ∉ Tc c!
    let badB := (P.parts v).filter (fun b => partner b ∉ Tc c)
    have hgoodB_le : ((P.parts v).filter (fun b => partner b ∈ Tc c)).card ≤ 2 := by
      have hcard_img : (((P.parts v).filter (fun b => partner b ∈ Tc c)).image partner).card =
          ((P.parts v).filter (fun b => partner b ∈ Tc c)).card :=
        Finset.card_image_of_injOn fun b1 h1 b2 h2 heq =>
          hpartner_inj b1 (Finset.mem_filter.mp h1).1 b2 (Finset.mem_filter.mp h2).1 heq
      rw [← hcard_img]
      have hsub : ((P.parts v).filter (fun b => partner b ∈ Tc c)).image partner ⊆ Tc c := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩; exact (Finset.mem_filter.mp hb).2
      exact (Finset.card_le_card hsub).trans hle2
    have hpart_v := Finset.card_filter_add_card_filter_not (s := P.parts v) (p := fun b => partner b ∈ Tc c)
    rw [P.card_part hrN v] at hpart_v
    have hbadB_ge2 : 2 ≤ badB.card := by unfold badB; omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (show 1 < badB.card by omega)
    have hb₁Y : b₁ ∈ P.parts v := (Finset.mem_filter.mp hb₁).1
    have hb₂Y : b₂ ∈ P.parts v := (Finset.mem_filter.mp hb₂).1
    have h1not : partner b₁ ∉ Tc c := (Finset.mem_filter.mp hb₁).2
    have h2not : partner b₂ ∉ Tc c := (Finset.mem_filter.mp hb₂).2
    rcases hpartner_spec b₁ hb₁Y with ⟨ha1, hU1, hV1⟩
    rcases hpartner_spec b₂ hb₂Y with ⟨ha2, hU2, hV2⟩
    refine hgood_at_most_one hreach hcC hb₁Y hb₂Y hne (partner b₁) ha1 hU1 hV1 (partner b₂) ha2 hU2 hV2 ⟨?_, ?_⟩
    · exact Finset.disjoint_insert_left.mpr ⟨h1not, hdjY.mono_left (Finset.erase_subset _ _)⟩
    · exact Finset.disjoint_insert_left.mpr ⟨h2not, hdjY.mono_left (Finset.erase_subset _ _)⟩
  -- Claim 4: Every Tc c has size ≥ 2 (if |Tc c| ≤ 1: |Tc c| = 0 impossible by Claim 3;
  -- if Tc c = {x}, do 2 swaps from P₀ to get a reachable good part missing x!).
  have hTc_ge2 : ∀ c ∈ C, 2 ≤ (Tc c).card := by
    intro c hcC
    by_contra hlt2
    have hle1 : (Tc c).card ≤ 1 := by omega
    have hne_0 : (Tc c).card ≠ 0 := by
      intro h0
      have hne := hgood_meets (ReachablePair.base hsep₀) c hcC (by omega)
      rcases hne with ⟨x, hx⟩
      have : x ∈ Tc c := (Finset.mem_inter.mp hx).2
      rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty x this
    have hcard1 : (Tc c).card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨x, hxTc⟩
    -- x must belong to P₀.parts j (good part of P₀) by Claim 3!
    have hxJ : x ∈ P₀.parts j := by
      rcases hgood_meets (ReachablePair.base hsep₀) c hcC (by omega) with ⟨y, hy⟩
      have hyJ : y ∈ P₀.parts j := (Finset.mem_inter.mp hy).1
      have hyx : y = x := Finset.mem_singleton.mp (hxTc ▸ (Finset.mem_inter.mp hy).2)
      exact hyx ▸ hyJ
    -- Pick b ∈ P₀.parts j with b ≠ x (since |P₀.parts j| = r ≥ 4)!
    have hex_b : ∃ b ∈ P₀.parts j, b ≠ x := by
      by_contra hall; push Not at hall
      have hsub : P₀.parts j ⊆ {x} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
      have := Finset.card_le_card hsub; rw [P₀.card_part hrN j] at this; simp at this; omega
    rcases hex_b with ⟨b, hbJ, hbx⟩
    obtain ⟨a, haI, hJN', hIN'⟩ := exists_allowed_partner (P₀.isBase j) (P₀.isBase i) (P₀.disj hsep₀.2.1.symm) hbJ
    let P₁ := P₀.swap hsep₀.2.1 haI hbJ hIN' hJN'
    have hreach1 : ReachablePair M P₀ i j P₁ j i := ReachablePair.step (ReachablePair.base hsep₀) hsep₀ haI hbJ hIN' hJN'
    have hsep1 : IsSeparated M P₁ j i := (hreach1.invariants hMpav hEM hrM hrN (by omega) hno).1
    -- x ∈ P₁.parts j (now the bad part!). Swap x out of P₁.parts j with its allowed partner y ∈ P₁.parts i!
    have hx_P1j : x ∈ P₁.parts j := by
      simp only [P₁, NPartition.swap, hsep₀.2.1.symm, ↓reduceIte]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbx.symm, hxJ⟩)
    obtain ⟨y, hy_P1i, hJN2, hIN2⟩ := exists_allowed_partner (P₁.isBase j) (P₁.isBase i) (P₁.disj hsep1.2.1) hx_P1j
    let P₂ := P₁.swap hsep1.2.1 hx_P1j hy_P1i hJN2 hIN2
    have hreach2 : ReachablePair M P₀ i j P₂ i j := ReachablePair.step hreach1 hsep1 hx_P1j hy_P1i hJN2 hIN2
    -- Now P₂.parts j (good!) = insert y ((P₁.parts j).erase x) does NOT contain x!
    rcases hgood_meets hreach2 c hcC (by omega) with ⟨z, hz⟩
    have hz_eq : z = x := Finset.mem_singleton.mp (hxTc ▸ (Finset.mem_inter.mp hz).2)
    have hx_P2j : x ∈ P₂.parts j := hz_eq ▸ (Finset.mem_inter.mp hz).1
    simp only [P₂, NPartition.swap, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hx_P2j
    rcases hx_P2j with hxy | ⟨hxx, _⟩
    · exact Finset.disjoint_left.mp (P₁.disj hsep1.2.1) hx_P1j (hxy ▸ hy_P1i)
    · exact hxx rfl
  -- Since the r disjoint sets Tc c live inside D (of size 2 * r) and each has size ≥ 2, ALL have size EXACTLY 2!
  have hTc_eq2 : ∀ c ∈ C, (Tc c).card = 2 := by
    have hsum_le : ∑ c ∈ C, (Tc c).card ≤ 2 * r := by
      rw [← Finset.card_biUnion hTc_disj, ← hDcard]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    intro c hcC
    by_contra hne
    have hgt : 2 < (Tc c).card := Nat.lt_of_le_of_ne (hTc_ge2 c hcC) (Ne.symm hne)
    have hsum_gt := Finset.sum_lt_sum hTc_ge2 ⟨c, hcC, hgt⟩
    simp [hCcard, mul_comm] at hsum_gt; omega
  -- Claim 5: Every reachable BAD part also meets every Tc c!
  have hbad_meets : ∀ {P : NPartition N E m} {u v : Fin m}, ReachablePair M P₀ i j P u v →
      ∀ c ∈ C, ((P.parts u) ∩ Tc c).Nonempty := by
    intro P u v hreach c hcC
    by_contra hemp
    have hdjX : Disjoint (P.parts u) (Tc c) := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hemp)
    rcases hreach.invariants hMpav hEM hrM hrN (by omega) hno with ⟨hsep, _, hD_eq, _⟩
    have hm := lemma_matching hMpav hEM hrM hrN (by omega) hno hsep
    -- Since |Tc c| = 2 and X misses Tc c, Tc c ⊆ Y = P.parts v (card 2).
    -- Pick a ∈ X whose unique partner b ∈ Y does NOT lie in Tc c (there are r - 2 ≥ 2 such elements)!
    let partner (a : α) : α :=
      if h : a ∈ P.parts u then Classical.choose (hm.2.1 a h) else a
    have hpartner_spec : ∀ a (ha : a ∈ P.parts u),
        partner a ∈ P.parts v ∧
        N.IsBase ((insert (partner a) ((P.parts u).erase a) : Finset α) : Set α) ∧
        N.IsBase ((insert a ((P.parts v).erase (partner a)) : Finset α) : Set α) := by
      intro a ha; simp only [partner, dite_eq_left ha]; exact (Classical.choose_spec (hm.2.1 a ha)).1
    have hpartner_inj : ∀ a₁ ∈ P.parts u, ∀ a₂ ∈ P.parts u, partner a₁ = partner a₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      rcases hpartner_spec a₁ ha₁ with ⟨hb1, hU1, hV1⟩
      rcases hpartner_spec a₂ ha₂ with ⟨hb2, hU2, hV2⟩
      rw [← heq] at hU2 hV2
      rcases hm.1 (partner a₁) hb1 with ⟨a0, _, huniq⟩
      exact (huniq a₁ ⟨ha₁, hU1, hV1⟩).trans (huniq a₂ ⟨ha₂, hU2, hV2⟩).symm
    have hgoodA_le : ((P.parts u).filter (fun a => partner a ∈ Tc c)).card ≤ 2 := by
      have hcard_img : (((P.parts u).filter (fun a => partner a ∈ Tc c)).image partner).card =
          ((P.parts u).filter (fun a => partner a ∈ Tc c)).card :=
        Finset.card_image_of_injOn fun a1 h1 a2 h2 heq =>
          hpartner_inj a1 (Finset.mem_filter.mp h1).1 a2 (Finset.mem_filter.mp h2).1 heq
      rw [← hcard_img]
      have hsub : ((P.parts u).filter (fun a => partner a ∈ Tc c)).image partner ⊆ Tc c := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact (Finset.mem_filter.mp ha).2
      exact (Finset.card_le_card hsub).trans (le_of_eq (hTc_eq2 c hcC))
    have hpart_u := Finset.card_filter_add_card_filter_not (s := P.parts u) (p := fun a => partner a ∈ Tc c)
    rw [P.card_part hrN u] at hpart_u
    have hex_a : ∃ a ∈ P.parts u, partner a ∉ Tc c := by
      have hpos : 0 < ((P.parts u).filter (fun a => partner a ∉ Tc c)).card := by omega
      rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
      exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    rcases hex_a with ⟨a, haU, hb_not⟩
    rcases hpartner_spec a haU with ⟨hbV, hU', hV'⟩
    let P' := P.swap hsep.2.1 haU hbV hU' hV'
    have hreach' : ReachablePair M P₀ i j P' v u := ReachablePair.step hreach hsep haU hbV hU' hV'
    -- Now P'.parts u (the NEW good part!) = insert (partner a) (X.erase a) misses Tc c — contradicting Claim 3!
    rcases hgood_meets hreach' c hcC (le_of_eq (hTc_eq2 c hcC)) with ⟨z, hz⟩
    have hz1 : z ∈ P'.parts u := (Finset.mem_inter.mp hz).1
    have hz2 : z ∈ Tc c := (Finset.mem_inter.mp hz).2
    simp only [P', NPartition.swap, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hz1
    rcases hz1 with rfl | ⟨_, hzX⟩
    · exact hb_not hz2
    · exact Finset.disjoint_left.mp hdjX hzX hz2
  -- Conclude: for every reachable (P, u, v), both parts meet every Tc c in ≥ 1 element, and since
  -- P.parts u ⊔ P.parts v = D ⊇ Tc c with |Tc c| = 2, BOTH meet Tc c in EXACTLY 1 element!
  refine ⟨hTc_eq2, fun {P u v} hreach c hcC => ?_⟩
  rcases hreach.invariants hMpav hEM hrM hrN (by omega) hno with ⟨hsep, _, hD_eq, _⟩
  have h1 : 1 ≤ ((P.parts u) ∩ Tc c).card := Finset.card_pos.mpr (hbad_meets hreach c hcC)
  have h2 : 1 ≤ ((P.parts v) ∩ Tc c).card := Finset.card_pos.mpr (hgood_meets hreach c hcC (le_of_eq (hTc_eq2 c hcC)))
  have hunion : ((P.parts u) ∩ Tc c) ∪ ((P.parts v) ∩ Tc c) = Tc c := by
    rw [← Finset.union_inter_distrib_right, hD_eq]
    exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have hdj : Disjoint ((P.parts u) ∩ Tc c) ((P.parts v) ∩ Tc c) :=
    (P.disj hsep.2.1).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum : ((P.parts u) ∩ Tc c).card + ((P.parts v) ∩ Tc c).card = 2 := by
    rw [← Finset.card_union_of_disjoint hdj, hunion, hTc_eq2 c hcC]
  exact ⟨by omega, by omega⟩

/-- **Contradiction in rank `r ≥ 4` (Section 4)**: There is NO counterexample when `r ≥ 4` and `m ≥ 3`. -/
lemma no_counterexample_rank_ge_four (hMpav : IsPaving M) (hEM : M.E = (E : Set α)) (hEN : N.E = (E : Set α))
    (hrM : rank M = r) (hrN : rank N = r) (hr4 : 4 ≤ r) (hm3 : 3 ≤ m)
    (hpartM : ∃ A : Fin m → Finset α, (∀ i, M.IsBase (A i : Set α)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = E)
    (hpartN : Nonempty (NPartition N E m))
    (hno : ∀ Q : NPartition N E m, (badParts M Q).Nonempty) : False := by
  classical
  obtain ⟨P₀, i, j, hsep₀⟩ := lemma_one hMpav hEM hEN hrM hrN (by omega) hm3 hpartM hpartN hno
  -- Pick a third part k ∉ {i, j}!
  have hex_k : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := fun t _ => by
      by_cases hti : t = i; exact Finset.mem_insert.mpr (.inl hti)
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall t hti))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hsep₀.2.1] at hc; omega
  rcases hex_k with ⟨k, hki, hkj⟩
  -- Key consequence of lemma_third: for ANY separated pair (P, u, v) and third part k' ∉ {u, v},
  -- P.parts k' is DISJOINT from M.closure (P.parts u)!
  have hthird_misses_H : ∀ {P : NPartition N E m} {u v w : Fin m},
      IsSeparated M P u v → w ≠ u → w ≠ v →
      ∀ c ∈ P.parts w, c ∉ M.closure (P.parts u : Set α) := by
    intro P u v w hsep hwu hwv
    have hthird := lemma_third hMpav hEM hrM hrN hr4 hno hsep hwu hwv
    -- Pick ANY c₀ ∈ P.parts w \ cl(P.parts u) (exists because P.parts w is a base of M, rank r, while cl(P.parts u) has rank r - 1)!
    have hu_bad : ¬ M.IsBase (P.parts u : Set α) := by
      have hx : u ∈ badParts M P := by rw [hsep.1]; simp
      exact (Finset.mem_filter.mp hx).2
    have hw_good : M.IsBase (P.parts w : Set α) := by
      by_contra hbad; have : w ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hbad⟩
      rw [hsep.1] at this; exact hwu (Finset.mem_singleton.mp this)
    have huE : (P.parts u : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E u)
    have hwE : (P.parts w : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E w)
    rcases paving_bad_rk_and_closure hMpav hrM (by omega) huE (P.card_part hrN u) hu_bad with ⟨hru, hucl⟩
    have hex_c₀ : ∃ c₀ ∈ P.parts w, c₀ ∉ M.closure (P.parts u : Set α) := by
      by_contra hall; push Not at hall
      have hsub : (P.parts w : Set α) ⊆ M.closure (P.parts u : Set α) := fun z hz => hall z (Finset.mem_coe.mp hz)
      have hrw : rk M (P.parts w : Set α) = r := by rw [rk_eq_card_of_indep hw_good.indep, P.card_part hrN w]
      have hrH : rk M (M.closure (P.parts u : Set α)) = r - 1 := by simp only [rk, Matroid.eRk_closure_eq]; exact hru
      have := rk_mono (M := M) hsub; omega
    rcases hex_c₀ with ⟨c₀, hc₀W, hc₀not⟩
    -- Swap c₀ with its allowed partner x ∈ P.parts u!
    obtain ⟨x, hxU, hWN', hUN'⟩ := exists_allowed_partner (P.isBase w) (P.isBase u) (P.disj hwu) hc₀W
    let P' := P.swap hwu.symm hxU hc₀W hUN' hWN'
    have hu_good' : M.IsBase (P'.parts u : Set α) := by
      simp only [P', NPartition.swap, ↓reduceIte]
      rw [paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset x _)).trans huE)
        (by rw [Finset.card_erase_of_mem hxU, P.card_part hrN u]) (hwE (Finset.mem_coe.mpr hc₀W)),
        hucl x hxU]
      exact hc₀not
    have hw_bad' : ¬ M.IsBase (P'.parts w : Set α) := by
      intro hgood
      rcases hno P' with ⟨t, ht⟩
      have ht_bad := (Finset.mem_filter.mp ht).2
      have htu : t ≠ u := fun h => ht_bad (h ▸ hu_good')
      have htw : t ≠ w := fun h => ht_bad (h ▸ hgood)
      have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P', NPartition.swap, htu, htw] using ht_bad⟩
      rw [hsep.1] at this; exact htu (Finset.mem_singleton.mp this)
    -- Therefore x ∈ L_{c₀} = cl(W - c₀)! Since |P.parts u ∩ T_{c₀}| = 1, x is the UNIQUE element of P.parts u in L_{c₀}!
    have hx_Lc₀ : x ∈ M.closure (((P.parts w).erase c₀ : Finset α) : Set α) := by
      by_contra hnot
      apply hw_bad'
      simp only [P', NPartition.swap, hwu, ↓reduceIte]
      exact (paving_insert_isBase_iff hMpav hrM (by omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset c₀ _)).trans hwE)
        (by rw [Finset.card_erase_of_mem hc₀W, P.card_part hrN w]) (huE (Finset.mem_coe.mpr hxU))).mpr hnot
    -- Hence P'.parts u = insert c₀ (U.erase x) misses L_{c₀} = cl(P'.parts w), so (P', w, u) IS SEPARATED!
    have hP'bad : badParts M P' = {w} := by
      ext t; simp only [badParts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases htu : t = u
      · subst htu; simp [hu_good', hwu.symm]
      · by_cases htw : t = w
        · subst htw; simp [hw_bad']
        · have ht_goodP : M.IsBase (P.parts t : Set α) := by
            by_contra hbad; have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hbad⟩
            rw [hsep.1] at this; exact htu (Finset.mem_singleton.mp this)
          simp [P', NPartition.swap, htu, htw, ht_goodP]
    have hP'w_eq : P'.parts w = insert x ((P.parts w).erase c₀) := by simp [P', NPartition.swap, hwu]
    have hP'wE : (P'.parts w : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P'.subset_E w)
    have hcl_P'w : M.closure (P'.parts w : Set α) = M.closure (((P.parts w).erase c₀ : Finset α) : Set α) := by
      rcases paving_bad_rk_and_closure hMpav hrM (by omega) hP'wE (P'.card_part hrN w) hw_bad' with ⟨_, hcl'⟩
      have hx_mem : x ∈ P'.parts w := by rw [hP'w_eq]; exact Finset.mem_insert_self _ _
      have hx_not : x ∉ (P.parts w).erase c₀ := fun h => Finset.disjoint_left.mp (P.disj hwu.symm) hxU (Finset.erase_subset _ _ h)
      rw [← hcl' x hx_mem, hP'w_eq, Finset.erase_insert hx_not]
    have hsep' : IsSeparated M P' w u := by
      refine ⟨hP'bad, hwu, fun y hy => ?_⟩
      rw [hcl_P'w]
      simp only [P', NPartition.swap, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hy
      rcases hy with rfl | ⟨hyx, hyU⟩
      · have h1 := (paving_insert_isBase_iff hMpav hrM (by omega)
          ((Finset.coe_subset.mpr (Finset.erase_subset y _)).trans hwE)
          (by rw [Finset.card_erase_of_mem hc₀W, P.card_part hrN w]) (hwE (Finset.mem_coe.mpr hc₀W))).mp
        rw [Finset.insert_erase hc₀W] at h1; exact h1 hw_good
      · intro hyLc
        have hcard1 := (hthird.2 (ReachablePair.base hsep) c₀ hc₀W).1
        have hx_in : x ∈ P.parts u ∩ (P.parts u ∪ P.parts v).filter (fun z => z ∈ M.closure (((P.parts w).erase c₀ : Finset α) : Set α)) :=
          Finset.mem_inter.mpr ⟨hxU, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxU, hx_Lc₀⟩⟩
        have hy_in : y ∈ P.parts u ∩ (P.parts u ∪ P.parts v).filter (fun z => z ∈ M.closure (((P.parts w).erase c₀ : Finset α) : Set α)) :=
          Finset.mem_inter.mpr ⟨hyU, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hyU, hyLc⟩⟩
        exact hyx (Finset.card_le_one.mp (le_of_eq hcard1) _ hy_in _ hx_in)
    -- Apply lemma_matching to the inverse swap (x ∈ P'.parts w, c₀ ∈ P'.parts u) to get back P!
    have hx_P'w : x ∈ P'.parts w := by rw [hP'w_eq]; exact Finset.mem_insert_self _ _
    have hc₀_P'u : c₀ ∈ P'.parts u := by simp [P', NPartition.swap]
    have hinvW : insert c₀ ((P'.parts w).erase x) = P.parts w := by
      have hx_not : x ∉ (P.parts w).erase c₀ := fun h => Finset.disjoint_left.mp (P.disj hwu.symm) hxU (Finset.erase_subset _ _ h)
      rw [hP'w_eq, Finset.erase_insert hx_not, Finset.insert_erase hc₀W]
    have hinvU : insert x ((P'.parts u).erase c₀) = P.parts u := by
      have hc₀_not : c₀ ∉ (P.parts u).erase x := fun h => Finset.disjoint_left.mp (P.disj hwu) hc₀W (Finset.erase_subset _ _ h)
      have hP'u : P'.parts u = insert c₀ ((P.parts u).erase x) := by simp [P', NPartition.swap]
      rw [hP'u, Finset.erase_insert hc₀_not, Finset.insert_erase hxU]
    have hsep_back := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep').2.2 hx_P'w hc₀_P'u
      (by rw [hinvW]; exact P.isBase w) (by rw [hinvU]; exact P.isBase u)
    -- hsep_back.2.1 says (P'.swap ... , u, w) is separated, and its parts u and w are P.parts u and P.parts w!
    intro c hcW
    have hcW' : c ∈ (P'.swap hsep'.2.1 hx_P'w hc₀_P'u (by rw [hinvW]; exact P.isBase w) (by rw [hinvU]; exact P.isBase u)).parts w := by
      simp [NPartition.swap, hinvW, hcW]
    have hPu' : (P'.swap hsep'.2.1 hx_P'w hc₀_P'u (by rw [hinvW]; exact P.isBase w) (by rw [hinvU]; exact P.isBase u)).parts u = P.parts u := by
      simp [NPartition.swap, hwu.symm, hinvU]
    simpa [hPu'] using hsep_back.2.1.2.2 c hcW'
  -- Now derive the final contradiction:
  -- 1. C = P₀.parts k misses every K_b = cl(P₀.parts j \ {b}) (by applying hthird_misses_H to the 1-swap neighbor (P_b, j, i))!
  have hC_misses_Kb : ∀ b ∈ P₀.parts j, ∀ c ∈ P₀.parts k,
      c ∉ M.closure (((P₀.parts j).erase b : Finset α) : Set α) := by
    intro b hbJ c hcK
    obtain ⟨a, haI, hJN', hIN'⟩ := exists_allowed_partner (P₀.isBase j) (P₀.isBase i) (P₀.disj hsep₀.2.1.symm) hbJ
    have hm := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep₀).2.2 haI hbJ hIN' hJN'
    let P_b := P₀.swap hsep₀.2.1 haI hbJ hIN' hJN'
    have hPk : P_b.parts k = P₀.parts k := by simp [P_b, NPartition.swap, hki, hkj]
    have hmiss := hthird_misses_H hm.2.1 hkj hki c (hPk.symm ▸ hcK)
    rwa [hm.2.2] at hmiss
  -- 2. Also C misses H = cl(P₀.parts i) by hthird_misses_H applied to (P₀, i, j)!
  --    Pick any c ∈ C and swap it with its allowed partner a ∈ A = P₀.parts i!
  --    The resulting pair (P', k, i) is separated (since (P₀, i, k) is separated!).
  have hsep_ik : IsSeparated M P₀ i k := ⟨hsep₀.1, hki.symm, hthird_misses_H hsep₀ hki hkj⟩
  have hCne : (P₀.parts k).Nonempty := Finset.card_pos.mp (by rw [P₀.card_part hrN k]; omega)
  rcases hCne with ⟨c, hcC⟩
  obtain ⟨a, haA, hKN', hIN'⟩ := exists_allowed_partner (P₀.isBase k) (P₀.isBase i) (P₀.disj hki) hcC
  have hm_ik := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep_ik).2.2 haA hcC hIN' hKN'
  let P' := P₀.swap hki.symm haA hcC hIN' hKN'
  -- Now apply lemma_third to the separated pair (P', k, i) with third part j (which equals P₀.parts j)!
  have hPj' : P'.parts j = P₀.parts j := by simp [P', NPartition.swap, hsep₀.2.1.symm, hkj.symm]
  have hthird' := lemma_third hMpav hEM hrM hrN hr4 hno hm_ik.2.1 hkj.symm hsep₀.2.1.symm
  -- Since (P₀.parts i ∪ P₀.parts k) ∩ cl(P₀.parts j \ {b}) = (P'.parts k ∪ P'.parts i) ∩ cl(P'.parts j \ {b}),
  -- lemma_third says BOTH P'.parts k and P'.parts i meet this set T'_b in 1 element for EVERY b ∈ P₀.parts j!
  -- In particular, for the unique b such that a ∈ K_b (wait: pick ANY b ∈ P₀.parts j!):
  -- Every b ∈ P₀.parts j has |T'_b| = 2, and T'_b ⊆ P₀.parts i ∪ P₀.parts k; since C = P₀.parts k misses ALL K_b,
  -- T'_b ⊆ P₀.parts i for ALL r values of b ∈ P₀.parts j!
  -- Thus the r pairwise disjoint sets T'_b (each of size 2) all lie inside P₀.parts i (of size r),
  -- giving 2 * r ≤ r — CONTRADICTION!!
  have hD'_eq : P'.parts k ∪ P'.parts i = P₀.parts i ∪ P₀.parts k := by
    ext x; simp only [P', NPartition.swap, hki, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨_, hx⟩) | (rfl | ⟨_, hx⟩)); exact Or.inl haA; exact Or.inr hx; exact Or.inr hcC; exact Or.inl hx
    · rintro (hx | hx)
      · by_cases hxa : x = a; subst hxa; exact Or.inl (Or.inl rfl); exact Or.inr (Or.inr ⟨hxa, hx⟩)
      · by_cases hxc : x = c; subst hxc; exact Or.inr (Or.inl rfl); exact Or.inl (Or.inr ⟨hxc, hx⟩)
  let Tb (b : α) : Finset α :=
    (P'.parts k ∪ P'.parts i).filter (fun x => x ∈ M.closure (((P'.parts j).erase b : Finset α) : Set α))
  have hTb_sub_A : ∀ b ∈ P₀.parts j, Tb b ⊆ P₀.parts i := by
    intro b hb x hx
    rcases Finset.mem_filter.mp hx with ⟨hxD, hxKb⟩
    rw [hD'_eq] at hxD; rw [hPj'] at hxKb
    rcases Finset.mem_union.mp hxD with hxA | hxC
    · exact hxA
    · exact absurd hxKb (hC_misses_Kb b hb x hxC)
  have hBj_good : M.IsBase (P₀.parts j : Set α) := by
    by_contra hbad; have : j ∈ badParts M P₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩
    rw [hsep₀.1] at this; exact hsep₀.2.1 (Finset.mem_singleton.mp this).symm
  have hTb_disj : Set.PairwiseDisjoint (P₀.parts j : Set α) Tb := by
    intro b1 hb1 b2 hb2 hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    have hxA : x ∈ P₀.parts i := hTb_sub_A b1 hb1 h1
    have hx1 : x ∈ M.closure (((P₀.parts j).erase b1 : Finset α) : Set α) := by
      simpa [Tb, hPj'] using (Finset.mem_filter.mp h1).2
    have hx2 : x ∈ M.closure (((P₀.parts j).erase b2 : Finset α) : Set α) := by
      simpa [Tb, hPj'] using (Finset.mem_filter.mp h2).2
    exact (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hBj_good hb1 hb2 hne).2 x
      (fun hxB => Finset.disjoint_left.mp (P₀.disj hsep₀.2.1) hxA hxB) hx1 hx2
  have h2r_le_r : 2 * r ≤ r := by
    calc 2 * r = ∑ _b ∈ P₀.parts j, 2 := by simp [P₀.card_part hrN j, mul_comm]
      _ = ∑ b ∈ P₀.parts j, (Tb b).card := Finset.sum_congr rfl fun b hb => (hthird'.1 b (hPj'.symm ▸ hb)).symm
      _ = ((P₀.parts j).biUnion Tb).card := (Finset.card_biUnion hTb_disj).symm
      _ ≤ (P₀.parts i).card := Finset.card_le_card (Finset.biUnion_subset.mpr hTb_sub_A)
      _ = r := P₀.card_part hrN i
  omega

/-- **Contradiction in rank `r = 3` (Section 5)**: There is NO counterexample when `r = 3` and `m ≥ 3`. -/
lemma no_counterexample_rank_three (hMpav : IsPaving M) (hEM : M.E = (E : Set α)) (hEN : N.E = (E : Set α))
    (hrM : rank M = 3) (hrN : rank N = 3) (hm3 : 3 ≤ m)
    (hpartM : ∃ A : Fin m → Finset α, (∀ i, M.IsBase (A i : Set α)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = E)
    (hpartN : Nonempty (NPartition N E m))
    (hno : ∀ Q : NPartition N E m, (badParts M Q).Nonempty) : False := by
  classical
  -- Step 1: Show that for ANY separated pair (P, i, j) and ANY third part k ∉ {i, j},
  -- P.parts k is DISJOINT from H = M.closure (P.parts i)!
  have hthird_misses_H : ∀ {P : NPartition N E m} {i j k : Fin m},
      IsSeparated M P i j → k ≠ i → k ≠ j →
      ∀ c ∈ P.parts k, c ∉ M.closure (P.parts i : Set α) := by
    intro P i j k hsep hki hkj
    let H := M.closure (P.parts i : Set α)
    let C := P.parts k
    have hi_bad : ¬ M.IsBase (P.parts i : Set α) := by
      have hx : i ∈ badParts M P := by rw [hsep.1]; simp
      exact (Finset.mem_filter.mp hx).2
    have hj_good : M.IsBase (P.parts j : Set α) := by
      by_contra hbad; have : j ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩
      rw [hsep.1] at this; exact hsep.2.1 (Finset.mem_singleton.mp this).symm
    have hk_good : M.IsBase (C : Set α) := by
      by_contra hbad; have : k ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hbad⟩
      rw [hsep.1] at this; exact hki (Finset.mem_singleton.mp this)
    have hiE : (P.parts i : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E i)
    have hjE : (P.parts j : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E j)
    have hkE : (C : Set α) ⊆ M.E := by rw [hEM]; exact Finset.coe_subset.mpr (P.subset_E k)
    rcases paving_bad_rk_and_closure hMpav hrM (by omega) hiE (P.card_part hrN i) hi_bad with ⟨hri, _⟩
    -- Count |C \ H| ∈ {0, 1, 2, 3}:
    -- • |C \ H| = 0 impossible (C is a base of rank 3, rk H = 2).
    -- • |C \ H| = 2 impossible (two-element repair!).
    -- • |C \ H| = 1 excluded by the rank-3 line argument!
    -- • Hence |C \ H| = 3, i.e., C misses H!
    let Cout := C.filter (fun c => c ∉ H)
    have hCout_le : Cout.card ≤ 3 := (Finset.card_filter_le _ _).trans (le_of_eq (P.card_part hrN k))
    have hCout_ne0 : Cout.card ≠ 0 := by
      intro h0
      have hsub : (C : Set α) ⊆ H := fun x hx => by
        by_contra hnot
        have : x ∈ Cout := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, hnot⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty x this
      have hrC : rk M (C : Set α) = 3 := by rw [rk_eq_card_of_indep hk_good.indep, P.card_part hrN k]
      have hrH : rk M H = 2 := by simp only [H, rk, Matroid.eRk_closure_eq]; exact hri
      have := rk_mono (M := M) hsub; omega
    have hCout_ne2 : Cout.card ≠ 2 := by
      intro h2
      obtain ⟨a, haA, c, hcC, hAN', hCN', hAM', hCM'⟩ :=
        paving_two_outside_repair hMpav hEM hrM hrN (by omega) (P.isBase i) (P.isBase k)
          (P.disj hki.symm) (P.subset_E i) (P.subset_E k) hi_bad h2
      let P' := P.swap hki.symm haA hcC hAN' hCN'
      rcases hno P' with ⟨t, ht⟩
      have ht_bad := (Finset.mem_filter.mp ht).2
      have hti : t ≠ i := fun h => ht_bad (by subst h; simpa [P', NPartition.swap] using hAM')
      have htk : t ≠ k := fun h => ht_bad (by subst h; simpa [P', NPartition.swap, hki] using hCM')
      have : t ∈ badParts M P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P', NPartition.swap, hti, htk] using ht_bad⟩
      rw [hsep.1] at this; exact hti (Finset.mem_singleton.mp this)
    have hCout_ne1 : Cout.card ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.mp h1 with ⟨c₀, hc₀_eq⟩
      have hc₀_in : c₀ ∈ Cout := by rw [hc₀_eq]; exact Finset.mem_singleton_self c₀
      have hc₀C : c₀ ∈ C := (Finset.mem_filter.mp hc₀_in).1
      have hc₀_notH : c₀ ∉ H := (Finset.mem_filter.mp hc₀_in).2
      have hCer_card : (C.erase c₀).card = 2 := by rw [Finset.card_erase_of_mem hc₀C, P.card_part hrN k]
      rcases Finset.card_eq_two.mp hCer_card with ⟨c₁, c₂, hc12, hCer⟩
      have hc₁C : c₁ ∈ C := (Finset.mem_erase.mp (hCer.symm ▸ Finset.mem_insert_self c₁ {c₂})).2
      have hc₂C : c₂ ∈ C := (Finset.mem_erase.mp (hCer.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).2
      have hc₁_ne : c₁ ≠ c₀ := (Finset.mem_erase.mp (hCer.symm ▸ Finset.mem_insert_self c₁ {c₂})).1
      have hc₂_ne : c₂ ≠ c₀ := (Finset.mem_erase.mp (hCer.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).1
      have hc₁H : c₁ ∈ H := by
        by_contra hnot
        have : c₁ ∈ Cout := Finset.mem_filter.mpr ⟨hc₁C, hnot⟩
        rw [hc₀_eq] at this; exact hc₁_ne (Finset.mem_singleton.mp this)
      have hc₂H : c₂ ∈ H := by
        by_contra hnot
        have : c₂ ∈ Cout := Finset.mem_filter.mpr ⟨hc₂C, hnot⟩
        rw [hc₀_eq] at this; exact hc₂_ne (Finset.mem_singleton.mp this)
      have hLc₀_eq_H : M.closure ((C.erase c₀ : Finset α) : Set α) = H := by
        have hsub : ((C.erase c₀ : Finset α) : Set α) ⊆ H := by
          rw [hCer]; intro z hz
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | h2
          · exact hc₁H
          · rw [Finset.mem_singleton.mp h2]; exact hc₂H
        have hind : M.Indep ((C.erase c₀ : Finset α) : Set α) :=
          hk_good.indep.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))
        have hr1 : rk M ((C.erase c₀ : Finset α) : Set α) = 2 := by rw [rk_eq_card_of_indep hind, hCer_card]
        have hrH : rk M H = 2 := by simp only [H, rk, Matroid.eRk_closure_eq]; exact hri
        simpa [H] using closure_eq_closure_of_subset_of_rk_ge (M := M) hsub (by omega)
      -- For every b ∈ B = P.parts j:
      -- (1) K_b meets H at most in a_b (1 element! Since K_b ≠ H, |K_b ∩ H| ≤ 1!), so c₁, c₂ ∉ K_b!
      -- (2) If c₀ ∈ K_b, then |C \ K_b| = 2, allowing two-element repair of B_b!
      -- (3) Hence C misses K_b, so (P_b, j, k) is separated!
      -- (4) In (P_b, j, k), the unique partner of c₀ lies in cl(C - c₀) = H, hence MUST be a_b;
      --     therefore the two elements of B - b must be partnered with c₁ and c₂, hence lie one in L_{c₁} and one in L_{c₂}!
      let Lc1 := M.closure ((C.erase c₁ : Finset α) : Set α)
      let Lc2 := M.closure ((C.erase c₂ : Finset α) : Set α)
      have hB_split : ∀ b ∈ P.parts j,
          (∃ x ∈ (P.parts j).erase b, x ∈ Lc1) ∧ (∃ y ∈ (P.parts j).erase b, y ∈ Lc2) := by
        intro b hbB
        obtain ⟨a, haA, hJN', hIN'⟩ := exists_allowed_partner (P.isBase j) (P.isBase i) (P.disj hsep.2.1.symm) hbB
        have hm := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep).2.2 haA hbB hIN' hJN'
        let P_b := P.swap hsep.2.1 haA hbB hIN' hJN'
        let Kb := M.closure (((P.parts j).erase b : Finset α) : Set α)
        have hKb_ne_H : Kb ≠ H := by
          intro hEq
          have her_ne : ((P.parts j).erase b).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbB, P.card_part hrN j]; omega)
          rcases her_ne with ⟨b', hb'⟩
          have hb'B : b' ∈ P.parts j := (Finset.mem_erase.mp hb').2
          have hb'Kb : b' ∈ Kb := M.subset_closure _ ((Finset.coe_subset.mpr (Finset.erase_subset b _)).trans hjE) (Finset.mem_coe.mpr hb')
          exact hsep.2.2 b' hb'B (by rw [hEq] at hb'Kb; exact hb'Kb)
        have hrKb : rk M Kb = 2 := by
          rw [show Kb = M.closure (((P.parts j).erase b : Finset α) : Set α) by rfl, rk_closure]
          rw [rk_eq_card_of_indep (hj_good.indep.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))),
            Finset.card_erase_of_mem hbB, P.card_part hrN j]
        have hrH : rk M H = 2 := by simp only [H, rk, Matroid.eRk_closure_eq]; exact hri
        have haH : a ∈ H := M.subset_closure _ hiE (Finset.mem_coe.mpr haA)
        have hc1_not_Kb : c₁ ∉ Kb := by
          intro h1
          have hne_a : c₁ ≠ a := fun h => Finset.disjoint_left.mp (P.disj hki) hc₁C (h ▸ haA)
          have hle := paving_distinct_hyperplanes_inter_le hMpav hrM (by omega)
            (M.isFlat_closure _) (M.isFlat_closure _) hrKb hrH hKb_ne_H {a, c₁}
            (by intro z hz; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | h2; exact hm.1; rw [Finset.mem_singleton.mp h2]; exact h1)
            (by intro z hz; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | h2; exact haH; rw [Finset.mem_singleton.mp h2]; exact hc₁H)
          rw [Finset.card_pair hne_a.symm] at hle; omega
        have hc2_not_Kb : c₂ ∉ Kb := by
          intro h2
          have hne_a : c₂ ≠ a := fun h => Finset.disjoint_left.mp (P.disj hki) hc₂C (h ▸ haA)
          have hle := paving_distinct_hyperplanes_inter_le hMpav hrM (by omega)
            (M.isFlat_closure _) (M.isFlat_closure _) hrKb hrH hKb_ne_H {a, c₂}
            (by intro z hz; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | h3; exact hm.1; rw [Finset.mem_singleton.mp h3]; exact h2)
            (by intro z hz; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | h3; exact haH; rw [Finset.mem_singleton.mp h3]; exact hc₂H)
          rw [Finset.card_pair hne_a.symm] at hle; omega
        have hc0_not_Kb : c₀ ∉ Kb := by
          intro h0
          -- Then C \ Kb = {c₁, c₂} has size 2, so two-element repair on (P_b, j, k) gives a common base partition!
          have hPk' : P_b.parts k = C := by simp [C, P_b, NPartition.swap, hki, hkj]
          have hfilt2 : ((P_b.parts k).filter (fun x => x ∉ M.closure (P_b.parts j : Set α))).card = 2 := by
            rw [hPk', hm.2.2]
            have hEq : C.filter (fun x => x ∉ Kb) = {c₁, c₂} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hxC, hxnot⟩
                have hxne0 : x ≠ c₀ := fun h => hxnot (h ▸ h0)
                have : x ∈ C.erase c₀ := Finset.mem_erase.mpr ⟨hxne0, hxC⟩
                rw [hCer] at this; exact Finset.mem_insert.mp this |>.imp id Finset.mem_singleton.mp
              · rintro (rfl | rfl); exact ⟨hc₁C, hc1_not_Kb⟩; exact ⟨hc₂C, hc2_not_Kb⟩
            rw [hEq, Finset.card_pair hc12]
          have hj_bad' : ¬ M.IsBase (P_b.parts j : Set α) :=
            by
              have ht : j ∈ badParts M P_b := by rw [hm.2.1.1]; simp
              exact (Finset.mem_filter.mp ht).2
          obtain ⟨x, hxJ, y, hyK, hJN2, hKN2, hJM2, hKM2⟩ :=
            paving_two_outside_repair hMpav hEM hrM hrN (by omega) (P_b.isBase j) (P_b.isBase k)
              (P_b.disj hkj.symm) (P_b.subset_E j) (P_b.subset_E k) hj_bad' hfilt2
          let P'' := P_b.swap hkj.symm hxJ hyK hJN2 hKN2
          rcases hno P'' with ⟨t, ht⟩
          have ht_bad := (Finset.mem_filter.mp ht).2
          have htj : t ≠ j := fun h => ht_bad (by subst h; simpa [P'', NPartition.swap] using hJM2)
          have htk : t ≠ k := fun h => ht_bad (by subst h; simpa [P'', NPartition.swap, hkj] using hKM2)
          have : t ∈ badParts M P_b := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simpa [P'', NPartition.swap, htj, htk] using ht_bad⟩
          rw [hm.2.1.1] at this; exact htj (Finset.mem_singleton.mp this)
        -- Hence (P_b, j, k) is separated!
        have hPk' : P_b.parts k = C := by simp [C, P_b, NPartition.swap, hki, hkj]
        have hsep_jk : IsSeparated M P_b j k := by
          refine ⟨hm.2.1.1, hkj.symm, fun x hx => ?_⟩
          rw [hm.2.2]
          rw [hPk'] at hx
          by_cases hx0 : x = c₀
          · exact hx0 ▸ hc0_not_Kb
          · have : x ∈ C.erase c₀ := Finset.mem_erase.mpr ⟨hx0, hx⟩
            rw [hCer] at this
            rcases Finset.mem_insert.mp this with rfl | h2
            · exact hc1_not_Kb
            · exact Finset.mem_singleton.mp h2 ▸ hc2_not_Kb
        -- Apply lemma_matching to (P_b, j, k)!
        have hm_jk := lemma_matching hMpav hEM hrM hrN (by omega) hno hsep_jk
        have hPbj : P_b.parts j = insert a ((P.parts j).erase b) := by simp [P_b, NPartition.swap, hsep.2.1.symm]
        -- For c₁ ∈ C, its partner x₁ ∈ P_b.parts j lies in Lc1; can x₁ = a?
        -- No! If x₁ = a, then a ∈ Lc1 ∩ H! Wait: since c₀ has partner in L_{c₀} = H, and L_{c₀}, Lc1, Lc2
        -- are pairwise disjoint outside C (and P_b.parts j is disjoint from C!), a ∈ H = L_{c₀} implies a ∉ Lc1 and a ∉ Lc2!
        have ha_not_C : a ∉ C := fun h => Finset.disjoint_left.mp (P.disj hki) h haA
        have ha_not_Lc1 : a ∉ Lc1 :=
          (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hk_good hc₀C hc₁C hc₁_ne.symm).2 a ha_not_C (hLc₀_eq_H.symm ▸ haH)
        have ha_not_Lc2 : a ∉ Lc2 :=
          (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hk_good hc₀C hc₂C hc₂_ne.symm).2 a ha_not_C (hLc₀_eq_H.symm ▸ haH)
        rcases hm_jk.1 c₁ (hPk'.symm ▸ hc₁C) with ⟨x₁, ⟨hx₁J, hJ1, hK1⟩, _⟩
        have hx₁_Lc1 : x₁ ∈ Lc1 := by
          have := (hm_jk.2.2 hx₁J (hPk'.symm ▸ hc₁C) hJ1 hK1).1
          rwa [hPk'] at this
        have hx₁_er : x₁ ∈ (P.parts j).erase b := by
          rw [hPbj] at hx₁J
          rcases Finset.mem_insert.mp hx₁J with rfl | h'
          · exact absurd hx₁_Lc1 ha_not_Lc1
          · exact h'
        rcases hm_jk.1 c₂ (hPk'.symm ▸ hc₂C) with ⟨x₂, ⟨hx₂J, hJ2, hK2⟩, _⟩
        have hx₂_Lc2 : x₂ ∈ Lc2 := by
          have := (hm_jk.2.2 hx₂J (hPk'.symm ▸ hc₂C) hJ2 hK2).1
          rwa [hPk'] at this
        have hx₂_er : x₂ ∈ (P.parts j).erase b := by
          rw [hPbj] at hx₂J
          rcases Finset.mem_insert.mp hx₂J with rfl | h'
          · exact absurd hx₂_Lc2 ha_not_Lc2
          · exact h'
        exact ⟨⟨x₁, hx₁_er, hx₁_Lc1⟩, ⟨x₂, hx₂_er, hx₂_Lc2⟩⟩
      -- Now we have a 3-element set B = {b₁, b₂, b₃} and two disjoint sets Lc1, Lc2 (disjoint on B!)
      -- such that EVERY 2-element subset of B hits BOTH Lc1 and Lc2 — IMPOSSIBLE by pigeonhole!
      have hB3 : (P.parts j).card = 3 := P.card_part hrN j
      rcases Finset.card_eq_three.mp hB3 with ⟨b₁, b₂, b₃, h12, h13, h23, hBeq⟩
      have hdj12 : ∀ b ∈ P.parts j, ¬ (b ∈ Lc1 ∧ b ∈ Lc2) := fun b hb ⟨h1, h2⟩ =>
        (paving_base_hyperplanes_disjoint_outside hMpav hrM (by omega) hk_good hc₁C hc₂C hc12).2 b
          (fun hbC => Finset.disjoint_left.mp (P.disj hkj) hbC hb) h1 h2
      have hsub1 : (P.parts j).erase b₁ = {b₂, b₃} := by rw [hBeq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
      have hsub2 : (P.parts j).erase b₂ = {b₁, b₃} := by rw [hBeq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
      have hsub3 : (P.parts j).erase b₃ = {b₁, b₂} := by rw [hBeq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
      have hb₁B : b₁ ∈ P.parts j := by rw [hBeq]; simp
      have hb₂B : b₂ ∈ P.parts j := by rw [hBeq]; simp
      have hb₃B : b₃ ∈ P.parts j := by rw [hBeq]; simp
      have s1 := hB_split b₁ hb₁B
      have s2 := hB_split b₂ hb₂B
      have s3 := hB_split b₃ hb₃B
      rw [hsub1] at s1; rw [hsub2] at s2; rw [hsub3] at s3
      -- Each of {b₂, b₃}, {b₁, b₃}, {b₁, b₂} has an element in Lc1 and an element in Lc2;
      -- since Lc1 and Lc2 are disjoint on {b₁, b₂, b₃}, at least two of b₁, b₂, b₃ are in the same class,
      -- so that pair misses the other class!
      have h1 : (b₂ ∈ Lc1 ∨ b₃ ∈ Lc1) ∧ (b₂ ∈ Lc2 ∨ b₃ ∈ Lc2) := by
        rcases s1 with ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        constructor
        · rcases hx with rfl | rfl; exact .inl hx1; exact .inr hx1
        · rcases hy with rfl | rfl; exact .inl hy2; exact .inr hy2

      have h2 : (b₁ ∈ Lc1 ∨ b₃ ∈ Lc1) ∧ (b₁ ∈ Lc2 ∨ b₃ ∈ Lc2) := by
        rcases s2 with ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        constructor
        · rcases hx with rfl | rfl; exact .inl hx1; exact .inr hx1
        · rcases hy with rfl | rfl; exact .inl hy2; exact .inr hy2

      have h3 : (b₁ ∈ Lc1 ∨ b₂ ∈ Lc1) ∧ (b₁ ∈ Lc2 ∨ b₂ ∈ Lc2) := by
        rcases s3 with ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        constructor
        · rcases hx with rfl | rfl; exact .inl hx1; exact .inr hx1
        · rcases hy with rfl | rfl; exact .inl hy2; exact .inr hy2

      have d1 := hdj12 b₁ hb₁B; have d2 := hdj12 b₂ hb₂B; have d3 := hdj12 b₃ hb₃B
      clear * - h1 h2 h3 d1 d2 d3
      tauto
    -- Therefore Cout.card = 3 = C.card, so every c ∈ C lies outside H!
    have hCout_eq3 : Cout.card = C.card := by rw [P.card_part hrN k]; omega
    have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hCout_eq3.symm)
    intro c hc
    have : c ∈ Cout := by unfold Cout; rw [hEq]; exact hc
    exact (Finset.mem_filter.mp this).2
  -- Step 2: Final contradiction!
  -- Start with a separated pair (P₀, i, j) and a third part k ∉ {i, j}.
  obtain ⟨P₀, i, j, hsep₀⟩ := lemma_one hMpav hEM hEN hrM hrN (by omega) hm3 hpartM hpartN hno
  have hex_k : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := fun t _ => by
      by_cases hti : t = i; exact Finset.mem_insert.mpr (.inl hti)
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall t hti))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hsep₀.2.1] at hc; omega
  rcases hex_k with ⟨k, hki, hkj⟩
  -- (a) Applying hthird_misses_H to (P₀, i, j) shows (P₀, i, k) is also separated!
  have hsep_ik : IsSeparated M P₀ i k := ⟨hsep₀.1, hki.symm, hthird_misses_H hsep₀ hki hkj⟩
  -- (b) Applying hthird_misses_H to each 1-swap neighbor (P_b, j, i) shows C misses every K_b!
  -- (c) Symmetrically, applying hthird_misses_H to each 1-swap neighbor (P_c, k, i) of (P₀, i, k) shows B misses every L_c!
  have hB_misses_Lc : ∀ c ∈ P₀.parts k, ∀ b ∈ P₀.parts j,
      b ∉ M.closure (((P₀.parts k).erase c : Finset α) : Set α) := by
    intro c hcC b hbB
    obtain ⟨a, haA, hKN', hIN'⟩ := exists_allowed_partner (P₀.isBase k) (P₀.isBase i) (P₀.disj hki) hcC
    have hm := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep_ik).2.2 haA hcC hIN' hKN'
    let P_c := P₀.swap hki.symm haA hcC hIN' hKN'
    have hPj : P_c.parts j = P₀.parts j := by simp [P_c, NPartition.swap, hsep₀.2.1.symm, hkj.symm]
    have hmiss := hthird_misses_H hm.2.1 hkj.symm hsep₀.2.1.symm b (hPj.symm ▸ hbB)
    rwa [hm.2.2] at hmiss
  -- (d) Now pick ANY b ∈ P₀.parts j, swap it with its partner a ∈ P₀.parts i to get (P_b, j, i).
  --     Then (P_b, j, k) is separated (since C misses K_b = cl(P_b.parts j))!
  --     Pick ANY b' ∈ (P₀.parts j).erase b ⊆ P_b.parts j!
  --     By lemma_matching on (P_b, j, k), b' has a partner c ∈ P_b.parts k = C, so b' ∈ L_c — contradicting (c)!!
  have hBne : (P₀.parts j).Nonempty := Finset.card_pos.mp (by rw [P₀.card_part hrN j]; omega)
  rcases hBne with ⟨b, hbB⟩
  obtain ⟨a, haA, hJN', hIN'⟩ := exists_allowed_partner (P₀.isBase j) (P₀.isBase i) (P₀.disj hsep₀.2.1.symm) hbB
  have hm_b := (lemma_matching hMpav hEM hrM hrN (by omega) hno hsep₀).2.2 haA hbB hIN' hJN'
  let P_b := P₀.swap hsep₀.2.1 haA hbB hIN' hJN'
  have hPk' : P_b.parts k = P₀.parts k := by simp [P_b, NPartition.swap, hki, hkj]
  have hsep_jk : IsSeparated M P_b j k :=
    ⟨hm_b.2.1.1, hkj.symm, hthird_misses_H hm_b.2.1 hkj hki⟩
  have her_ne : ((P₀.parts j).erase b).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbB, P₀.card_part hrN j]; omega)
  rcases her_ne with ⟨b', hb'er⟩
  have hb'_Pbj : b' ∈ P_b.parts j := by
    simp only [P_b, NPartition.swap, hsep₀.2.1.symm, ↓reduceIte]
    exact Finset.mem_insert_of_mem hb'er
  have hm_jk := lemma_matching hMpav hEM hrM hrN (by omega) hno hsep_jk
  rcases hm_jk.2.1 b' hb'_Pbj with ⟨c, ⟨hcK, hJ2, hK2⟩, _⟩
  have hb'_Lc := (hm_jk.2.2 hb'_Pbj hcK hJ2 hK2).1
  rw [hPk'] at hcK hb'_Lc
  exact hB_misses_Lc c hcK b' (Finset.mem_erase.mp hb'er).2 hb'_Lc

/-- Equal-rank common base partition theorem for `m ≥ 3` and any rank `r ≥ 1`. -/
theorem common_base_partition (hMpav : IsPaving M) (hEM : M.E = (E : Set α)) (hEN : N.E = (E : Set α))
    (hrM : rank M = r) (hrN : rank N = r) (hm3 : 3 ≤ m)
    (hpartM : ∃ A : Fin m → Finset α, (∀ i, M.IsBase (A i : Set α)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = E)
    (hpartN : ∃ B : Fin m → Finset α, (∀ i, N.IsBase (B i : Set α)) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = E) :
    ∃ C : Fin m → Finset α,
      (∀ i, M.IsBase (C i : Set α) ∧ N.IsBase (C i : Set α)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      Finset.univ.biUnion C = E := by
  classical
  rcases hpartN with ⟨B, hBb, hBd, hBc⟩
  by_cases hr0 : r = 0
  · refine ⟨B, fun i => ⟨?_, hBb i⟩, hBd, hBc⟩
    have hBi0 : B i = ∅ := Finset.card_eq_zero.mp (by rw [card_eq_rank_of_isBase (hBb i), hrN, hr0])
    rw [hBi0, isBase_iff_indep_ncard (∅ : Finset α).finite_toSet, hrM, hr0]; simp
  · by_cases hr1 : r = 1
    · -- Rank 1: every singleton is a base in both M and N!
      refine ⟨B, fun i => ⟨?_, hBb i⟩, hBd, hBc⟩
      have hBi1 : (B i).card = 1 := by rw [card_eq_rank_of_isBase (hBb i), hrN, hr1]
      rcases Finset.card_eq_one.mp hBi1 with ⟨x, hx⟩
      have hxE : x ∈ E := by rw [← hBc]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx.symm ▸ Finset.mem_singleton_self x⟩
      rcases hpartM with ⟨A, hAb, _, hAc⟩
      rcases Finset.mem_biUnion.mp (hAc.symm ▸ hxE) with ⟨t, _, hxt⟩
      have hxInd : M.Indep ({x} : Set α) := ((hAb t).indep.isNonloop_of_mem (Finset.mem_coe.mpr hxt)).indep
      rw [hx, isBase_iff_indep_ncard ({x} : Finset α).finite_toSet, Set.ncard_coe_finset,
        Finset.card_singleton, hrM, hr1, Finset.coe_singleton]
      exact ⟨hxInd, rfl⟩
    · by_cases hr2 : r = 2
      · exact common_base_partition_rank_two E hEM hEN (hrM.trans hr2) (hrN.trans hr2) (by omega) hpartM ⟨B, hBb, hBd, hBc⟩
      · -- r ≥ 3: proof by contradiction using rank = 3 and rank ≥ 4!
        by_contra hno_ex
        have hno : ∀ Q : NPartition N E m, (badParts M Q).Nonempty := by
          intro Q
          by_contra hemp
          apply hno_ex
          refine ⟨Q.parts, fun i => ⟨?_, Q.isBase i⟩, Q.disj, Q.cover⟩
          by_contra hbad
          exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbad⟩⟩
        have hne : Nonempty (NPartition N E m) := ⟨⟨B, hBb, hBd, hBc⟩⟩
        by_cases hr3 : r = 3
        · exact no_counterexample_rank_three hMpav hEM hEN (hrM.trans hr3) (hrN.trans hr3) hm3 hpartM hne hno
        · exact no_counterexample_rank_ge_four hMpav hEM hEN hrM hrN (by omega) hm3 hpartM hne hno

end BasePartition

end RotaSeries.P03
