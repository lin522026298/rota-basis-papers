module
public import RotaSeries.P03.Base
public import RotaSeries.Common

/-!
# Paper 03: Common Colourings of Two Matroids When One Is Paving

Complete, self-contained, unconditional Lean 4 formalization of all results in `input/03/main.tex`:
- **Sharpness for `m = 2`**: `example_m_eq_two_sharp` — `M(K_4)` and the opposite-edge partition matroid
  each partition into 2 bases, yet admit no common 2-colouring.
- **Section 2 Reduction**: equitable independent partitions, rank-`r` truncation and extension by `mr - |E|`
  elements, and rank-2 common colouring via `equitable_bipartite_edge_coloring`.
- **Lemma 3.1 (`one`)**: `lemma_one` — existence of a separated pair `(A, B)`.
- **Lemma 3.2 (`matching`)**: `lemma_matching` — allowed swaps between a separated pair form a perfect
  matching, each producing a separated pair with roles reversed.
- **Lemma 4.1 (`third`)**: `lemma_third` — in rank `r ≥ 4`, the sets `T_c = (A ∪ B) ∩ cl(C \ {c})` all
  have size 2, each reachable part meets each `T_c` once, and every allowed swap exchanges the two members
  of one `T_c`.
- **Theorem 1.1 (`main`)**: `thm_main` — For `m ≥ 3` and finite matroids `M, N` on `E` with `M` paving,
  if each is covered by `m` independent sets, then `E` partitions into `m` common independent sets of sizes
  `⌊|E|/m⌋` or `⌈|E|/m⌉`.
-/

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

/-! ## Section 6: Main Theorem (`main`) -/

/-- **Theorem 1.1 (`main`)**: Let `M, N` be finite matroids on the same finite ground set `E`,
with `M` paving, and let `m ≥ 3`. If `E` is the union of `m` independent sets in each of `M` and `N`,
then `E` admits a partition into `m` common independent sets of sizes `⌊|E|/m⌋` or `⌈|E|/m⌉`
(i.e. differing in size by at most `1`). -/
theorem thm_main {M N : Matroid α} [M.Finite] [N.Finite] (E : Finset α)
    (hEM : M.E = (E : Set α)) (hEN : N.E = (E : Set α))
    (hMpav : IsPaving M) {m : ℕ} (hm : 3 ≤ m)
    (hcovM : ∃ A : Fin m → Finset α, (∀ i, M.Indep (A i : Set α)) ∧ Finset.univ.biUnion A = E)
    (hcovN : ∃ B : Fin m → Finset α, (∀ i, N.Indep (B i : Set α)) ∧ Finset.univ.biUnion B = E) :
    ∃ C : Fin m → Finset α,
      (∀ i, M.Indep (C i : Set α) ∧ N.Indep (C i : Set α)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      Finset.univ.biUnion C = E ∧
      (∀ i : Fin m, (C i).card = E.card / m ∨ (C i).card = (E.card + m - 1) / m) := by
  classical
  -- Base case: E = ∅!
  by_cases hE0 : E = ∅
  · subst hE0
    refine ⟨fun _ => ∅, fun _ => ⟨by simp, by simp⟩, fun _ _ _ => Finset.disjoint_empty_left _, by ext; simp, fun _ => ?_⟩
    left; simp
  -- Make both covers into equitable partitions A and B!
  obtain ⟨A, hAind, hAd, hAc, hAeq⟩ := exists_equitable_indep_partition E hEM (by omega) hcovM
  obtain ⟨B, hBind, hBd, hBc, hBeq⟩ := exists_equitable_indep_partition E hEN (by omega) hcovN
  let r : ℕ := (E.card + m - 1) / m
  have hr_pos : 0 < r := by
    have hEpos : 0 < E.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE0)
    dsimp only [r]
    exact Nat.div_pos (by omega) (by omega)
  have hE_le_mr : E.card ≤ m * r := by
    dsimp only [r]
    have h1 := Nat.div_add_mod (E.card + m - 1) m
    have h2 : (E.card + m - 1) % m < m := Nat.mod_lt _ (by omega)
    omega
  have hmr_lt : m * (r - 1) < E.card := by
    dsimp only [r]
    have h1 := Nat.div_add_mod (E.card + m - 1) m
    have h2 : (E.card + m - 1) % m < m := Nat.mod_lt _ (by omega)
    have hmul : m * ((E.card + m - 1) / m - 1) + m = m * ((E.card + m - 1) / m) := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  -- Check that every part of A and B has size r - 1 or r!
  have hA_size : ∀ i : Fin m, (A i).card = r - 1 ∨ (A i).card = r := by
    have hsum : ∑ i : Fin m, (A i).card = E.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hne => hAd hne), hAc]
    intro i
    by_contra hnot
    by_cases hlt : (A i).card < r - 1
    · have hle : ∀ j : Fin m, (A j).card ≤ r - 1 := fun j => by have := hAeq j i; omega
      have hsum_le : ∑ j : Fin m, (A j).card ≤ m * (r - 1) := by
        calc ∑ j : Fin m, (A j).card ≤ ∑ _j : Fin m, (r - 1) := Finset.sum_le_sum fun j _ => hle j
          _ = m * (r - 1) := by simp
      omega
    · have hgt : r < (A i).card := by omega
      have hge : ∀ j : Fin m, r ≤ (A j).card := fun j => by have := hAeq i j; omega
      have hsum_gt := Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hgt⟩
      simp at hsum_gt; omega
  have hB_size : ∀ i : Fin m, (B i).card = r - 1 ∨ (B i).card = r := by
    have hsum : ∑ i : Fin m, (B i).card = E.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hne => hBd hne), hBc]
    intro i
    by_contra hnot
    by_cases hlt : (B i).card < r - 1
    · have hle : ∀ j : Fin m, (B j).card ≤ r - 1 := fun j => by have := hBeq j i; omega
      have hsum_le : ∑ j : Fin m, (B j).card ≤ m * (r - 1) := by
        calc ∑ j : Fin m, (B j).card ≤ ∑ _j : Fin m, (r - 1) := Finset.sum_le_sum fun j _ => hle j
          _ = m * (r - 1) := by simp
      omega
    · have hgt : r < (B i).card := by omega
      have hge : ∀ j : Fin m, r ≤ (B j).card := fun j => by have := hBeq i j; omega
      have hsum_gt := Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hgt⟩
      simp at hsum_gt; omega
  -- Moreover, r ≤ rank M (since at least one A i has size r!)
  have hr_le_rankM : r ≤ rank M := by
    have hex : ∃ i : Fin m, (A i).card = r := by
      by_contra hno; push Not at hno
      have hle : ∀ i : Fin m, (A i).card ≤ r - 1 := fun i => by rcases hA_size i with h | h; omega; exact absurd h (hno i)
      have hsum : E.card = ∑ i : Fin m, (A i).card := by
        rw [← Finset.card_biUnion (fun i _ j _ hne => hAd hne), hAc]
      have : E.card ≤ m * (r - 1) := by
        rw [hsum]; calc ∑ i : Fin m, (A i).card ≤ ∑ _i : Fin m, (r - 1) := Finset.sum_le_sum fun i _ => hle i
          _ = m * (r - 1) := by simp
      omega
    rcases hex with ⟨i, hi⟩
    rw [← hi, ← rk_eq_card_of_indep (hAind i)]
    exact rk_le_rank _
  -- Build extended ground set E' := E ⊕ Fin d where d = m * r - E.card < m!
  let d : ℕ := m * r - E.card
  let E' : Finset (α ⊕ Fin d) := E.image Sum.inl ∪ Finset.univ.image Sum.inr
  let leftOf (I : Finset (α ⊕ Fin d)) : Finset α := I.biUnion fun
    | Sum.inl x => {x}
    | Sum.inr _ => ∅
  let rightOf (I : Finset (α ⊕ Fin d)) : Finset (Fin d) := I.biUnion fun
    | Sum.inl _ => ∅
    | Sum.inr y => {y}
  have hmem_leftOf : ∀ (I : Finset (α ⊕ Fin d)) (x : α), x ∈ leftOf I ↔ Sum.inl x ∈ I := by
    intro I x; simp only [leftOf, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hx⟩; cases a with
      | inl y => have := Finset.mem_singleton.mp hx; subst this; exact ha
      | inr _ => exact absurd hx (Finset.notMem_empty _)
    · intro h; exact ⟨Sum.inl x, h, Finset.mem_singleton_self x⟩
  have hmem_rightOf : ∀ (I : Finset (α ⊕ Fin d)) (y : Fin d), y ∈ rightOf I ↔ Sum.inr y ∈ I := by
    intro I y; simp only [rightOf, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hy⟩; cases a with
      | inl _ => exact absurd hy (Finset.notMem_empty _)
      | inr z => have := Finset.mem_singleton.mp hy; subst this; exact ha
    · intro h; exact ⟨Sum.inr y, h, Finset.mem_singleton_self y⟩
  have hcard_split : ∀ I : Finset (α ⊕ Fin d), I.card = (leftOf I).card + (rightOf I).card := by
    intro I
    have hunion : (leftOf I).image Sum.inl ∪ (rightOf I).image Sum.inr = I := by
      ext a; cases a with
      | inl x => simp [hmem_leftOf]
      | inr y => simp [hmem_rightOf]
    have hdj : Disjoint ((leftOf I).image Sum.inl) ((rightOf I).image Sum.inr) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    conv => lhs; rw [← hunion]
    rw [Finset.card_union_of_disjoint hdj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hleft_sub : ∀ {I J : Finset (α ⊕ Fin d)}, I ⊆ J → leftOf I ⊆ leftOf J :=
    fun h x hx => (hmem_leftOf _ _).mpr (h ((hmem_leftOf _ _).mp hx))
  have hright_sub : ∀ {I J : Finset (α ⊕ Fin d)}, I ⊆ J → rightOf I ⊆ rightOf J :=
    fun h y hy => (hmem_rightOf _ _).mpr (h ((hmem_rightOf _ _).mp hy))
  -- Construct M' on E': Indep I ↔ I ⊆ E' ∧ I.card ≤ r ∧ M.Indep (leftOf I)!
  let M' : Matroid (α ⊕ Fin d) := (IndepMatroid.ofFinset (E := (E' : Set (α ⊕ Fin d)))
    (Indep := fun I : Finset (α ⊕ Fin d) => I ⊆ E' ∧ I.card ≤ r ∧ M.Indep (leftOf I : Set α))
    (indep_empty := ⟨ Finset.empty_subset _, Nat.zero_le r, by simp [leftOf]⟩)
    (indep_subset := fun I J ⟨hJE, hJc, hJM⟩ hIJ =>
      ⟨hIJ.trans hJE, (Finset.card_le_card hIJ).trans hJc,
       hJM.subset (Finset.coe_subset.mpr (hleft_sub hIJ))⟩)
    (indep_aug := by
      intro I J ⟨hIE, hIc, hIM⟩ ⟨hJE, hJc, hJM⟩ hlt
      by_cases hL : (leftOf I).card < (leftOf J).card
      · have hlt_enc : ((leftOf I : Finset α) : Set α).encard < ((leftOf J : Finset α) : Set α).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hL
        obtain ⟨x, hxJ, hxInd⟩ := hIM.augment hJM hlt_enc
        have hx_in : Sum.inl x ∈ J := (hmem_leftOf J x).mp (Finset.mem_coe.mp hxJ.1)
        have hx_not : Sum.inl x ∉ I := fun h => hxJ.2 (Finset.mem_coe.mpr ((hmem_leftOf I x).mpr h))
        have hleft_ins : leftOf (insert (Sum.inl x) I) = insert x (leftOf I) := by
          ext z; simp [hmem_leftOf]
        refine ⟨Sum.inl x, hx_in, hx_not, Finset.insert_subset (hJE hx_in) hIE,
          by rw [Finset.card_insert_of_notMem hx_not]; omega,
          by rw [hleft_ins, Finset.coe_insert]; exact hxInd⟩
      · have hR : (rightOf I).card < (rightOf J).card := by
          have h1 := hcard_split I; have h2 := hcard_split J; omega
        have hex : ∃ y ∈ rightOf J, y ∉ rightOf I := by
          by_contra hall; push Not at hall
          exact absurd (Finset.card_le_card hall) (by omega)
        rcases hex with ⟨y, hyJ, hynotI⟩
        have hy_in : Sum.inr y ∈ J := (hmem_rightOf J y).mp hyJ
        have hy_not : Sum.inr y ∉ I := fun h => hynotI ((hmem_rightOf I y).mpr h)
        have hleft_ins : leftOf (insert (Sum.inr y) I) = leftOf I := by
          ext z; simp [hmem_leftOf]
        refine ⟨Sum.inr y, hy_in, hy_not, Finset.insert_subset (hJE hy_in) hIE,
          by rw [Finset.card_insert_of_notMem hy_not]; omega,
          by rw [hleft_ins]; exact hIM⟩)
    (subset_ground := fun _ h => Finset.coe_subset.mpr h.1)).matroid
  -- Construct N' on E': Indep I ↔ I ⊆ E' ∧ I.card ≤ r ∧ N.Indep (leftOf I) ∧ (rightOf I).card ≤ 1!
  let N' : Matroid (α ⊕ Fin d) := (IndepMatroid.ofFinset (E := (E' : Set (α ⊕ Fin d)))
    (Indep := fun I : Finset (α ⊕ Fin d) =>
      I ⊆ E' ∧ I.card ≤ r ∧ N.Indep (leftOf I : Set α) ∧ (rightOf I).card ≤ 1)
    (indep_empty := ⟨ Finset.empty_subset _, Nat.zero_le r, by simp [leftOf], by simp [rightOf]⟩)
    (indep_subset := fun I J ⟨hJE, hJc, hJN, hJR⟩ hIJ =>
      ⟨hIJ.trans hJE, (Finset.card_le_card hIJ).trans hJc,
       hJN.subset (Finset.coe_subset.mpr (hleft_sub hIJ)),
       (Finset.card_le_card (hright_sub hIJ)).trans hJR⟩)
    (indep_aug := by
      intro I J ⟨hIE, hIc, hIN, hIR⟩ ⟨hJE, hJc, hJN, hJR⟩ hlt
      by_cases hL : (leftOf I).card < (leftOf J).card
      · have hlt_enc : ((leftOf I : Finset α) : Set α).encard < ((leftOf J : Finset α) : Set α).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hL
        obtain ⟨x, hxJ, hxInd⟩ := hIN.augment hJN hlt_enc
        have hx_in : Sum.inl x ∈ J := (hmem_leftOf J x).mp (Finset.mem_coe.mp hxJ.1)
        have hx_not : Sum.inl x ∉ I := fun h => hxJ.2 (Finset.mem_coe.mpr ((hmem_leftOf I x).mpr h))
        have hleft_ins : leftOf (insert (Sum.inl x) I) = insert x (leftOf I) := by ext z; simp [hmem_leftOf]
        have hright_ins : rightOf (insert (Sum.inl x) I) = rightOf I := by ext z; simp [hmem_rightOf]
        refine ⟨Sum.inl x, hx_in, hx_not, Finset.insert_subset (hJE hx_in) hIE,
          by rw [Finset.card_insert_of_notMem hx_not]; omega,
          by rw [hleft_ins, Finset.coe_insert]; exact hxInd,
          by rw [hright_ins]; exact hIR⟩
      · have hR : (rightOf I).card < (rightOf J).card := by
          have h1 := hcard_split I; have h2 := hcard_split J; omega
        have hIR0 : (rightOf I).card = 0 := by omega
        have hJR1 : (rightOf J).card = 1 := by omega
        rcases Finset.card_eq_one.mp hJR1 with ⟨y, hyJ⟩
        have hy_in : Sum.inr y ∈ J := (hmem_rightOf J y).mp (hyJ.symm ▸ Finset.mem_singleton_self y)
        have hy_not : Sum.inr y ∉ I := fun h => by
          have := (hmem_rightOf I y).mpr h
          rw [Finset.card_eq_zero.mp hIR0] at this; exact Finset.notMem_empty y this
        have hleft_ins : leftOf (insert (Sum.inr y) I) = leftOf I := by ext z; simp [hmem_leftOf]
        have hright_ins : rightOf (insert (Sum.inr y) I) = {y} := by
          ext z; simp only [hmem_rightOf, Finset.mem_insert, Sum.inr.injEq, Finset.mem_singleton]
          exact ⟨fun h => h.elim id (fun hz => absurd ((hmem_rightOf I z).mpr hz) (by rw [Finset.card_eq_zero.mp hIR0]; exact Finset.notMem_empty _)),
                 fun h => Or.inl h⟩
        refine ⟨Sum.inr y, hy_in, hy_not, Finset.insert_subset (hJE hy_in) hIE,
          by rw [Finset.card_insert_of_notMem hy_not]; omega,
          by rw [hleft_ins]; exact hIN,
          by rw [hright_ins, Finset.card_singleton]⟩)
    (subset_ground := fun _ h => Finset.coe_subset.mpr h.1)).matroid
  haveI hM'fin : M'.Finite := ⟨E'.finite_toSet⟩
  haveI hN'fin : N'.Finite := ⟨E'.finite_toSet⟩
  have hM'E : M'.E = (E' : Set (α ⊕ Fin d)) := rfl
  have hN'E : N'.E = (E' : Set (α ⊕ Fin d)) := rfl
  have hM'_ind : ∀ I : Finset (α ⊕ Fin d), M'.Indep (I : Set (α ⊕ Fin d)) ↔
      I ⊆ E' ∧ I.card ≤ r ∧ M.Indep (leftOf I : Set α) := fun I => by
    simp only [M', IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
  have hN'_ind : ∀ I : Finset (α ⊕ Fin d), N'.Indep (I : Set (α ⊕ Fin d)) ↔
      I ⊆ E' ∧ I.card ≤ r ∧ N.Indep (leftOf I : Set α) ∧ (rightOf I).card ≤ 1 := fun I => by
    simp only [N', IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
  -- Pad short parts (of size r - 1) in A and B with the d elements of Fin d!
  have hshort_card : ∀ (P : Fin m → Finset α),
      Pairwise (fun i j => Disjoint (P i) (P j)) → Finset.univ.biUnion P = E →
      (∀ i, (P i).card = r - 1 ∨ (P i).card = r) →
      (Finset.univ.filter (fun i : Fin m => (P i).card = r - 1)).card = d := by
    intro P hPd hPc hPs
    let S := Finset.univ.filter (fun i : Fin m => (P i).card = r - 1)
    have hsum : ∑ i : Fin m, (P i).card = E.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hne => hPd hne), hPc]
    have hsum2 : ∑ i : Fin m, (r - (P i).card) = d := by
      have h1 : (∑ i : Fin m, (P i).card) + (∑ i : Fin m, (r - (P i).card)) = ∑ _i : Fin m, r := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rcases hPs i with h | h <;> omega
      simp at h1; omega
    have hsum3 : ∑ i : Fin m, (r - (P i).card) = S.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => (P i).card = r - 1)]
      have h1 : ∑ i ∈ S, (r - (P i).card) = S.card := by
        calc ∑ i ∈ S, (r - (P i).card) = ∑ _i ∈ S, 1 := Finset.sum_congr rfl fun i hi => by
              have := (Finset.mem_filter.mp hi).2; omega
          _ = S.card := by simp
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (P i).card = r - 1), (r - (P i).card) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rcases hPs i with h | h
        · exact absurd h (Finset.mem_filter.mp hi).2
        · omega
      rw [h2, add_zero]; exact h1
    exact hsum3.symm.trans hsum2
  have hlift : ∀ (P : Fin m → Finset α),
      Pairwise (fun i j => Disjoint (P i) (P j)) → Finset.univ.biUnion P = E →
      (∀ i, (P i).card = r - 1 ∨ (P i).card = r) →
      ∃ P' : Fin m → Finset (α ⊕ Fin d),
        (∀ i, P' i ⊆ E' ∧ (P' i).card = r ∧ leftOf (P' i) = P i ∧ (rightOf (P' i)).card ≤ 1) ∧
        Pairwise (fun i j => Disjoint (P' i) (P' j)) ∧
        Finset.univ.biUnion P' = E' := by
    intro P hPd hPc hPs
    let S := Finset.univ.filter (fun i : Fin m => (P i).card = r - 1)
    have hScard : S.card = d := hshort_card P hPd hPc hPs
    let eqS : {i : Fin m // i ∈ S} ≃ Fin d := Fintype.equivOfCardEq (by simp [hScard])
    let P' : Fin m → Finset (α ⊕ Fin d) := fun i =>
      if h : i ∈ S then insert (Sum.inr (eqS ⟨i, h⟩)) ((P i).image Sum.inl)
      else (P i).image Sum.inl
    have hP'_left : ∀ i, leftOf (P' i) = P i := by
      intro i; ext x; simp only [hmem_leftOf, P']
      split_ifs <;> simp
    have hP'_right : ∀ i, rightOf (P' i) = if h : i ∈ S then {eqS ⟨i, h⟩} else ∅ := by
      intro i; ext y; simp only [hmem_rightOf, P']
      split_ifs with h <;> simp
    refine ⟨P', fun i => ⟨?_, ?_, hP'_left i, ?_⟩, ?_, ?_⟩
    · intro a ha; cases a with
      | inl x =>
        have hx : x ∈ P i := hP'_left i ▸ (hmem_leftOf _ _).mpr ha
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hPc ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
      | inr y => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    · rw [hcard_split, hP'_left i, hP'_right i]
      by_cases hi : i ∈ S
      · simp only [dite_eq_left hi, Finset.card_singleton]
        have := (Finset.mem_filter.mp hi).2; omega
      · simp only [dite_eq_right hi, Finset.card_empty, add_zero]
        rcases hPs i with h | h
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
        · exact h
    · rw [hP'_right i]; split_ifs <;> simp
    · intro i j hij; rw [Finset.disjoint_left]; intro a ha1 ha2
      cases a with
      | inl x =>
        exact Finset.disjoint_left.mp (hPd hij)
          (hP'_left i ▸ (hmem_leftOf _ _).mpr ha1) (hP'_left j ▸ (hmem_leftOf _ _).mpr ha2)
      | inr y =>
        have h1 : y ∈ rightOf (P' i) := (hmem_rightOf _ _).mpr ha1
        have h2 : y ∈ rightOf (P' j) := (hmem_rightOf _ _).mpr ha2
        rw [hP'_right i] at h1; rw [hP'_right j] at h2
        by_cases hi : i ∈ S
        · by_cases hj : j ∈ S
          · simp only [dite_eq_left hi, Finset.mem_singleton] at h1
            simp only [dite_eq_left hj, Finset.mem_singleton] at h2
            have heq := eqS.injective (h1.symm.trans h2)
            exact hij (congrArg Subtype.val heq)
          · simp [dite_eq_right hj] at h2
        · simp [dite_eq_right hi] at h1
    · ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      cases a with
      | inl x =>
        have equiv : (Sum.inl x : α ⊕ Fin d) ∈ E' ↔ x ∈ E := by simp [E']
        rw [equiv]
        simp only [← hmem_leftOf, hP'_left]
        simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using (show x ∈ Finset.univ.biUnion P ↔ x ∈ E by rw [hPc])
      | inr y =>
        have hyE : (Sum.inr y : α ⊕ Fin d) ∈ E' := by simp [E']
        refine ⟨fun _ => hyE, fun _ => ?_⟩
        obtain ⟨⟨i,hi⟩, h⟩ := eqS.surjective y
        refine ⟨i, (hmem_rightOf _ _).mp ?_⟩
        rw [hP'_right, dite_eq_left hi, Finset.mem_singleton]; exact h.symm

  obtain ⟨A', hA'spec, hA'd, hA'c⟩ := hlift A hAd hAc hA_size
  obtain ⟨B', hB'spec, hB'd, hB'c⟩ := hlift B hBd hBc hB_size
  -- Ranks of M' and N' are both r!
  have hrM' : rank M' = r := by
    apply le_antisymm
    · obtain ⟨I, hI⟩ := M'.exists_isBase
      have hIfin : I.Finite := M'.ground_finite.subset hI.subset_ground
      let If := hIfin.toFinset
      have hIcoe : (If : Set (α ⊕ Fin d)) = I := hIfin.coe_toFinset
      have hcard : If.card = rank M' := by rw [← ncard_eq_rank_of_isBase hI, ← hIcoe, Set.ncard_coe_finset]
      have hle := ((hM'_ind If).mp (hIcoe ▸ hI.indep)).2.1
      omega
    · have h0 := hA'spec ⟨0, by omega⟩
      have hind : M'.Indep (A' ⟨0, by omega⟩ : Set (α ⊕ Fin d)) :=
        (hM'_ind _).mpr ⟨h0.1, le_of_eq h0.2.1, h0.2.2.1.symm ▸ hAind ⟨0, by omega⟩⟩
      have hle := rk_le_rank (M := M') (A' ⟨0, by omega⟩ : Set (α ⊕ Fin d))
      rw [rk_eq_card_of_indep hind, h0.2.1] at hle; exact hle
  have hrN' : rank N' = r := by
    apply le_antisymm
    · obtain ⟨I, hI⟩ := N'.exists_isBase
      have hIfin : I.Finite := N'.ground_finite.subset hI.subset_ground
      let If := hIfin.toFinset
      have hIcoe : (If : Set (α ⊕ Fin d)) = I := hIfin.coe_toFinset
      have hcard : If.card = rank N' := by rw [← ncard_eq_rank_of_isBase hI, ← hIcoe, Set.ncard_coe_finset]
      have hle := ((hN'_ind If).mp (hIcoe ▸ hI.indep)).2.1
      omega
    · have h0 := hB'spec ⟨0, by omega⟩
      have hind : N'.Indep (B' ⟨0, by omega⟩ : Set (α ⊕ Fin d)) :=
        (hN'_ind _).mpr ⟨h0.1, le_of_eq h0.2.1, h0.2.2.1.symm ▸ hBind ⟨0, by omega⟩, h0.2.2.2⟩
      have hle := rk_le_rank (M := N') (B' ⟨0, by omega⟩ : Set (α ⊕ Fin d))
      rw [rk_eq_card_of_indep hind, h0.2.1] at hle; exact hle
  -- M' is paving!
  have hM'pav : IsPaving M' := by
    intro I hIE' hIlt
    rw [hrM'] at hIlt
    rw [hM'_ind]
    have hIsub : I ⊆ E' := Finset.coe_subset.mp hIE'
    refine ⟨hIsub, hIlt.le, hMpav (leftOf I) ?_ ?_⟩
    · rw [hEM]; intro x hx
      have hx' : Sum.inl x ∈ E' := hIsub ((hmem_leftOf I x).mp (Finset.mem_coe.mp hx))
      rcases Finset.mem_union.mp hx' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨y, hyE, hyx⟩
        cases hyx; exact Finset.mem_coe.mpr hyE
      · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    · have hsplit := hcard_split I; omega
  -- Apply common_base_partition to M' and N'!
  have hpartM' : ∃ A : Fin m → Finset (α ⊕ Fin d), (∀ i, M'.IsBase (A i : Set (α ⊕ Fin d))) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = E' := by
    refine ⟨A', fun i => ?_, hA'd, hA'c⟩
    have hi := hA'spec i
    rw [isBase_iff_indep_ncard (A' i).finite_toSet, Set.ncard_coe_finset, hi.2.1, hrM', hM'_ind]
    exact ⟨⟨hi.1, le_of_eq hi.2.1, hi.2.2.1.symm ▸ hAind i⟩, rfl⟩
  have hpartN' : ∃ B : Fin m → Finset (α ⊕ Fin d), (∀ i, N'.IsBase (B i : Set (α ⊕ Fin d))) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = E' := by
    refine ⟨B', fun i => ?_, hB'd, hB'c⟩
    have hi := hB'spec i
    rw [isBase_iff_indep_ncard (B' i).finite_toSet, Set.ncard_coe_finset, hi.2.1, hrN', hN'_ind]
    exact ⟨⟨hi.1, le_of_eq hi.2.1, hi.2.2.1.symm ▸ hBind i, hi.2.2.2⟩, rfl⟩
  obtain ⟨C', hC'bas, hC'd, hC'c⟩ :=
    common_base_partition hM'pav hM'E hN'E hrM' hrN' hm hpartM' hpartN'
  -- Project C' back to E by taking leftOf (C' i)!
  refine ⟨fun i => leftOf (C' i), ?_, ?_, ?_, ?_⟩
  · intro i
    have hM_i := (hM'_ind (C' i)).mp (hC'bas i).1.indep
    have hN_i := (hN'_ind (C' i)).mp (hC'bas i).2.indep
    exact ⟨hM_i.2.2, hN_i.2.2.1⟩
  · intro i j hij
    rw [Finset.disjoint_left]; intro x h1 h2
    exact Finset.disjoint_left.mp (hC'd hij) ((hmem_leftOf _ _).mp h1) ((hmem_leftOf _ _).mp h2)
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hmem_leftOf]
    constructor
    · rintro ⟨i, hi⟩
      have hx' : Sum.inl x ∈ E' := hC'c ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
      rcases Finset.mem_union.mp hx' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨y, hyE, hyx⟩; cases hyx; exact hyE
      · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    · intro hxE
      have hx' : Sum.inl x ∈ E' := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxE)
      rw [← hC'c] at hx'
      rcases Finset.mem_biUnion.mp hx' with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
  · intro i
    have hcard_Ci : (C' i).card = r := by rw [card_eq_rank_of_isBase (hC'bas i).1, hrM']
    have hR_le : (rightOf (C' i)).card ≤ 1 := ((hN'_ind (C' i)).mp (hC'bas i).2.indep).2.2.2
    have hsplit := hcard_split (C' i)
    -- If d = 0, then rightOf (C' i) is empty, so (leftOf (C' i)).card = r = E.card / m!
    -- If d > 0, then E.card / m = r - 1 and (E.card + m - 1) / m = r, and (leftOf (C' i)).card ∈ {r - 1, r}!
    change (leftOf (C' i)).card = E.card / m ∨ (leftOf (C' i)).card = r
    by_cases hd0 : d = 0
    · have hR0 : (rightOf (C' i)).card = 0 := by
        rw [Finset.card_eq_zero]; ext y; exact Fin.elim0 (hd0 ▸ y)
      right; omega
    · have hfloor : E.card / m = r - 1 := by
        have h1 : m * (r - 1) ≤ E.card := by omega
        have h2 : E.card < m * r := by omega
        have hlo : r - 1 ≤ E.card / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
        have hhi : E.card / m < r := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h2)
        omega

      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR_le with h0 | h1
      · right; omega
      · left; omega

end RotaSeries.P03
