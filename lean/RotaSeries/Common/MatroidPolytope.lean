module

public import RotaSeries.Common.FinMatroid
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RotaSeries.Common

open Set Finset Matroid FinMatroid

/-!
# Matroid Intersection, Matroid Partition, Frank Weight-Splitting, and Polytopes

Self-contained proofs (zero external axioms, zero `sorry`) of:
1. Partition matroids and finite direct sums of matroids.
2. The Unique Matching Lemma (Krogdahl–Brualdi) for matroid basis exchanges.
3. Edmonds' Unweighted Matroid Intersection Theorem (`edmonds_matroid_intersection`).
4. Edmonds–Fulkerson Matroid Partition Theorem (`edmonds_matroid_partition`).
5. Bellman–Ford shortest-path potentials on finite weighted digraphs.
6. Frank's Weight-Splitting Theorem (`frank_weight_splitting`).
7. Single-matroid greedy/Abel-summation optimization over the base polytope.
8. Edmonds' Matroid Intersection Polytope Theorem (`edmonds_intersection_polytope`)
   and Carathéodory representation (`edmonds_intersection_caratheodory`).
-/

/-! ## Section 1: Partition Matroids and Finite Direct Sums -/

section Constructions

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Partition matroid on a finite ground set `E` with colour map `col : α → ι` and
per-colour capacity `cap : ι → ℕ`. -/
noncomputable def partitionMatroid (E : Finset α) (col : α → ι) (cap : ι → ℕ) : Matroid α :=
  (IndepMatroid.ofFinset (E := (E : Set α))
    (Indep := fun I => I ⊆ E ∧ ∀ i, (I.filter (fun e => col e = i)).card ≤ cap i)
    (indep_empty := ⟨Finset.empty_subset E, fun _ => by simp⟩)
    (indep_subset := fun I J ⟨hJE, hJcap⟩ hIJ =>
      ⟨hIJ.trans hJE, fun i =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hIJ)).trans (hJcap i)⟩)
    (indep_aug := by
      intro I J ⟨hIE, hIcap⟩ ⟨hJE, hJcap⟩ hlt
      -- Sum of fibre cardinalities equals total cardinality, so some fibre has J larger than I.
      have hsum : ∀ (S : Finset α),
          ∑ i ∈ E.image col, (S.filter (fun e => col e = i)).card =
            if S ⊆ E then S.card else ∑ i ∈ E.image col, (S.filter (fun e => col e = i)).card := by
        intro S
        split_ifs with hSE
        · rw [← Finset.card_biUnion]
          · congr 1
            ext e
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, he, _⟩; exact he
            · intro he; exact ⟨col e, ⟨e, hSE he, rfl⟩, he, rfl⟩
          · intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro e he1 he2
            simp only [Finset.mem_filter] at he1 he2
            exact hij (he1.2.symm.trans he2.2)
        · rfl
      have hIeq : ∑ i ∈ E.image col, (I.filter (fun e => col e = i)).card = I.card := by
        simpa [hIE] using hsum I
      have hJeq : ∑ i ∈ E.image col, (J.filter (fun e => col e = i)).card = J.card := by
        simpa [hJE] using hsum J
      have hex : ∃ i ∈ E.image col,
          (I.filter (fun e => col e = i)).card < (J.filter (fun e => col e = i)).card := by
        by_contra hall
        push Not at hall
        have := Finset.sum_le_sum hall
        omega
      rcases hex with ⟨i, _, hi⟩
      have hex_e : ∃ e ∈ J.filter (fun e => col e = i), e ∉ I.filter (fun e => col e = i) := by
        by_contra hsub
        push Not at hsub
        have : (J.filter (fun e => col e = i)) ⊆ I.filter (fun e => col e = i) := hsub
        have := Finset.card_le_card this
        omega
      rcases hex_e with ⟨e, heJ, heI⟩
      simp only [Finset.mem_filter] at heJ heI
      have heNotI : e ∉ I := fun h => heI ⟨h, heJ.2⟩
      refine ⟨e, heJ.1, heNotI, Finset.insert_subset (hJE heJ.1) hIE, ?_⟩
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h => absurd heJ.2 h),
          Finset.card_insert_of_notMem (by simp [heNotI])]
        have hcap := hJcap (col e)
        rw [heJ.2] at hcap
        omega
      · rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h => absurd (heJ.2.symm.trans h) (Ne.symm hj))]
        exact hIcap j)
    (subset_ground := fun I ⟨hIE, _⟩ => by exact_mod_cast hIE)).matroid

@[simp]
lemma partitionMatroid_ground (E : Finset α) (col : α → ι) (cap : ι → ℕ) :
    (partitionMatroid E col cap).E = (E : Set α) := rfl

instance partitionMatroid_finite (E : Finset α) (col : α → ι) (cap : ι → ℕ) :
    (partitionMatroid E col cap).Finite :=
  ⟨E.finite_toSet⟩

lemma partitionMatroid_indep_finset_iff (E : Finset α) (col : α → ι) (cap : ι → ℕ) (I : Finset α) :
    (partitionMatroid E col cap).Indep (I : Set α) ↔
      I ⊆ E ∧ ∀ i, (I.filter (fun e => col e = i)).card ≤ cap i := by
  simp only [partitionMatroid, IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]

lemma partitionMatroid_rk (E : Finset α) (col : α → ι) (cap : ι → ℕ) {A : Finset α} (hAE : A ⊆ E) :
    rk (partitionMatroid E col cap) (A : Set α) =
      ∑ i ∈ E.image col, min (cap i) (A.filter (fun e => col e = i)).card := by
  classical
  -- Construct an explicit basis inside A by picking min(cap i, |A_i|) elements from each fibre.
  have hex : ∀ i ∈ E.image col, ∃ S : Finset α, S ⊆ A.filter (fun e => col e = i) ∧
      S.card = min (cap i) (A.filter (fun e => col e = i)).card := by
    intro i _
    exact Finset.exists_subset_card_eq (Nat.min_le_right _ _)
  choose f hfsub hfcard using hex
  let I : Finset α := (E.image col).attach.biUnion (fun i => f i.1 i.2)
  have hdisj : Set.PairwiseDisjoint (↑(E.image col).attach : Set {i // i ∈ E.image col})
      (fun i => f i.1 i.2) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e hea heb
    have ha := (Finset.mem_filter.mp (hfsub a.1 a.2 hea)).2
    have hb := (Finset.mem_filter.mp (hfsub b.1 b.2 heb)).2
    exact hab (Subtype.ext (ha.symm.trans hb))
  have hIsubA : I ⊆ A := by
    intro e he
    simp only [I, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨i, hi, hei⟩
    exact (Finset.mem_filter.mp (hfsub i hi hei)).1
  have hIfilter : ∀ i, I.filter (fun e => col e = i) =
      if hi : i ∈ E.image col then f i hi else ∅ := by
    intro i
    ext e
    split_ifs with hi
    · simp only [I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨j, hj, hej⟩, hcol⟩
        have hji : j = i := (Finset.mem_filter.mp (hfsub j hj hej)).2.symm.trans hcol
        subst hji; exact hej
      · intro hei
        exact ⟨⟨i, hi, hei⟩, (Finset.mem_filter.mp (hfsub i hi hei)).2⟩
    · simp only [I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨j, hj, hej⟩ hcol
      have hji : j = i := (Finset.mem_filter.mp (hfsub j hj hej)).2.symm.trans hcol
      exact hi (hji ▸ hj)
  have hIind : (partitionMatroid E col cap).Indep (I : Set α) := by
    rw [partitionMatroid_indep_finset_iff]
    refine ⟨hIsubA.trans hAE, fun i => ?_⟩
    rw [hIfilter i]
    split_ifs with hi
    · rw [hfcard i hi]; exact Nat.min_le_left _ _
    · simp
  have hIcard : I.card = ∑ i ∈ E.image col, min (cap i) (A.filter (fun e => col e = i)).card := by
    rw [Finset.card_biUnion hdisj]
    rw [← Finset.sum_attach (E.image col)]
    exact Finset.sum_congr rfl fun i _ => hfcard i.1 i.2
  apply le_antisymm
  · obtain ⟨B, hB⟩ := (partitionMatroid E col cap).exists_isBasis (A : Set α) (by exact_mod_cast hAE)
    have hBfin : B.Finite := hB.indep.finite
    let Bf : Finset α := hBfin.toFinset
    have hBf_coe : (Bf : Set α) = B := hBfin.coe_toFinset
    have hBfind : (partitionMatroid E col cap).Indep (Bf : Set α) := by rw [hBf_coe]; exact hB.indep
    rw [partitionMatroid_indep_finset_iff] at hBfind
    have hBfA : Bf ⊆ A := by
      intro e he
      have : e ∈ B := hBfin.mem_toFinset.mp he
      exact Finset.mem_coe.mp (hB.subset this)
    have hBrk : rk (partitionMatroid E col cap) (A : Set α) = Bf.card := by
      have h1 := hB.eRk_eq_encard
      rw [← rk_coe, ← hBf_coe, Set.encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1
    rw [hBrk]
    have hBsum : Bf.card = ∑ i ∈ E.image col, (Bf.filter (fun e => col e = i)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro he; exact ⟨col e, ⟨e, hAE (hBfA he), rfl⟩, he, rfl⟩
        · rintro ⟨_, _, he, _⟩; exact he
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        simp only [Finset.mem_filter] at he1 he2
        exact hij (he1.2.symm.trans he2.2)
    rw [hBsum]
    apply Finset.sum_le_sum
    intro i _
    exact le_min (hBfind.2 i) (Finset.card_le_card (Finset.filter_subset_filter _ hBfA))
  · rw [← hIcard]
    have h1 : (I : Set α).ncard ≤ rk (partitionMatroid E col cap) (A : Set α) := by
      have hle := rk_mono (M := partitionMatroid E col cap) (show (I : Set α) ⊆ (A : Set α) by exact_mod_cast hIsubA)
      rwa [rk_eq_ncard_of_indep hIind] at hle
    simpa [Set.ncard_coe_finset] using h1

/-- Direct sum of `k` finite matroids on a common finite ground set `E`, realized on `Fin k × α`. -/
noncomputable def directSumFin {k : ℕ} (E : Finset α) (M : Fin k → Matroid α)
    (hE : ∀ i, (M i).E = (E : Set α)) : Matroid (Fin k × α) :=
  (IndepMatroid.ofFinset (E := ((Finset.univ ×ˢ E : Finset (Fin k × α)) : Set (Fin k × α)))
    (Indep := fun J => ∀ i, (M i).Indep ((J.filter (fun p => p.1 = i)).image Prod.snd : Set α))
    (indep_empty := fun i => by simp)
    (indep_subset := fun I J hJ hIJ i =>
      (hJ i).subset (by
        exact_mod_cast Finset.image_subset_image (Finset.filter_subset_filter _ hIJ)))
    (indep_aug := by
      intro I J hI hJ hlt
      have hcard : ∀ (S : Finset (Fin k × α)),
          S.card = ∑ i : Fin k, (S.filter (fun p => p.1 = i)).card := by
        intro S
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨i, e⟩
          simp
        · intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hij (hp1.2.symm.trans hp2.2)
      rw [hcard I, hcard J] at hlt
      have hex : ∃ i : Fin k,
          (I.filter (fun p => p.1 = i)).card < (J.filter (fun p => p.1 = i)).card := by
        by_contra hall
        push Not at hall
        have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hall i)
        omega
      rcases hex with ⟨i, hi⟩
      have hbij : ∀ (S : Finset (Fin k × α)),
          ((S.filter (fun p => p.1 = i)).image Prod.snd).card =
            (S.filter (fun p => p.1 = i)).card := by
        intro S
        apply Finset.card_image_of_injOn
        intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hpq
      let Ii := (I.filter (fun p => p.1 = i)).image Prod.snd
      let Ji := (J.filter (fun p => p.1 = i)).image Prod.snd
      have hlt' : (Ii : Set α).encard < (Ji : Set α).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
          hbij I, hbij J]
        exact_mod_cast hi
      obtain ⟨e, heJi, heInd⟩ := (hI i).augment (hJ i) hlt'
      have heJmem : (i, e) ∈ J := by
        have : e ∈ Ji := Finset.mem_coe.mp heJi.1
        simp only [Ji, Finset.mem_image, Finset.mem_filter] at this
        rcases this with ⟨⟨j, e'⟩, ⟨hmem, rfl⟩, rfl⟩
        exact hmem
      have heNotI : (i, e) ∉ I := by
        intro hmem
        apply heJi.2
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, e), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
      refine ⟨(i, e), heJmem, heNotI, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji
        have hEq : (((insert (j, e) I).filter (fun p => p.1 = j)).image Prod.snd : Set α) =
            insert e (Ii : Set α) := by
          ext x
          simp [Ii, or_comm]
        rw [hEq]
        exact heInd
      · have hEq : ((insert (i, e) I).filter (fun p => p.1 = j)) = I.filter (fun p => p.1 = j) := by
          rw [Finset.filter_insert, if_neg (Ne.symm hji)]
        rw [hEq]
        exact hI j)
    (subset_ground := by
      intro I hI p hp
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
        Finset.mem_coe]
      have hsub := (hI p.1).subset_ground
      rw [hE p.1] at hsub
      exact Finset.mem_coe.mp (hsub (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩))))).matroid

@[simp]
lemma directSumFin_ground {k : ℕ} (E : Finset α) (M : Fin k → Matroid α)
    (hE : ∀ i, (M i).E = (E : Set α)) :
    (directSumFin E M hE).E = ((Finset.univ ×ˢ E : Finset (Fin k × α)) : Set (Fin k × α)) := rfl

instance directSumFin_finite {k : ℕ} (E : Finset α) (M : Fin k → Matroid α)
    (hE : ∀ i, (M i).E = (E : Set α)) : (directSumFin E M hE).Finite :=
  ⟨(Finset.univ ×ˢ E).finite_toSet⟩

lemma directSumFin_indep_finset_iff {k : ℕ} (E : Finset α) (M : Fin k → Matroid α)
    (hE : ∀ i, (M i).E = (E : Set α)) (J : Finset (Fin k × α)) :
    (directSumFin E M hE).Indep (J : Set (Fin k × α)) ↔
      ∀ i, (M i).Indep ((J.filter (fun p => p.1 = i)).image Prod.snd : Set α) := by
  simp only [directSumFin, IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]

lemma directSumFin_rk {k : ℕ} (E : Finset α) (M : Fin k → Matroid α)
    (hE : ∀ i, (M i).E = (E : Set α)) [∀ i, (M i).Finite]
    {S : Finset (Fin k × α)} (hSE : S ⊆ Finset.univ ×ˢ E) :
    rk (directSumFin E M hE) (S : Set (Fin k × α)) =
      ∑ i : Fin k, rk (M i) (((S.filter (fun p => p.1 = i)).image Prod.snd : Finset α) : Set α) := by
  classical
  have hsubE : ∀ i, (((S.filter (fun p => p.1 = i)).image Prod.snd : Finset α) : Set α) ⊆ (M i).E := by
    intro i e he
    rw [hE i]
    have he' := Finset.mem_coe.mp he
    simp only [Finset.mem_image, Finset.mem_filter] at he'
    rcases he' with ⟨p, ⟨hpS, _⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mp (hSE hpS)).2
  -- Choose a basis B_i for each slice S_i.
  have hex : ∀ i : Fin k, ∃ B : Finset α,
      (M i).IsBasis (B : Set α) (((S.filter (fun p => p.1 = i)).image Prod.snd : Finset α) : Set α) := by
    intro i
    obtain ⟨B, hB⟩ := (M i).exists_isBasis _ (hsubE i)
    have hBfin : B.Finite := hB.indep.finite
    refine ⟨hBfin.toFinset, ?_⟩
    simpa [hBfin.coe_toFinset] using hB
  choose B hB using hex
  let J : Finset (Fin k × α) := Finset.univ.biUnion (fun i => (B i).image (fun e => (i, e)))
  have hJslice : ∀ i, (J.filter (fun p => p.1 = i)).image Prod.snd = B i := by
    intro i
    ext e
    simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, e'⟩, ⟨⟨l, el, hel, hpair⟩, rfl⟩, rfl⟩
      cases hpair
      exact hel
    · intro he
      exact ⟨(i, e), ⟨⟨i, e, he, rfl⟩, rfl⟩, rfl⟩
  have hJind : (directSumFin E M hE).Indep (J : Set (Fin k × α)) := by
    rw [directSumFin_indep_finset_iff]
    intro i
    rw [hJslice i]
    exact (hB i).indep
  have hJsubS : J ⊆ S := by
    intro p hp
    simp only [J, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
    rcases hp with ⟨i, e, heB, rfl⟩
    have heS : e ∈ (S.filter (fun p => p.1 = i)).image Prod.snd :=
      Finset.mem_coe.mp ((hB i).subset (Finset.mem_coe.mpr heB))
    simp only [Finset.mem_image, Finset.mem_filter] at heS
    rcases heS with ⟨⟨j, e'⟩, ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  have hJcard : J.card = ∑ i : Fin k, (B i).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hij (Prod.mk.inj h2).1.symm
  have hBrk : ∀ i, rk (M i) (((S.filter (fun p => p.1 = i)).image Prod.snd : Finset α) : Set α) = (B i).card := by
    intro i
    have h1 := (hB i).eRk_eq_encard
    rw [← rk_coe, Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1
  apply le_antisymm
  · obtain ⟨K, hK⟩ := (directSumFin E M hE).exists_isBasis (S : Set (Fin k × α)) (by exact_mod_cast hSE)
    have hKfin : K.Finite := hK.indep.finite
    let Kf : Finset (Fin k × α) := hKfin.toFinset
    have hKf_coe : (Kf : Set (Fin k × α)) = K := hKfin.coe_toFinset
    have hKfind : (directSumFin E M hE).Indep (Kf : Set (Fin k × α)) := by rw [hKf_coe]; exact hK.indep
    rw [directSumFin_indep_finset_iff] at hKfind
    have hKfS : Kf ⊆ S := by
      intro p hp
      exact Finset.mem_coe.mp (hK.subset (hKfin.mem_toFinset.mp hp))
    have hKrk : rk (directSumFin E M hE) (S : Set (Fin k × α)) = Kf.card := by
      have h1 := hK.eRk_eq_encard
      rw [← rk_coe, ← hKf_coe, Set.encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1
    rw [hKrk]
    have hKfcard : Kf.card = ∑ i : Fin k, ((Kf.filter (fun p => p.1 = i)).image Prod.snd).card := by
      trans ∑ i : Fin k, (Kf.filter (fun p => p.1 = i)).card
      · rw [← Finset.card_biUnion]
        · congr 1; ext ⟨i, e⟩; simp
        · intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hij (hp1.2.symm.trans hp2.2)
      · apply Finset.sum_congr rfl
        intro i _
        symm
        apply Finset.card_image_of_injOn
        intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hpq
    rw [hKfcard]
    apply Finset.sum_le_sum
    intro i _
    have hle := rk_mono (M := M i) (show (((Kf.filter (fun p => p.1 = i)).image Prod.snd : Finset α) : Set α) ⊆
      (((S.filter (fun p => p.1 = i)).image Prod.snd : Finset α) : Set α) by
        exact_mod_cast Finset.image_subset_image (Finset.filter_subset_filter _ hKfS))
    rw [rk_eq_ncard_of_indep (hKfind i), Set.ncard_coe_finset] at hle
    exact hle
  · simp_rw [hBrk]
    rw [← hJcard]
    have hle := rk_mono (M := directSumFin E M hE) (show (J : Set (Fin k × α)) ⊆ (S : Set (Fin k × α)) by
      exact_mod_cast hJsubS)
    rw [rk_eq_ncard_of_indep hJind, Set.ncard_coe_finset] at hle
    exact hle

end Constructions

/-! ## Section 2: Unique Matching Lemma (Krogdahl–Brualdi) -/

section UniqueMatching

variable {α : Type*} {M : Matroid α}

/-- If a bipartite graph on `Fin k × Fin k` contains the diagonal `∀ i, adj i i` and has
no other perfect matching (`∀ σ, (∀ i, adj i (σ i)) → σ = 1`), then some row `i` has no
off-diagonal neighbor (`∀ j, adj i j → j = i`). -/
lemma exists_unique_neighbor_of_unique_matching {k : ℕ} (hk : 0 < k)
    (adj : Fin k → Fin k → Prop)
    (hdiag : ∀ i, adj i i)
    (huniq : ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) → σ = 1) :
    ∃ i : Fin k, ∀ j : Fin k, adj i j → j = i := by
  classical
  by_contra hall
  push Not at hall
  -- Every vertex i has a neighbor f i ≠ i.
  choose f hf_adj hf_ne using hall
  -- Iterate f starting from ⟨0, hk⟩; by pigeonhole on Fin k, some state repeats.
  let seq : ℕ → Fin k := fun t => f^[t] ⟨0, hk⟩
  have hnotinj : ¬ Function.Injective (fun t : Fin (k + 1) => seq t.val) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  -- Take a repeat pair (a, b) with a < b minimizing (b - a).
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq (a + d) = seq a := by
    rcases hnotinj with ⟨t1, t2, heq, hne⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨t2.val - t1.val, by omega, t1.val, by rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm⟩
    · exact ⟨t1.val - t2.val, by omega, t2.val, by rw [Nat.add_sub_cancel' hlt.le]; exact heq⟩
  let d := Nat.find hex_rep
  have hd_spec : 0 < d ∧ ∃ a : ℕ, seq (a + d) = seq a := Nat.find_spec hex_rep
  have hd_pos : 0 < d := hd_spec.1
  rcases hd_spec.2 with ⟨a, ha_eq⟩
  -- The vertices seq(a), seq(a+1), ..., seq(a+d-1) are pairwise distinct!
  have hdistinct : ∀ p q : Fin d, seq (a + p.val) = seq (a + q.val) → p = q := by
    intro p q hpq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hmin := Nat.find_min hex_rep (show q.val - p.val < d by omega)
      apply hmin
      refine ⟨by omega, a + p.val, ?_⟩
      rw [show a + p.val + (q.val - p.val) = a + q.val by omega]
      exact hpq.symm
    · have hmin := Nat.find_min hex_rep (show p.val - q.val < d by omega)
      apply hmin
      refine ⟨by omega, a + q.val, ?_⟩
      rw [show a + q.val + (p.val - q.val) = a + p.val by omega]
      exact hpq
  -- Note d ≥ 2 since f x ≠ x.
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt2
    have hd1 : d = 1 := by omega
    rw [hd1] at ha_eq
    have hstep : seq (a + 1) = f (seq a) := by
      simp [seq, Function.iterate_succ_apply']
    exact hf_ne (seq a) (hstep.symm.trans ha_eq)
  -- Define permutation σ: on the cycle {seq(a + p)}, σ(seq(a + p)) = f(seq(a + p)),
  -- and outside the cycle, σ(x) = x.
  let cyc : Finset (Fin k) := Finset.univ.image (fun p : Fin d => seq (a + p.val))
  have hmap_mem : ∀ x ∈ cyc, f x ∈ cyc := by
    intro x hx
    simp only [cyc, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨p, rfl⟩
    have hstep : f (seq (a + p.val)) = seq (a + p.val + 1) := by
      simp [seq, Function.iterate_succ_apply']
    rw [hstep]
    by_cases hp : p.val + 1 < d
    · exact ⟨⟨p.val + 1, hp⟩, by rw [Nat.add_assoc]⟩
    · have hp' : p.val + 1 = d := by omega
      refine ⟨⟨0, hd_pos⟩, ?_⟩
      rw [Nat.add_assoc, hp', ha_eq, Nat.add_zero]
  let g : Fin k → Fin k := fun x => if x ∈ cyc then f x else x
  have hginj : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    split_ifs at hxy with hx hy hy
    · simp only [cyc, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      rcases hx with ⟨p, rfl⟩
      rcases hy with ⟨q, rfl⟩
      have hstep : ∀ r : Fin d, f (seq (a + r.val)) = seq (a + ((r.val + 1) % d)) := by
        intro r
        have hs : f (seq (a + r.val)) = seq (a + (r.val + 1)) := by
          simp only [seq, ← Nat.add_assoc, Function.iterate_succ_apply']
        rw [hs]
        by_cases hr : r.val + 1 < d
        · rw [Nat.mod_eq_of_lt hr]
        · have hr' : r.val + 1 = d := by omega
          rw [hr', Nat.mod_self, ha_eq, Nat.add_zero]
      rw [hstep p, hstep q] at hxy
      have hmod := hdistinct ⟨(p.val + 1) % d, Nat.mod_lt _ hd_pos⟩
        ⟨(q.val + 1) % d, Nat.mod_lt _ hd_pos⟩ hxy
      have hmod' : (p.val + 1) % d = (q.val + 1) % d := congrArg Fin.val hmod
      have hpq : p.val = q.val := by
        by_cases hp : p.val + 1 < d <;> by_cases hq : q.val + 1 < d
        · rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hmod'; omega
        · have hq' : q.val + 1 = d := by omega
          rw [Nat.mod_eq_of_lt hp, hq', Nat.mod_self] at hmod'; omega
        · have hp' : p.val + 1 = d := by omega
          rw [hp', Nat.mod_self, Nat.mod_eq_of_lt hq] at hmod'; omega
        · omega
      rw [Fin.ext hpq]
    · exact absurd (hxy ▸ hmap_mem x hx) hy
    · exact absurd (hxy.symm ▸ hmap_mem y hy) hx
    · exact hxy
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hσ_adj : ∀ i, adj i (σ i) := by
    intro i
    change adj i (g i)
    simp only [g]
    split_ifs
    · exact hf_adj i
    · exact hdiag i
  have hσ1 : σ = 1 := huniq σ hσ_adj
  have hfix : g (seq a) = seq a := by
    have := congrArg (fun τ : Equiv.Perm (Fin k) => τ (seq a)) hσ1
    exact this
  have hmem0 : seq a ∈ cyc := by
    simp only [cyc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨0, hd_pos⟩, by simp⟩
  simp only [g, hmem0, ↓reduceIte] at hfix
  exact hf_ne (seq a) hfix

/-- **Unique Matching Lemma (Krogdahl–Brualdi)**:
Let `B` be a basis of a finite-rank matroid `M`, and let `f, g : Fin k → α` be injective maps
with `range f ⊆ B` and `range g ⊆ M.E \ B`. Suppose `M.IsBase (insert (g i) (B \ {f i}))` for
every `i : Fin k`, and `σ = 1` is the ONLY permutation with `∀ i, M.IsBase (insert (g (σ i)) (B \ {f i}))`.
Then `(B \ range f) ∪ range g` is a basis of `M`. -/
theorem isBase_sdiff_union_of_unique_matching [M.RankFinite] :
    ∀ {k : ℕ} {B : Set α} (_hB : M.IsBase B)
      (f g : Fin k → α)
      (_hf_inj : Function.Injective f) (_hg_inj : Function.Injective g)
      (_hfB : ∀ i, f i ∈ B) (_hgE : ∀ i, g i ∈ M.E) (_hgB : ∀ i, g i ∉ B)
      (_hdiag : ∀ i, M.IsBase (insert (g i) (B \ {f i})))
      (_huniq : ∀ σ : Equiv.Perm (Fin k),
        (∀ i, M.IsBase (insert (g (σ i)) (B \ {f i}))) → σ = 1),
      M.IsBase ((B \ Set.range f) ∪ Set.range g)
  | 0, B, hB, f, g, _, _, _, _, _, _, _ => by
      have hf : Set.range f = ∅ := Set.range_eq_empty f
      have hg : Set.range g = ∅ := Set.range_eq_empty g
      simpa [hf, hg] using hB
  | k + 1, B, hB, f, g, hf_inj, hg_inj, hfB, hgE, hgB, hdiag, huniq => by
      classical
      -- Find an index i₀ whose only neighbor in the exchange graph is i₀ itself.
      obtain ⟨i₀, hi₀⟩ := exists_unique_neighbor_of_unique_matching (Nat.succ_pos k)
        (fun i j => M.IsBase (insert (g j) (B \ {f i}))) hdiag huniq
      -- Perform the single exchange (f i₀, g i₀) to get new basis B'.
      let B' : Set α := insert (g i₀) (B \ {f i₀})
      have hB' : M.IsBase B' := hdiag i₀
      -- Crucial invariance: for every j ≠ i₀, f i₀ ∉ M.fundCircuit (g j) B,
      -- so M.fundCircuit (g j) B' = M.fundCircuit (g j) B!
      have hfc_eq : ∀ j : Fin (k + 1), j ≠ i₀ → M.fundCircuit (g j) B' = M.fundCircuit (g j) B := by
        intro j hji₀
        have hC : M.IsCircuit (M.fundCircuit (g j) B) := hB.fundCircuit_isCircuit (hgE j) (hgB j)
        have hnotmem : f i₀ ∉ M.fundCircuit (g j) B := by
          intro hmem
          have hind : M.Indep (insert (g j) B \ {f i₀}) :=
            (hB.indep.mem_fundCircuit_iff (by rw [hB.closure_eq]; exact hgE j) (hgB j)).mp hmem
          have heq_set : insert (g j) B \ {f i₀} = insert (g j) (B \ {f i₀}) := by
            ext x
            simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | hxB, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxB, hne⟩
            · rintro (rfl | ⟨hxB, hne⟩)
              · refine ⟨Or.inl rfl, ?_⟩
                intro hEq; exact hgB j (hEq ▸ hfB i₀)
              · exact ⟨Or.inr hxB, hne⟩
          rw [heq_set] at hind
          have hbas : M.IsBase (insert (g j) (B \ {f i₀})) := by
            -- Equal cardinality to B in finite-rank matroid implies IsBase.
            have hfin : (insert (g j) (B \ {f i₀})).Finite := (hB.finite.sdiff).insert (g j)
            have hnotmem' : g j ∉ B \ {f i₀} := fun h => hgB j h.1
            have hcard : (insert (g j) (B \ {f i₀})).ncard = rank M := by
              rw [Set.ncard_insert_of_notMem hnotmem' hB.finite.sdiff,
                Set.ncard_sdiff_singleton_of_mem (hfB i₀),
                ncard_eq_rank_of_isBase hB]
              have hpos : 0 < rank M := by
                rw [← ncard_eq_rank_of_isBase hB]
                exact (Set.ncard_pos hB.finite).mpr ⟨f i₀, hfB i₀⟩
              omega
            exact (isBase_iff_indep_ncard hind.finite).mpr ⟨hind, hcard⟩
          exact hji₀ (hi₀ j hbas)
        have hsub : M.fundCircuit (g j) B ⊆ insert (g j) B' := by
          intro x hx
          have hxins := M.fundCircuit_subset_insert (g j) B hx
          rcases Set.mem_insert_iff.mp hxins with rfl | hxB
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hxB, fun h => hnotmem (h ▸ hx)⟩)
        exact (hC.eq_fundCircuit_of_subset hB'.indep hsub).symm
      -- Equivalence of exchanges on B' vs B for indices ≠ i₀.
      have hexch_iff : ∀ i j : Fin (k + 1), i ≠ i₀ → j ≠ i₀ →
          (M.IsBase (insert (g j) (B' \ {f i})) ↔ M.IsBase (insert (g j) (B \ {f i}))) := by
        intro i j hi hj
        have hfiB' : f i ∈ B' := Set.mem_insert_of_mem _ ⟨hfB i, fun h => hi (hf_inj h)⟩
        have hgjB' : g j ∉ B' := by
          intro hmem
          rcases Set.mem_insert_iff.mp hmem with hEq | hmemB
          · exact hj (hg_inj hEq)
          · exact hgB j hmemB.1
        have hiff : ∀ {B0 : Set α} (hB0 : M.IsBase B0), f i ∈ B0 → g j ∉ B0 →
            (M.IsBase (insert (g j) (B0 \ {f i})) ↔ f i ∈ M.fundCircuit (g j) B0) := by
          intro B0 hB0 hfi0 hgj0
          have heq_set : insert (g j) B0 \ {f i} = insert (g j) (B0 \ {f i}) := by
            ext x; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | hxB, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxB, hne⟩
            · rintro (rfl | ⟨hxB, hne⟩)
              · exact ⟨Or.inl rfl, fun h => hgj0 (h ▸ hfi0)⟩
              · exact ⟨Or.inr hxB, hne⟩
          rw [hB0.indep.mem_fundCircuit_iff (by rw [hB0.closure_eq]; exact hgE j) hgj0, heq_set]
          constructor
          · exact fun h => h.indep
          · intro hind
            have hnotmem' : g j ∉ B0 \ {f i} := fun h => hgj0 h.1
            have hcard : (insert (g j) (B0 \ {f i})).ncard = rank M := by
              rw [Set.ncard_insert_of_notMem hnotmem' hB0.finite.sdiff,
                Set.ncard_sdiff_singleton_of_mem hfi0, ncard_eq_rank_of_isBase hB0]
              have hpos : 0 < rank M := by
                rw [← ncard_eq_rank_of_isBase hB0]
                exact (Set.ncard_pos hB0.finite).mpr ⟨f i, hfi0⟩
              omega
            exact (isBase_iff_indep_ncard hind.finite).mpr ⟨hind, hcard⟩
        rw [hiff hB' hfiB' hgjB', hiff hB (hfB i) (hgB j), hfc_eq j hj]
      -- Reindex the remaining k indices via i₀.succAbove.
      let f' : Fin k → α := fun r => f (i₀.succAbove r)
      let g' : Fin k → α := fun r => g (i₀.succAbove r)
      have hsucc_ne : ∀ r : Fin k, i₀.succAbove r ≠ i₀ := Fin.succAbove_ne i₀
      have hIH : M.IsBase ((B' \ Set.range f') ∪ Set.range g') := by
        apply isBase_sdiff_union_of_unique_matching hB' f' g'
        · exact hf_inj.comp (Fin.succAbove_right_injective)
        · exact hg_inj.comp (Fin.succAbove_right_injective)
        · intro r; exact Set.mem_insert_of_mem _ ⟨hfB _, fun h => hsucc_ne r (hf_inj h)⟩
        · intro r; exact hgE _
        · intro r hmem
          rcases Set.mem_insert_iff.mp hmem with hEq | hmemB
          · exact hsucc_ne r (hg_inj hEq)
          · exact hgB _ hmemB.1
        · intro r
          rw [hexch_iff _ _ (hsucc_ne r) (hsucc_ne r)]
          exact hdiag _
        · intro τ hτ
          -- Extend τ on Fin k to σ on Fin (k + 1) fixing i₀.
          let σfun : Fin (k + 1) → Fin (k + 1) := fun x =>
            if hx : x = i₀ then i₀
            else i₀.succAbove (τ ((Fin.exists_succAbove_eq hx).choose))
          have hσ_succ : ∀ r : Fin k, σfun (i₀.succAbove r) = i₀.succAbove (τ r) := by
            intro r
            simp only [σfun, dif_neg (hsucc_ne r)]
            have hc := (Fin.exists_succAbove_eq (hsucc_ne r)).choose_spec
            have hEq := Fin.succAbove_right_injective hc
            rw [hEq]
          have hσ_i0 : σfun i₀ = i₀ := dif_pos rfl
          have hσ_inj : Function.Injective σfun := by
            intro x y hxy
            by_cases hx : x = i₀ <;> by_cases hy : y = i₀
            · exact hx.trans hy.symm
            · obtain ⟨ry, rfl⟩ := Fin.exists_succAbove_eq hy
              rw [hx, hσ_i0, hσ_succ] at hxy
              exact absurd hxy.symm (hsucc_ne _)
            · obtain ⟨rx, rfl⟩ := Fin.exists_succAbove_eq hx
              rw [hy, hσ_i0, hσ_succ] at hxy
              exact absurd hxy (hsucc_ne _)
            · obtain ⟨rx, rfl⟩ := Fin.exists_succAbove_eq hx
              obtain ⟨ry, rfl⟩ := Fin.exists_succAbove_eq hy
              rw [hσ_succ, hσ_succ] at hxy
              rw [τ.injective (Fin.succAbove_right_injective hxy)]
          let σ : Equiv.Perm (Fin (k + 1)) :=
            Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
          have hσ_valid : ∀ x, M.IsBase (insert (g (σ x)) (B \ {f x})) := by
            intro x
            by_cases hx : x = i₀
            · rw [hx]; simpa [σ, hσ_i0] using hdiag i₀
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hx
              have hval : σ (i₀.succAbove r) = i₀.succAbove (τ r) := hσ_succ r
              rw [hval]
              exact (hexch_iff _ _ (hsucc_ne r) (hsucc_ne (τ r))).mp (hτ r)
          have hσ1 : σ = 1 := huniq σ hσ_valid
          ext r
          have h1 : σ (i₀.succAbove r) = i₀.succAbove r := by rw [hσ1]; rfl
          rw [show σ (i₀.succAbove r) = i₀.succAbove (τ r) from hσ_succ r] at h1
          exact congrArg Fin.val (Fin.succAbove_right_injective h1)
      -- Finally verify `(B' \ range f') ∪ range g' = (B \ range f) ∪ range g`.
      have hset_eq : (B' \ Set.range f') ∪ Set.range g' = (B \ Set.range f) ∪ Set.range g := by
        ext x
        simp only [B', f', g', Set.mem_union, Set.mem_diff, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (⟨rfl | ⟨hxB, hne⟩, hnotf'⟩ | ⟨r, rfl⟩)
          · exact Or.inr ⟨i₀, rfl⟩
          · refine Or.inl ⟨hxB, ?_⟩
            rintro ⟨j, rfl⟩
            by_cases hj : j = i₀
            · exact hne (congrArg f hj)
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
              exact hnotf' ⟨r, rfl⟩
          · exact Or.inr ⟨i₀.succAbove r, rfl⟩
        · rintro (⟨hxB, hnotf⟩ | ⟨j, rfl⟩)
          · refine Or.inl ⟨Or.inr ⟨hxB, fun h => hnotf ⟨i₀, h.symm⟩⟩, ?_⟩
            rintro ⟨r, rfl⟩
            exact hnotf ⟨i₀.succAbove r, rfl⟩
          · by_cases hj : j = i₀
            · rw [hj]
              refine Or.inl ⟨Or.inl rfl, ?_⟩
              rintro ⟨r, hEq⟩
              exact hgB i₀ (hEq ▸ hfB _)
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
              exact Or.inr ⟨r, rfl⟩
      rwa [hset_eq] at hIH

end UniqueMatching

/-! ## Section 3: Edmonds' Matroid Intersection and Matroid Partition Theorems -/

section MatroidIntersection

variable {α : Type*}

/-- **Edmonds' Unweighted Matroid Intersection Theorem**:
For any two finite matroids `M₁, M₂` on the same ground set `M₁.E = M₂.E`, there exist a
common independent set `I` and a subset `A ⊆ M₁.E` such that
`I.ncard = rk M₁ A + rk M₂ (M₁.E \ A)`. -/
theorem edmonds_matroid_intersection (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hE : M₁.E = M₂.E) :
    ∃ I ⊆ M₁.E, M₁.Indep I ∧ M₂.Indep I ∧
      ∃ A ⊆ M₁.E, I.ncard = rk M₁ A + rk M₂ (M₁.E \ A) := by
  classical
  -- Take a common independent set I of maximum cardinality.
  let Efin : Finset α := M₁.ground_finite.toFinset
  have hEfin : (Efin : Set α) = M₁.E := M₁.ground_finite.coe_toFinset
  let cands : Finset (Finset α) :=
    Efin.powerset.filter (fun S => M₁.Indep (S : Set α) ∧ M₂.Indep (S : Set α))
  have hcands_ne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_, ?_⟩⟩
    · simp
    · simp
  obtain ⟨If, hIf_mem, hIf_max⟩ := cands.exists_max_image Finset.card hcands_ne
  simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hIf_mem
  let I : Set α := (If : Set α)
  have hIsub : I ⊆ M₁.E := by rw [← hEfin]; exact_mod_cast hIf_mem.1
  have hI1 : M₁.Indep I := hIf_mem.2.1
  have hI2 : M₂.Indep I := hIf_mem.2.2
  have hImax : ∀ J : Set α, M₁.Indep J → M₂.Indep J → J.ncard ≤ I.ncard := by
    intro J hJ1 hJ2
    have hJfin : J.Finite := hJ1.finite
    let Jf : Finset α := hJfin.toFinset
    have hJf_coe : (Jf : Set α) = J := hJfin.coe_toFinset
    have hJf_mem : Jf ∈ cands := by
      simp only [cands, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, by rwa [hJf_coe], by rwa [hJf_coe]⟩
      intro x hx
      exact M₁.ground_finite.mem_toFinset.mpr (hJ1.subset_ground (hJfin.mem_toFinset.mp hx))
    have hle := hIf_max Jf hJf_mem
    simpa [I, Set.ncard_coe_finset, ← hJf_coe] using hle
  -- Define X₁, X₂, and the bipartite exchange digraph G(I) on M₁.E.
  let X₁ : Set α := {y ∈ M₁.E \ I | M₁.Indep (insert y I)}
  let X₂ : Set α := {y ∈ M₁.E \ I | M₂.Indep (insert y I)}
  -- Arcs in G(I):
  --   type 1: x ∈ I → y ∈ M₁.E \ I  when M₁.Indep (insert y (I \ {x}))
  --   type 2: y ∈ M₁.E \ I → x ∈ I  when M₂.Indep (insert y (I \ {x}))
  let arc1 : α → α → Prop := fun x y => x ∈ I ∧ y ∈ M₁.E \ I ∧ M₁.Indep (insert y (I \ {x}))
  let arc2 : α → α → Prop := fun y x => y ∈ M₁.E \ I ∧ x ∈ I ∧ M₂.Indep (insert y (I \ {x}))
  let adj : α → α → Prop := fun u v => arc1 u v ∨ arc2 u v
  -- Helper: no augmenting path from X₁ to X₂ exists!
  have hno_path : ∀ y₁ ∈ X₁, ∀ y₂ ∈ X₂, ¬ Relation.ReflTransGen adj y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂ hreach
    -- Extract a shortest directed walk from X₁ to X₂ (measured by number of edges).
    have hex_len : ∃ len : ℕ, ∃ w : Fin (len + 1) → α,
        w 0 ∈ X₁ ∧ w ⟨len, Nat.lt_succ_self len⟩ ∈ X₂ ∧
        ∀ t : Fin len, adj (w t.castSucc) (w t.succ) := by
      -- Build walk from ReflTransGen by induction.
      have hwalk : ∀ {a b : α}, Relation.ReflTransGen adj a b →
          ∃ len : ℕ, ∃ w : Fin (len + 1) → α,
            w 0 = a ∧ w ⟨len, Nat.lt_succ_self len⟩ = b ∧
            ∀ t : Fin len, adj (w t.castSucc) (w t.succ) := by
        intro a b hab
        induction hab with
        | refl => exact ⟨0, fun _ => a, rfl, rfl, fun t => Fin.elim0 t⟩
        | @tail _ c _ hstep ih =>
            rcases ih with ⟨l, w, h0, hl, hadj⟩
            refine ⟨l + 1, Fin.snoc w c, ?_, ?_, ?_⟩
            · simpa [Fin.snoc] using h0
            · simp [Fin.snoc]
            · intro t
              refine Fin.lastCases ?_ ?_ t
              · rw [show (Fin.last l).succ = Fin.last (l + 1) from rfl, Fin.snoc_castSucc, Fin.snoc_last]
                simpa [Fin.last, hl] using hstep
              · intro r
                rw [Fin.snoc_castSucc, show r.castSucc.succ = r.succ.castSucc from rfl, Fin.snoc_castSucc]
                exact hadj r
      rcases hwalk hreach with ⟨len, w, h0, hl, hadj⟩
      exact ⟨len, w, h0 ▸ hy₁, hl ▸ hy₂, hadj⟩
    let L := Nat.find hex_len
    obtain ⟨w, hw0, hwL, hwadj⟩ := Nat.find_spec hex_len
    -- Minimality consequences:
    -- 1. No intermediate vertex is in X₁ (t > 0) or X₂ (t < L).
    have hw_not_X1 : ∀ t : Fin (L + 1), 0 < t.val → w t ∉ X₁ := by
      intro t ht hmem
      have hmin := Nat.find_min hex_len (show L - t.val < L by omega)
      apply hmin
      refine ⟨fun r => w ⟨t.val + r.val, by omega⟩, ?_, ?_, ?_⟩
      · simpa using hmem
      · convert hwL using 2; ext; dsimp; omega
      · intro r
        convert hwadj ⟨t.val + r.val, by omega⟩ using 2
        · ext; simp
        · ext; simp; omega
    have hw_not_X2 : ∀ t : Fin (L + 1), t.val < L → w t ∉ X₂ := by
      intro t ht hmem
      have hmin := Nat.find_min hex_len (show t.val < L by omega)
      apply hmin
      refine ⟨fun r => w ⟨r.val, by omega⟩, ?_, ?_, ?_⟩
      · simpa using hw0
      · simpa using hmem
      · intro r
        convert hwadj ⟨r.val, by omega⟩ using 2
        · ext; simp
        · ext; simp
    -- 2. No forward shortcut adj (w a) (w b) with a + 1 < b.
    have hno_short : ∀ a b : Fin (L + 1), a.val + 1 < b.val → ¬ adj (w a) (w b) := by
      intro a b hab hadj_ab
      let L' := a.val + 1 + (L - b.val)
      have hL'_lt : L' < L := by omega
      apply Nat.find_min hex_len hL'_lt
      let w' : Fin (L' + 1) → α := fun r =>
        if hr : r.val ≤ a.val then w ⟨r.val, by omega⟩
        else w ⟨b.val + (r.val - (a.val + 1)), by omega⟩
      refine ⟨w', ?_, ?_, ?_⟩
      · simpa [w'] using hw0
      · have hcond : ¬ (L' ≤ a.val) := by omega
        simp only [w', dif_neg hcond]
        convert hwL using 2; ext; dsimp; omega
      · intro t
        by_cases h1 : t.val < a.val
        · have hcs : t.castSucc.val ≤ a.val := by simp; omega
          have hs : t.succ.val ≤ a.val := by simp; omega
          simp only [w', dif_pos hcs, dif_pos hs]
          exact hwadj ⟨t.val, by omega⟩
        · by_cases h2 : t.val = a.val
          · have hcs : t.castSucc.val ≤ a.val := by simp; omega
            have hs : ¬ (t.succ.val ≤ a.val) := by simp; omega
            simp only [w', dif_pos hcs, dif_neg hs]
            have ha1 : (⟨t.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = a := Fin.ext (by simp [h2])
            have hb1 : (⟨b.val + (t.succ.val - (a.val + 1)), by simp; omega⟩ : Fin (L + 1)) = b :=
              Fin.ext (by simp [h2])
            rw [ha1, hb1]
            exact hadj_ab
          · have hcs : ¬ (t.castSucc.val ≤ a.val) := by simp; omega
            have hs : ¬ (t.succ.val ≤ a.val) := by simp; omega
            simp only [w', dif_neg hcs, dif_neg hs]
            convert hwadj ⟨b.val + (t.val - (a.val + 1)), by omega⟩ using 2
            · ext; simp
            · ext; simp; omega
    -- 3. Vertices of w are pairwise distinct!
    have hw_inj : Function.Injective w := by
      have hord : ∀ a b : Fin (L + 1), a.val < b.val → w a ≠ w b := by
        intro a b hlt hab
        -- Skipping from a to b gives a strictly shorter walk of length L - (b - a) < L!
        let L' := a.val + (L - b.val)
        have hL'_lt : L' < L := by have := b.isLt; omega
        apply Nat.find_min hex_len hL'_lt
        let w' : Fin (L' + 1) → α := fun r =>
          if hr : r.val ≤ a.val then w ⟨r.val, by omega⟩
          else w ⟨b.val + (r.val - a.val), by have := r.isLt; dsimp only [L'] at this; omega⟩
        refine ⟨w', ?_, ?_, ?_⟩
        · simpa [w'] using hw0
        · by_cases hbL : b.val = L
          · have hL'eq : L' = a.val := by omega
            simp only [w', dif_pos hL'eq.le]
            have : w ⟨L', by omega⟩ = w b := by rw [← hab]; congr 1; exact Fin.ext hL'eq
            rw [this]
            convert hwL using 2; exact Fin.ext hbL
          · have hcond : ¬ (L' ≤ a.val) := by have := b.isLt; omega
            simp only [w', dif_neg hcond]
            convert hwL using 2; ext; dsimp; omega
        · intro t
          have htlt : t.val < L' := t.isLt
          dsimp only [L'] at htlt
          by_cases h1 : t.val < a.val
          · have hcs : t.castSucc.val ≤ a.val := by simp; omega
            have hs : t.succ.val ≤ a.val := by simp; omega
            simp only [w', dif_pos hcs, dif_pos hs]
            exact hwadj ⟨t.val, by omega⟩
          · by_cases h2 : t.val = a.val
            · have hcs : t.castSucc.val ≤ a.val := by simp; omega
              have hs : ¬ (t.succ.val ≤ a.val) := by simp; omega
              simp only [w', dif_pos hcs, dif_neg hs]
              have ha1 : (⟨t.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = a := Fin.ext (by simp [h2])
              rw [ha1, hab]
              convert hwadj ⟨b.val, by omega⟩ using 2
              · ext; simp
              · ext; simp [h2]
            · have hcs : ¬ (t.castSucc.val ≤ a.val) := by simp; omega
              have hs : ¬ (t.succ.val ≤ a.val) := by simp; omega
              simp only [w', dif_neg hcs, dif_neg hs]
              convert hwadj ⟨b.val + (t.val - a.val), by omega⟩ using 2
              · ext; simp
              · ext; simp; omega
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hord a b hlt hab
      · exact hord b a hlt hab.symm
    -- 4. Parity: even indices are in M₁.E \ I, odd indices are in I, so L = 2*k!
    have hparity : ∀ t : Fin (L + 1),
        (t.val % 2 = 0 → w t ∈ M₁.E \ I) ∧ (t.val % 2 = 1 → w t ∈ I) := by
      intro ⟨t, ht⟩
      induction t with
      | zero => exact ⟨fun _ => hw0.1, fun h => by simp at h⟩
      | succ m ih =>
          have ih' := ih (by omega)
          have hstep := hwadj ⟨m, by omega⟩
          rcases hstep with ⟨hxI, hyE, _⟩ | ⟨hyE, hxI, _⟩
          · -- arc1: w m ∈ I, w (m+1) ∈ E \ I
            have hm1 : m % 2 = 1 := by
              by_contra h0
              have : m % 2 = 0 := by omega
              exact (ih'.1 this).2 hxI
            exact ⟨fun _ => hyE, fun h => by simp at h; omega⟩
          · -- arc2: w m ∈ E \ I, w (m+1) ∈ I
            have hm0 : m % 2 = 0 := by
              by_contra h1
              have : m % 2 = 1 := by omega
              exact hyE.2 (ih'.2 this)
            exact ⟨fun h => by simp at h; omega, fun _ => hxI⟩
    have hL_even : L % 2 = 0 := by
      by_contra hodd
      have : L % 2 = 1 := by omega
      exact hwL.1.2 ((hparity ⟨L, Nat.lt_succ_self L⟩).2 this)
    let k := L / 2
    have hL_eq : L = 2 * k := by omega
    -- Case k = 0: w 0 ∈ X₁ ∩ X₂, so insert (w 0) I is a larger common independent set!
    by_cases hk0 : k = 0
    · have hL0 : L = 0 := by omega
      have hw0_X2 : w 0 ∈ X₂ := by convert hwL using 2; exact Fin.ext hL0.symm
      have hcard := hImax (insert (w 0) I) hw0.2 hw0_X2.2
      rw [Set.ncard_insert_of_notMem hw0.1.2 hI1.finite] at hcard
      omega
    -- Case k ≥ 1: extract X = {x_0, ..., x_{k-1}} ⊆ I and Y = {y_0, ..., y_k} ⊆ E \ I.
    let y : Fin (k + 1) → α := fun j => w ⟨2 * j.val, by omega⟩
    let x : Fin k → α := fun i => w ⟨2 * i.val + 1, by omega⟩
    have hxI : ∀ i : Fin k, x i ∈ I := fun i =>
      (hparity ⟨2 * i.val + 1, by omega⟩).2 (by simp)
    have hyE : ∀ j : Fin (k + 1), y j ∈ M₁.E \ I := fun j =>
      (hparity ⟨2 * j.val, by omega⟩).1 (by simp)
    have hx_inj : Function.Injective x := fun i j h => by
      have := congrArg Fin.val (hw_inj h); dsimp at this; exact Fin.ext (by omega)
    have hy_inj : Function.Injective y := fun i j h => by
      have := congrArg Fin.val (hw_inj h); dsimp at this; exact Fin.ext (by omega)
    -- Step 4a: I' := (I \ range x) ∪ range y is independent in M₁!
    have hI'_1 : M₁.Indep ((I \ Set.range x) ∪ Set.range y) := by
      let I₁ : Set α := insert (y 0) I
      have hI₁ : M₁.Indep I₁ := by simpa [I₁, y] using hw0.2
      let y' : Fin k → α := fun i => y i.succ
      -- Every y' i is NOT in X₁, so y' i ∈ M₁.closure I ⊆ M₁.closure I₁.
      have hy'_clI : ∀ i : Fin k, y' i ∈ M₁.closure I := by
        intro i
        have hnotX1 : y' i ∉ X₁ := hw_not_X1 ⟨2 * i.succ.val, by omega⟩ (by dsimp; omega)
        have hnotind : ¬ M₁.Indep (insert (y' i) I) := fun h => hnotX1 ⟨hyE i.succ, h⟩
        by_contra hnotcl
        exact hnotind (hI1.insert_indep_iff.mpr (Or.inl ⟨(hyE i.succ).1, hnotcl⟩))
      -- Restrict M₁ to R₁ := I₁ ∪ range y', where I₁ is a basis!
      let R₁ : Set α := I₁ ∪ Set.range y'
      have hR₁_sub : R₁ ⊆ M₁.E := by
        rintro z ((rfl | hzI) | ⟨i, rfl⟩)
        · exact (hyE 0).1
        · exact hIsub hzI
        · exact (hyE i.succ).1
      have hI₁_base : (M₁ ↾ R₁).IsBase I₁ := by
        rw [Matroid.isBase_iff_maximal_indep]
        refine ⟨Matroid.restrict_indep_iff.mpr ⟨hI₁, Set.subset_union_left⟩, ?_⟩
        intro K hK_res hsub
        obtain ⟨hK, hKR⟩ := Matroid.restrict_indep_iff.mp hK_res
        intro z hzK
        by_contra hzI₁
        have hz_y' : z ∈ Set.range y' := by
          rcases hKR hzK with hz1 | hz2
          · exact absurd hz1 hzI₁
          · exact hz2
        rcases hz_y' with ⟨i, rfl⟩
        have hcl : y' i ∈ M₁.closure I₁ := M₁.closure_subset_closure (Set.subset_insert _ _) (hy'_clI i)
        have hdep : M₁.Dep (insert (y' i) I₁) := hI₁.insert_dep_iff.mpr ⟨hcl, hzI₁⟩
        exact hdep.not_indep (hK.subset (Set.insert_subset hzK hsub))
      -- Check exchanges in M₁ ↾ R₁ between x : Fin k → I₁ and y' : Fin k → R₁ \ I₁.
      have hR₁_exch : ∀ i j : Fin k,
          (M₁ ↾ R₁).IsBase (insert (y' j) (I₁ \ {x i})) ↔ M₁.Indep (insert (y' j) (I \ {x i})) := by
        intro i j
        have hxiI₁ : x i ∈ I₁ := Set.mem_insert_of_mem _ (hxI i)
        have hyjI₁ : y' j ∉ I₁ := by
          intro hmem
          rcases Set.mem_insert_iff.mp hmem with hEq | hmemI
          · have := hy_inj hEq; exact absurd (congrArg Fin.val this) (by simp)
          · exact (hyE j.succ).2 hmemI
        -- Same fundamental circuit in I₁ as in I!
        have hfc : M₁.fundCircuit (y' j) I₁ = M₁.fundCircuit (y' j) I := by
          have hC : M₁.IsCircuit (M₁.fundCircuit (y' j) I) :=
            hI1.fundCircuit_isCircuit (hy'_clI j) (hyE j.succ).2
          have hsub : M₁.fundCircuit (y' j) I ⊆ insert (y' j) I₁ :=
            (M₁.fundCircuit_subset_insert _ _).trans (Set.insert_subset_insert (Set.subset_insert _ _))
          exact (hC.eq_fundCircuit_of_subset hI₁ hsub).symm
        have heq1 : insert (y' j) I₁ \ {x i} = insert (y' j) (I₁ \ {x i}) := by
          ext z; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hne⟩
          · rintro (rfl | ⟨hz, hne⟩)
            · exact ⟨Or.inl rfl, fun h => hyjI₁ (h ▸ hxiI₁)⟩
            · exact ⟨Or.inr hz, hne⟩
        have heq2 : insert (y' j) I \ {x i} = insert (y' j) (I \ {x i}) := by
          ext z; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hne⟩
          · rintro (rfl | ⟨hz, hne⟩)
            · exact ⟨Or.inl rfl, fun h => (hyE j.succ).2 (by rw [show y j.succ = x i from h]; exact hxI i)⟩
            · exact ⟨Or.inr hz, hne⟩
        have hiff_fc1 : M₁.Indep (insert (y' j) (I₁ \ {x i})) ↔ x i ∈ M₁.fundCircuit (y' j) I₁ := by
          rw [← heq1]
          exact (hI₁.mem_fundCircuit_iff
            (M₁.closure_subset_closure (Set.subset_insert _ _) (hy'_clI j)) hyjI₁).symm
        have hiff_fc2 : M₁.Indep (insert (y' j) (I \ {x i})) ↔ x i ∈ M₁.fundCircuit (y' j) I := by
          rw [← heq2]
          exact (hI1.mem_fundCircuit_iff (hy'_clI j) (hyE j.succ).2).symm
        have hR₁_fin : (M₁ ↾ R₁).Finite := ⟨M₁.ground_finite.subset hR₁_sub⟩
        constructor
        · intro hbas
          have hind : M₁.Indep (insert (y' j) (I₁ \ {x i})) :=
            (Matroid.restrict_indep_iff.mp hbas.indep).1
          rw [hiff_fc2, ← hfc, ← hiff_fc1]
          exact hind
        · intro hind
          have hind1 : M₁.Indep (insert (y' j) (I₁ \ {x i})) := by
            rw [hiff_fc1, hfc, ← hiff_fc2]; exact hind
          have hsubR : insert (y' j) (I₁ \ {x i}) ⊆ R₁ :=
            Set.insert_subset (Or.inr ⟨j, rfl⟩) (Set.diff_subset.trans Set.subset_union_left)
          have hindR : (M₁ ↾ R₁).Indep (insert (y' j) (I₁ \ {x i})) :=
            Matroid.restrict_indep_iff.mpr ⟨hind1, hsubR⟩
          have hnotmem1 : y' j ∉ I₁ \ {x i} := fun h => hyjI₁ h.1
          have hcard : (insert (y' j) (I₁ \ {x i})).ncard = rank (M₁ ↾ R₁) := by
            rw [Set.ncard_insert_of_notMem hnotmem1 hI₁.finite.sdiff,
              Set.ncard_sdiff_singleton_of_mem hxiI₁, ncard_eq_rank_of_isBase hI₁_base]
            have hpos : 0 < rank (M₁ ↾ R₁) := by
              rw [← ncard_eq_rank_of_isBase hI₁_base]
              exact (Set.ncard_pos hI₁.finite).mpr ⟨x i, hxiI₁⟩
            omega
          exact (isBase_iff_indep_ncard hindR.finite).mpr ⟨hindR, hcard⟩
      -- Diagonal holds from path steps (2i+1 → 2i+2).
      have hdiag1 : ∀ i : Fin k, (M₁ ↾ R₁).IsBase (insert (y' i) (I₁ \ {x i})) := by
        intro i
        rw [hR₁_exch]
        have hstep := hwadj ⟨2 * i.val + 1, by omega⟩
        rcases hstep with ⟨_, _, hind⟩ | ⟨hyE', _, _⟩
        · exact hind
        · exact absurd (hxI i) hyE'.2
      -- Upper triangle is empty (no shortcut from 2i+1 to 2j+2 for j > i).
      have htri1 : ∀ i j : Fin k, i.val < j.val → ¬ (M₁ ↾ R₁).IsBase (insert (y' j) (I₁ \ {x i})) := by
        intro i j hij hbas
        rw [hR₁_exch] at hbas
        exact hno_short ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.succ.val, by omega⟩ (by dsimp; omega)
          (Or.inl ⟨hxI i, hyE j.succ, hbas⟩)
      -- Any permutation σ matching x i to y' (σ i) must satisfy σ i ≤ i for all i, hence σ = 1!
      have huniq1 : ∀ σ : Equiv.Perm (Fin k),
          (∀ i, (M₁ ↾ R₁).IsBase (insert (y' (σ i)) (I₁ \ {x i}))) → σ = 1 := by
        intro σ hσ
        have hle : ∀ i : Fin k, (σ i).val ≤ i.val := by
          intro i
          by_contra hgt
          exact htri1 i (σ i) (by omega) (hσ i)
        have hsum_eq : ∑ i : Fin k, (σ i).val = ∑ i : Fin k, i.val :=
          Equiv.sum_comp σ (fun i : Fin k => i.val)
        have heq_all : ∀ i ∈ (Finset.univ : Finset (Fin k)), (σ i).val = i.val :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum_eq
        ext i; exact heq_all i (Finset.mem_univ i)
      have hR₁_fin : (M₁ ↾ R₁).Finite := ⟨M₁.ground_finite.subset hR₁_sub⟩
      have hbas1 : (M₁ ↾ R₁).IsBase ((I₁ \ Set.range x) ∪ Set.range y') :=
        isBase_sdiff_union_of_unique_matching hI₁_base x y' hx_inj
          (fun a b h => Fin.succ_injective _ (hy_inj h))
          (fun i => Set.mem_insert_of_mem _ (hxI i))
          (fun i => Or.inr ⟨i, rfl⟩)
          (fun i hmem => by
            rcases Set.mem_insert_iff.mp hmem with hEq | hmemI
            · exact absurd (congrArg Fin.val (hy_inj hEq)) (by simp)
            · exact (hyE i.succ).2 hmemI)
          hdiag1 huniq1
      have hset1 : (I₁ \ Set.range x) ∪ Set.range y' = (I \ Set.range x) ∪ Set.range y := by
        ext z
        simp only [I₁, y', Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_range]
        constructor
        · rintro (⟨rfl | hzI, hnotx⟩ | ⟨i, rfl⟩)
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inl ⟨hzI, hnotx⟩
          · exact Or.inr ⟨i.succ, rfl⟩
        · rintro (⟨hzI, hnotx⟩ | ⟨j, rfl⟩)
          · exact Or.inl ⟨Or.inr hzI, hnotx⟩
          · refine Fin.cases ?_ ?_ j
            · refine Or.inl ⟨Or.inl rfl, ?_⟩
              rintro ⟨i, hEq⟩
              exact (hyE 0).2 (hEq ▸ hxI i)
            · intro i; exact Or.inr ⟨i, rfl⟩
      rw [hset1] at hbas1
      exact (Matroid.restrict_indep_iff.mp hbas1.indep).1
    -- Step 4b: Symmetrically, I' := (I \ range x) ∪ range y is independent in M₂!
    have hI'_2 : M₂.Indep ((I \ Set.range x) ∪ Set.range y) := by
      let I₂ : Set α := insert (y (Fin.last k)) I
      have hI₂ : M₂.Indep I₂ := by
        have : y (Fin.last k) = w ⟨L, Nat.lt_succ_self L⟩ := by
          simp only [y]; congr 1; exact Fin.ext (by simp; omega)
        simpa [I₂, this] using hwL.2
      let y'' : Fin k → α := fun i => y i.castSucc
      have hy''_clI : ∀ i : Fin k, y'' i ∈ M₂.closure I := by
        intro i
        have hnotX2 : y'' i ∉ X₂ := hw_not_X2 ⟨2 * i.val, by omega⟩ (by dsimp; omega)
        have hnotind : ¬ M₂.Indep (insert (y'' i) I) := fun h => hnotX2 ⟨hyE i.castSucc, h⟩
        by_contra hnotcl
        exact hnotind (hI2.insert_indep_iff.mpr (Or.inl ⟨hE ▸ (hyE i.castSucc).1, hnotcl⟩))
      let R₂ : Set α := I₂ ∪ Set.range y''
      have hR₂_sub : R₂ ⊆ M₂.E := by
        rw [← hE]
        rintro z ((rfl | hzI) | ⟨i, rfl⟩)
        · exact (hyE (Fin.last k)).1
        · exact hIsub hzI
        · exact (hyE i.castSucc).1
      have hI₂_base : (M₂ ↾ R₂).IsBase I₂ := by
        rw [Matroid.isBase_iff_maximal_indep]
        refine ⟨Matroid.restrict_indep_iff.mpr ⟨hI₂, Set.subset_union_left⟩, ?_⟩
        intro K hK_res hsub
        obtain ⟨hK, hKR⟩ := Matroid.restrict_indep_iff.mp hK_res
        intro z hzK
        by_contra hzI₂
        have hz_y'' : z ∈ Set.range y'' := by
          rcases hKR hzK with hz1 | hz2
          · exact absurd hz1 hzI₂
          · exact hz2
        rcases hz_y'' with ⟨i, rfl⟩
        have hcl : y'' i ∈ M₂.closure I₂ := M₂.closure_subset_closure (Set.subset_insert _ _) (hy''_clI i)
        have hdep : M₂.Dep (insert (y'' i) I₂) := hI₂.insert_dep_iff.mpr ⟨hcl, hzI₂⟩
        exact hdep.not_indep (hK.subset (Set.insert_subset hzK hsub))
      have hR₂_exch : ∀ i j : Fin k,
          (M₂ ↾ R₂).IsBase (insert (y'' j) (I₂ \ {x i})) ↔ M₂.Indep (insert (y'' j) (I \ {x i})) := by
        intro i j
        have hxiI₂ : x i ∈ I₂ := Set.mem_insert_of_mem _ (hxI i)
        have hyjI₂ : y'' j ∉ I₂ := by
          intro hmem
          rcases Set.mem_insert_iff.mp hmem with hEq | hmemI
          · have := congrArg Fin.val (hy_inj hEq); simp at this; omega
          · exact (hyE j.castSucc).2 hmemI
        have hfc : M₂.fundCircuit (y'' j) I₂ = M₂.fundCircuit (y'' j) I := by
          have hC : M₂.IsCircuit (M₂.fundCircuit (y'' j) I) :=
            hI2.fundCircuit_isCircuit (hy''_clI j) (hyE j.castSucc).2
          have hsub : M₂.fundCircuit (y'' j) I ⊆ insert (y'' j) I₂ :=
            (M₂.fundCircuit_subset_insert _ _).trans (Set.insert_subset_insert (Set.subset_insert _ _))
          exact (hC.eq_fundCircuit_of_subset hI₂ hsub).symm
        have heq1 : insert (y'' j) I₂ \ {x i} = insert (y'' j) (I₂ \ {x i}) := by
          ext z; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hne⟩
          · rintro (rfl | ⟨hz, hne⟩)
            · exact ⟨Or.inl rfl, fun h => hyjI₂ (h ▸ hxiI₂)⟩
            · exact ⟨Or.inr hz, hne⟩
        have heq2 : insert (y'' j) I \ {x i} = insert (y'' j) (I \ {x i}) := by
          ext z; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hne⟩
          · rintro (rfl | ⟨hz, hne⟩)
            · exact ⟨Or.inl rfl, fun h => (hyE j.castSucc).2 (by rw [show y j.castSucc = x i from h]; exact hxI i)⟩
            · exact ⟨Or.inr hz, hne⟩
        have hiff_fc1 : M₂.Indep (insert (y'' j) (I₂ \ {x i})) ↔ x i ∈ M₂.fundCircuit (y'' j) I₂ := by
          rw [← heq1]
          exact (hI₂.mem_fundCircuit_iff
            (M₂.closure_subset_closure (Set.subset_insert _ _) (hy''_clI j)) hyjI₂).symm
        have hiff_fc2 : M₂.Indep (insert (y'' j) (I \ {x i})) ↔ x i ∈ M₂.fundCircuit (y'' j) I := by
          rw [← heq2]
          exact (hI2.mem_fundCircuit_iff (hy''_clI j) (hyE j.castSucc).2).symm
        have hR₂_fin : (M₂ ↾ R₂).Finite := ⟨M₂.ground_finite.subset hR₂_sub⟩
        constructor
        · intro hbas
          have hind : M₂.Indep (insert (y'' j) (I₂ \ {x i})) :=
            (Matroid.restrict_indep_iff.mp hbas.indep).1
          rw [hiff_fc2, ← hfc, ← hiff_fc1]
          exact hind
        · intro hind
          have hind2 : M₂.Indep (insert (y'' j) (I₂ \ {x i})) := by
            rw [hiff_fc1, hfc, ← hiff_fc2]; exact hind
          have hsubR : insert (y'' j) (I₂ \ {x i}) ⊆ R₂ :=
            Set.insert_subset (Or.inr ⟨j, rfl⟩) (Set.diff_subset.trans Set.subset_union_left)
          have hindR : (M₂ ↾ R₂).Indep (insert (y'' j) (I₂ \ {x i})) :=
            Matroid.restrict_indep_iff.mpr ⟨hind2, hsubR⟩
          have hnotmem2 : y'' j ∉ I₂ \ {x i} := fun h => hyjI₂ h.1
          have hcard : (insert (y'' j) (I₂ \ {x i})).ncard = rank (M₂ ↾ R₂) := by
            rw [Set.ncard_insert_of_notMem hnotmem2 hI₂.finite.sdiff,
              Set.ncard_sdiff_singleton_of_mem hxiI₂, ncard_eq_rank_of_isBase hI₂_base]
            have hpos : 0 < rank (M₂ ↾ R₂) := by
              rw [← ncard_eq_rank_of_isBase hI₂_base]
              exact (Set.ncard_pos hI₂.finite).mpr ⟨x i, hxiI₂⟩
            omega
          exact (isBase_iff_indep_ncard hindR.finite).mpr ⟨hindR, hcard⟩
      have hdiag2 : ∀ i : Fin k, (M₂ ↾ R₂).IsBase (insert (y'' i) (I₂ \ {x i})) := by
        intro i
        rw [hR₂_exch]
        have hstep := hwadj ⟨2 * i.val, by omega⟩
        rcases hstep with ⟨hxI', _, _⟩ | ⟨_, _, hind⟩
        · exact absurd hxI' (hyE i.castSucc).2
        · exact hind
      -- Lower triangle is empty (no shortcut from y'' j = w(2j) to x i = w(2i+1) for j < i).
      have htri2 : ∀ i j : Fin k, j.val < i.val → ¬ (M₂ ↾ R₂).IsBase (insert (y'' j) (I₂ \ {x i})) := by
        intro i j hji hbas
        rw [hR₂_exch] at hbas
        exact hno_short ⟨2 * j.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega)
          (Or.inr ⟨hyE j.castSucc, hxI i, hbas⟩)
      have huniq2 : ∀ σ : Equiv.Perm (Fin k),
          (∀ i, (M₂ ↾ R₂).IsBase (insert (y'' (σ i)) (I₂ \ {x i}))) → σ = 1 := by
        intro σ hσ
        have hge : ∀ i : Fin k, i.val ≤ (σ i).val := by
          intro i
          by_contra hlt
          exact htri2 i (σ i) (by omega) (hσ i)
        have hsum_eq : ∑ i : Fin k, i.val = ∑ i : Fin k, (σ i).val :=
          (Equiv.sum_comp σ (fun i : Fin k => i.val)).symm
        have heq_all : ∀ i ∈ (Finset.univ : Finset (Fin k)), i.val = (σ i).val :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ => hge i)).mp hsum_eq
        ext i; exact (heq_all i (Finset.mem_univ i)).symm
      have hR₂_fin : (M₂ ↾ R₂).Finite := ⟨M₂.ground_finite.subset hR₂_sub⟩
      have hbas2 : (M₂ ↾ R₂).IsBase ((I₂ \ Set.range x) ∪ Set.range y'') :=
        isBase_sdiff_union_of_unique_matching hI₂_base x y'' hx_inj
          (fun a b h => Fin.castSucc_injective _ (hy_inj h))
          (fun i => Set.mem_insert_of_mem _ (hxI i))
          (fun i => Or.inr ⟨i, rfl⟩)
          (fun i hmem => by
            rcases Set.mem_insert_iff.mp hmem with hEq | hmemI
            · have := congrArg Fin.val (hy_inj hEq); simp at this; omega
            · exact (hyE i.castSucc).2 hmemI)
          hdiag2 huniq2
      have hset2 : (I₂ \ Set.range x) ∪ Set.range y'' = (I \ Set.range x) ∪ Set.range y := by
        ext z
        simp only [I₂, y'', Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_range]
        constructor
        · rintro (⟨rfl | hzI, hnotx⟩ | ⟨i, rfl⟩)
          · exact Or.inr ⟨Fin.last k, rfl⟩
          · exact Or.inl ⟨hzI, hnotx⟩
          · exact Or.inr ⟨i.castSucc, rfl⟩
        · rintro (⟨hzI, hnotx⟩ | ⟨j, rfl⟩)
          · exact Or.inl ⟨Or.inr hzI, hnotx⟩
          · refine Fin.lastCases ?_ ?_ j
            · refine Or.inl ⟨Or.inl rfl, ?_⟩
              rintro ⟨i, hEq⟩
              exact (hyE (Fin.last k)).2 (hEq ▸ hxI i)
            · intro i; exact Or.inr ⟨i, rfl⟩
      rw [hset2] at hbas2
      exact (Matroid.restrict_indep_iff.mp hbas2.indep).1
    -- Cardinality contradiction: |(I \ range x) ∪ range y| = |I| + 1 > |I|!
    have hdj : Disjoint (I \ Set.range x) (Set.range y) := by
      rw [Set.disjoint_left]
      rintro z ⟨hzI, _⟩ ⟨j, rfl⟩
      exact (hyE j).2 hzI
    have hx_sub : Set.range x ⊆ I := by rintro z ⟨i, rfl⟩; exact hxI i
    have hcard_x : (Set.range x).ncard = k := by
      rw [Set.ncard_range_of_injective hx_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_y : (Set.range y).ncard = k + 1 := by
      rw [Set.ncard_range_of_injective hy_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_new : ((I \ Set.range x) ∪ Set.range y).ncard = I.ncard + 1 := by
      have hdiff : (I \ Set.range x).ncard + (Set.range x).ncard = I.ncard := by
        rw [← Set.ncard_union_eq Set.disjoint_sdiff_left hI1.finite.sdiff (Set.finite_range x),
          Set.diff_union_of_subset hx_sub]
      rw [Set.ncard_union_eq hdj hI1.finite.sdiff (Set.finite_range y), hcard_y]
      rw [hcard_x] at hdiff
      omega
    have hle := hImax _ hI'_1 hI'_2
    omega
  -- Now construct the certificate subset A := M₁.E \ R, where R is reachable from X₁!
  let R : Set α := {v ∈ M₁.E | ∃ u ∈ X₁, Relation.ReflTransGen adj u v}
  let A : Set α := M₁.E \ R
  have hAsub : A ⊆ M₁.E := Set.diff_subset
  -- Bound 1: A ⊆ M₁.closure (I ∩ A), so rk M₁ A ≤ (I ∩ A).ncard.
  have hA_cl : A ⊆ M₁.closure (I ∩ A) := by
    intro y hyA
    by_cases hyI : y ∈ I
    · exact M₁.subset_closure (I ∩ A) (Set.inter_subset_left.trans hIsub) ⟨hyI, hyA⟩
    · have hyNotX1 : y ∉ X₁ := fun h => hyA.2 ⟨hyA.1, y, h, Relation.ReflTransGen.refl⟩
      have hy_clI : y ∈ M₁.closure I := by
        by_contra hnc
        exact hyNotX1 ⟨⟨hyA.1, hyI⟩, hI1.insert_indep_iff.mpr (Or.inl ⟨hyA.1, hnc⟩)⟩
      have hC : M₁.IsCircuit (M₁.fundCircuit y I) := hI1.fundCircuit_isCircuit hy_clI hyI
      have hCsub : M₁.fundCircuit y I \ {y} ⊆ I ∩ A := by
        intro x ⟨hxC, hxne⟩
        have hxI : x ∈ I := by
          rcases Set.mem_insert_iff.mp (M₁.fundCircuit_subset_insert y I hxC) with rfl | hx
          · exact absurd rfl hxne
          · exact hx
        refine ⟨hxI, hIsub hxI, ?_⟩
        intro hxR
        -- If x ∈ R, then arc1 x y gives y ∈ R, contradicting y ∈ A = E \ R!
        have hind : M₁.Indep (insert y I \ {x}) :=
          (hI1.mem_fundCircuit_iff hy_clI hyI).mp hxC
        have heq_set : insert y I \ {x} = insert y (I \ {x}) := by
          ext z; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hne⟩
          · rintro (rfl | ⟨hz, hne⟩)
            · exact ⟨Or.inl rfl, fun h => hyI (h ▸ hxI)⟩
            · exact ⟨Or.inr hz, hne⟩
        rw [heq_set] at hind
        rcases hxR.2 with ⟨u, huX1, hreach⟩
        exact hyA.2 ⟨hyA.1, u, huX1, hreach.tail (Or.inl ⟨hxI, ⟨hyA.1, hyI⟩, hind⟩)⟩
      exact (M₁.closure_subset_closure hCsub) (hC.mem_closure_sdiff_singleton_of_mem (M₁.mem_fundCircuit y I))
  have hrk1 : rk M₁ A ≤ (I ∩ A).ncard := by
    have h1 := rk_mono (M := M₁) hA_cl
    rw [rk_closure, rk_eq_ncard_of_indep (hI1.subset Set.inter_subset_left)] at h1
    exact h1
  -- Bound 2: M₁.E \ A = R ⊆ M₂.closure (I \ A), so rk M₂ (M₁.E \ A) ≤ (I \ A).ncard.
  have hEA_eq : M₁.E \ A = R := by
    ext x
    simp only [A, R, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxE, hnot⟩
      by_contra hxR
      exact hnot ⟨hxE, hxR⟩
    · rintro ⟨hxE, hreach⟩
      exact ⟨hxE, fun h => h.2 ⟨hxE, hreach⟩⟩
  have hR_cl : R ⊆ M₂.closure (I \ A) := by
    intro y hyR
    by_cases hyI : y ∈ I
    · have hyNotA : y ∉ A := fun h => h.2 hyR
      exact M₂.subset_closure (I \ A) (Set.diff_subset.trans (hE ▸ hIsub)) ⟨hyI, hyNotA⟩
    · have hyNotX2 : y ∉ X₂ := by
        intro hmem
        rcases hyR.2 with ⟨u, huX1, hreach⟩
        exact hno_path u huX1 y hmem hreach
      have hy_clI : y ∈ M₂.closure I := by
        by_contra hnc
        exact hyNotX2 ⟨⟨hyR.1, hyI⟩, hI2.insert_indep_iff.mpr (Or.inl ⟨hE ▸ hyR.1, hnc⟩)⟩
      have hC : M₂.IsCircuit (M₂.fundCircuit y I) := hI2.fundCircuit_isCircuit hy_clI hyI
      have hCsub : M₂.fundCircuit y I \ {y} ⊆ I \ A := by
        intro x ⟨hxC, hxne⟩
        have hxI : x ∈ I := by
          rcases Set.mem_insert_iff.mp (M₂.fundCircuit_subset_insert y I hxC) with rfl | hx
          · exact absurd rfl hxne
          · exact hx
        refine ⟨hxI, ?_⟩
        intro hxA
        -- If x ∈ A = E \ R, yet arc2 y x exists and y ∈ R, then x ∈ R, contradiction!
        have hind : M₂.Indep (insert y I \ {x}) :=
          (hI2.mem_fundCircuit_iff hy_clI hyI).mp hxC
        have heq_set : insert y I \ {x} = insert y (I \ {x}) := by
          ext z; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hne⟩
          · rintro (rfl | ⟨hz, hne⟩)
            · exact ⟨Or.inl rfl, fun h => hyI (h ▸ hxI)⟩
            · exact ⟨Or.inr hz, hne⟩
        rw [heq_set] at hind
        rcases hyR.2 with ⟨u, huX1, hreach⟩
        exact hxA.2 ⟨hIsub hxI, u, huX1, hreach.tail (Or.inr ⟨⟨hyR.1, hyI⟩, hxI, hind⟩)⟩
      exact (M₂.closure_subset_closure hCsub) (hC.mem_closure_sdiff_singleton_of_mem (M₂.mem_fundCircuit y I))
  have hrk2 : rk M₂ (M₁.E \ A) ≤ (I \ A).ncard := by
    rw [hEA_eq]
    have h2 := rk_mono (M := M₂) hR_cl
    rw [rk_closure, rk_eq_ncard_of_indep (hI2.subset Set.diff_subset)] at h2
    exact h2
  -- Reverse inequality is immediate from independence of I.
  have hge1 : (I ∩ A).ncard ≤ rk M₁ A := by
    have := rk_mono (M := M₁) (Set.inter_subset_right (s := I) (t := A))
    rwa [rk_eq_ncard_of_indep (hI1.subset Set.inter_subset_left)] at this
  have hge2 : (I \ A).ncard ≤ rk M₂ (M₁.E \ A) := by
    have := rk_mono (M := M₂) (Set.diff_subset_diff_left hIsub (t := A))
    rwa [rk_eq_ncard_of_indep (hI2.subset Set.diff_subset)] at this
  have hsplit : (I ∩ A).ncard + (I \ A).ncard = I.ncard := by
    rw [← Set.ncard_union_eq (Set.disjoint_sdiff_inter.symm) (hI1.finite.inter_of_left A) hI1.finite.sdiff,
      Set.inter_union_sdiff]
  refine ⟨I, hIsub, hI1, hI2, A, hAsub, ?_⟩
  omega

/-- Common basis existence criterion from Edmonds' Matroid Intersection Theorem. -/
theorem exists_common_isBase_iff (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hE : M₁.E = M₂.E) (hrk : rank M₁ = rank M₂) :
    (∃ B, M₁.IsBase B ∧ M₂.IsBase B) ↔
      ∀ A ⊆ M₁.E, rank M₁ ≤ rk M₁ A + rk M₂ (M₁.E \ A) := by
  constructor
  · rintro ⟨B, hB1, hB2⟩ A _
    have hsplit : (B ∩ A).ncard + (B \ A).ncard = B.ncard := by
      rw [← Set.ncard_union_eq (Set.disjoint_sdiff_inter.symm) (hB1.finite.inter_of_left A) hB1.finite.sdiff,
        Set.inter_union_sdiff]
    have h1 : (B ∩ A).ncard ≤ rk M₁ A := by
      have := rk_mono (M := M₁) (Set.inter_subset_right (s := B) (t := A))
      rwa [rk_eq_ncard_of_indep (hB1.indep.subset Set.inter_subset_left)] at this
    have h2 : (B \ A).ncard ≤ rk M₂ (M₁.E \ A) := by
      have := rk_mono (M := M₂) (Set.diff_subset_diff_left hB1.subset_ground (t := A))
      rwa [rk_eq_ncard_of_indep (hB2.indep.subset Set.diff_subset)] at this
    rw [ncard_eq_rank_of_isBase hB1] at hsplit
    omega
  · intro hall
    obtain ⟨I, _, hI1, hI2, A, hAsub, hIeq⟩ := edmonds_matroid_intersection M₁ M₂ hE
    have hle : I.ncard ≤ rank M₁ := by
      have := rk_mono (M := M₁) hI1.subset_ground
      rwa [rk_eq_ncard_of_indep hI1, rk_ground] at this
    have hge : rank M₁ ≤ I.ncard := hIeq ▸ hall A hAsub
    have hcard : I.ncard = rank M₁ := le_antisymm hle hge
    exact ⟨I, (isBase_iff_indep_ncard hI1.finite).mpr ⟨hI1, hcard⟩,
      (isBase_iff_indep_ncard hI2.finite).mpr ⟨hI2, hcard.trans hrk⟩⟩

/-- **Edmonds–Fulkerson Matroid Partition Theorem**:
A finite ground set `E` can be partitioned into `k` pairwise disjoint independent sets
`I i` of matroids `M i` (all on ground set `E`) if and only if every subset `A ⊆ E`
satisfies `A.card ≤ ∑ i, rk (M i) A`. -/
theorem edmonds_matroid_partition [DecidableEq α] {k : ℕ} (E : Finset α)
    (M : Fin k → Matroid α) (hE : ∀ i, (M i).E = (E : Set α)) [∀ i, (M i).Finite] :
    (∃ I : Fin k → Finset α,
        (∀ i, (M i).Indep (I i : Set α)) ∧
        (∀ i j, i ≠ j → Disjoint (I i) (I j)) ∧
        Finset.univ.biUnion I = E) ↔
      ∀ A ⊆ E, A.card ≤ ∑ i : Fin k, rk (M i) (A : Set α) := by
  classical
  constructor
  · rintro ⟨I, hIind, _, hIunion⟩ A hAE
    have hAsub : A ⊆ Finset.univ.biUnion (fun i => A ∩ I i) := by
      intro e heA
      have heE : e ∈ Finset.univ.biUnion I := hIunion.symm ▸ hAE heA
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter] at heE ⊢
      rcases heE with ⟨i, hei⟩
      exact ⟨i, heA, hei⟩
    calc A.card ≤ (Finset.univ.biUnion (fun i => A ∩ I i)).card := Finset.card_le_card hAsub
      _ ≤ ∑ i : Fin k, (A ∩ I i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, rk (M i) (A : Set α) := by
          apply Finset.sum_le_sum
          intro i _
          have hind : (M i).Indep ((A ∩ I i : Finset α) : Set α) :=
            (hIind i).subset (by exact_mod_cast Finset.inter_subset_right)
          have hle := rk_mono (M := M i) (show ((A ∩ I i : Finset α) : Set α) ⊆ (A : Set α) by
            exact_mod_cast Finset.inter_subset_left)
          rw [rk_eq_ncard_of_indep hind, Set.ncard_coe_finset] at hle
          exact hle
  · intro hall
    -- Apply Edmonds' Matroid Intersection to directSumFin M and unit partitionMatroid by Prod.snd.
    let G : Finset (Fin k × α) := Finset.univ ×ˢ E
    let N₁ : Matroid (Fin k × α) := directSumFin E M hE
    let N₂ : Matroid (Fin k × α) := partitionMatroid G Prod.snd (fun _ => 1)
    have hEN : N₁.E = N₂.E := rfl
    obtain ⟨J, hJsub, hJ1, hJ2, S, hSsub, hJeq⟩ := edmonds_matroid_intersection N₁ N₂ hEN
    have hSfin : S.Finite := (G.finite_toSet).subset hSsub
    let Sf : Finset (Fin k × α) := hSfin.toFinset
    have hSf_coe : (Sf : Set (Fin k × α)) = S := hSfin.coe_toFinset
    have hSfG : Sf ⊆ G := by intro p hp; exact Finset.mem_coe.mp (hSsub (hSfin.mem_toFinset.mp hp))
    have hGS_coe : ((G \ Sf : Finset (Fin k × α)) : Set (Fin k × α)) = N₁.E \ S := by
      rw [Finset.coe_sdiff, hSf_coe]; rfl
    -- Lower bound rk N₁ S + rk N₂ (G \ S) ≥ E.card using A = {e ∈ E | ∀ i, (i, e) ∈ Sf}.
    let A : Finset α := E.filter (fun e => ∀ i : Fin k, (i, e) ∈ Sf)
    have hAE : A ⊆ E := Finset.filter_subset _ E
    have hrkN1 : ∑ i : Fin k, rk (M i) (A : Set α) ≤ rk N₁ S := by
      rw [← hSf_coe, directSumFin_rk E M hE hSfG]
      apply Finset.sum_le_sum
      intro i _
      apply rk_mono
      intro e he
      have heA := Finset.mem_coe.mp he
      have hmem : (i, e) ∈ Sf := (Finset.mem_filter.mp heA).2 i
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, e), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
    have hrkN2 : (E \ A).card ≤ rk N₂ (N₁.E \ S) := by
      rw [← hGS_coe, partitionMatroid_rk G Prod.snd (fun _ => 1) Finset.sdiff_subset]
      -- Every e ∈ E \ A has some i with (i, e) ∈ G \ Sf, contributing 1 to the sum.
      have hEA_sub : E \ A ⊆ G.image Prod.snd := by
        intro e he
        have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
        have hnotA : ¬ ∀ i : Fin k, (i, e) ∈ Sf := fun h =>
          (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heE, h⟩)
        push Not at hnotA
        rcases hnotA with ⟨i, _⟩
        exact Finset.mem_image.mpr ⟨(i, e), Finset.mem_product.mpr ⟨Finset.mem_univ i, heE⟩, rfl⟩
      calc (E \ A).card = ∑ _e ∈ E \ A, (1 : ℕ) := by simp
        _ ≤ ∑ e ∈ E \ A, min 1 (((G \ Sf).filter (fun p => p.2 = e)).card) := by
            apply Finset.sum_le_sum
            intro e he
            have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
            have hnotA : ¬ ∀ i : Fin k, (i, e) ∈ Sf := fun h =>
              (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heE, h⟩)
            push Not at hnotA
            rcases hnotA with ⟨i, hi⟩
            have hmem : (i, e) ∈ (G \ Sf).filter (fun p => p.2 = e) :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, heE⟩, hi⟩, rfl⟩
            have hpos : 0 < ((G \ Sf).filter (fun p => p.2 = e)).card := Finset.card_pos.mpr ⟨(i, e), hmem⟩
            omega
        _ ≤ ∑ e ∈ G.image Prod.snd, min 1 (((G \ Sf).filter (fun p => p.2 = e)).card) :=
            Finset.sum_le_sum_of_subset hEA_sub
    have hEcard_le : E.card ≤ J.ncard := by
      have hsplit : A.card + (E \ A).card = E.card := by
        rw [Finset.card_sdiff_of_subset hAE]
        have := Finset.card_le_card hAE
        omega
      have hA_bound := hall A hAE
      omega
    -- Convert J to Finset and extract I i := slice of J at coordinate i!
    have hJfin : J.Finite := hJ1.finite
    let Jf : Finset (Fin k × α) := hJfin.toFinset
    have hJf_coe : (Jf : Set (Fin k × α)) = J := hJfin.coe_toFinset
    have hJf1 : ∀ i, (M i).Indep (((Jf.filter (fun p => p.1 = i)).image Prod.snd : Finset α) : Set α) := by
      rw [← directSumFin_indep_finset_iff E M hE, hJf_coe]; exact hJ1
    have hJf2 : Jf ⊆ G ∧ ∀ e, (Jf.filter (fun p => p.2 = e)).card ≤ 1 := by
      rw [← partitionMatroid_indep_finset_iff G Prod.snd (fun _ => 1), hJf_coe]; exact hJ2
    let I : Fin k → Finset α := fun i => (Jf.filter (fun p => p.1 = i)).image Prod.snd
    have hIdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e hei hej
      simp only [I, Finset.mem_image, Finset.mem_filter] at hei hej
      rcases hei with ⟨⟨i1, e1⟩, ⟨h1, hi1⟩, he1⟩
      rcases hej with ⟨⟨j1, e2⟩, ⟨h2, hj1⟩, he2⟩
      dsimp at hi1 he1 hj1 he2
      subst i1 e1 j1 e2
      have hcard := hJf2.2 e
      have hsub2 : ({(i, e), (j, e)} : Finset (Fin k × α)) ⊆ Jf.filter (fun p => p.2 = e) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨h2, rfl⟩
      have hne : (i, e) ≠ (j, e) := fun h => hij (Prod.mk.inj h).1
      have h2le : 2 ≤ (Jf.filter (fun p => p.2 = e)).card := by
        calc 2 = ({(i, e), (j, e)} : Finset (Fin k × α)).card := (Finset.card_pair hne).symm
          _ ≤ (Jf.filter (fun p => p.2 = e)).card := Finset.card_le_card hsub2
      omega
    have hIunion_sub : Finset.univ.biUnion I ⊆ E := by
      intro e he
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_image, Finset.mem_filter] at he
      rcases he with ⟨i, p, ⟨hp, _⟩, rfl⟩
      exact (Finset.mem_product.mp (hJf2.1 hp)).2
    have hIunion_card : (Finset.univ.biUnion I).card = Jf.card := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hIdisj i j hij)]
      trans ∑ i : Fin k, (Jf.filter (fun p => p.1 = i)).card
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.card_image_of_injOn
        intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hpq
      · rw [← Finset.card_biUnion]
        · congr 1; ext ⟨i, e⟩; simp
        · intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hij (hp1.2.symm.trans hp2.2)
    have hJcard_eq : Jf.card = J.ncard := by
      rw [← Set.ncard_coe_finset, hJf_coe]
    have hIunion : Finset.univ.biUnion I = E :=
      Finset.eq_of_subset_of_card_le hIunion_sub (by omega)
    exact ⟨I, hJf1, hIdisj, hIunion⟩

end MatroidIntersection

/-! ## Section 4: Bellman–Ford Shortest-Path Potentials -/

section BellmanFord

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper fold giving the minimum of `f u` over `u ∈ s`, initialized at `init`. -/
noncomputable def minFold {β : Type*} (s : Finset β) (init : ℝ) (f : β → ℝ) : ℝ :=
  s.fold min init f

lemma minFold_le_init {β : Type*} (s : Finset β) (init : ℝ) (f : β → ℝ) :
    minFold s init f ≤ init := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minFold]
  | insert a t ha ih =>
      simp only [minFold, Finset.fold_insert ha]
      exact (min_le_right _ _).trans ih

lemma minFold_le_mem {β : Type*} {s : Finset β} (init : ℝ) (f : β → ℝ) {x : β} (hx : x ∈ s) :
    minFold s init f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a t ha ih =>
      simp only [minFold, Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hxt)

lemma exists_eq_minFold {β : Type*} (s : Finset β) (init : ℝ) (f : β → ℝ) :
    minFold s init f = init ∨ ∃ x ∈ s, minFold s init f = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp [minFold])
  | insert a t ha ih =>
      simp only [minFold, Finset.fold_insert ha]
      rcases min_cases (f a) (t.fold min init f) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact Or.inr ⟨a, Finset.mem_insert_self a t, rfl⟩
      · rw [h]
        rcases ih with h0 | ⟨x, hx, hfx⟩
        · exact Or.inl h0
        · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

/-- **Bellman–Ford Potential Theorem**:
On a finite weighted directed graph `(V, adj, cost)`, if every nonempty directed cycle has
nonnegative total cost, then there exists a potential `p : V → ℝ` such that
`p v - p u ≤ cost u v` for every arc `(u, v)`. -/
theorem exists_potential_of_no_neg_cycle (adj : V → V → Prop) [DecidableRel adj]
    (cost : V → V → ℝ)
    (hno_neg : ∀ (m : ℕ) (_hm : 0 < m) (c : Fin m → V),
      (∀ i : Fin m, adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ _hm⟩)) →
      0 ≤ ∑ i : Fin m, cost (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ _hm⟩)) :
    ∃ p : V → ℝ, ∀ u v, adj u v → p v - p u ≤ cost u v := by
  -- Define DP table: dp k v = min cost of a directed walk of length ≤ k ending at v.
  let dp : ℕ → V → ℝ := Nat.rec (fun _ => 0)
    (fun _ prev v => minFold (Finset.univ.filter (fun u => adj u v)) (prev v) (fun u => prev u + cost u v))
  have hdp_step : ∀ k u v, adj u v → dp (k + 1) v ≤ dp k u + cost u v := by
    intro k u v huv
    exact minFold_le_mem (dp k v) (fun u => dp k u + cost u v)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩)
  have hdp_mono : ∀ k v, dp (k + 1) v ≤ dp k v := fun k v =>
    minFold_le_init _ (dp k v) _
  have hdp_mono_le : ∀ {a b : ℕ}, a ≤ b → ∀ v, dp b v ≤ dp a v := by
    intro a b hab
    induction hab with
    | refl => intro _; exact le_rfl
    | step _ ih => intro v; exact (hdp_mono _ v).trans (ih v)
  -- Every walk of length l ending at v has cost ≥ dp l v.
  have hwalk_ge : ∀ (l : ℕ) (w : Fin (l + 1) → V),
      (∀ t : Fin l, adj (w t.castSucc) (w t.succ)) →
      dp l (w ⟨l, Nat.lt_succ_self l⟩) ≤ ∑ t : Fin l, cost (w t.castSucc) (w t.succ) := by
    intro l
    induction l with
    | zero => intro w _; simp [dp]
    | succ m ih =>
        intro w hw
        let w' : Fin (m + 1) → V := fun r => w r.castSucc
        have hw' : ∀ t : Fin m, adj (w' t.castSucc) (w' t.succ) := fun t => hw t.castSucc
        have hih := ih w' hw'
        have hlast := hdp_step m (w ⟨m, by omega⟩) (w ⟨m + 1, by omega⟩) (hw ⟨m, by omega⟩)
        rw [Fin.sum_univ_castSucc]
        have h1 : w' ⟨m, Nat.lt_succ_self m⟩ = w ⟨m, by omega⟩ := rfl
        rw [h1] at hih
        have hsum_eq : ∑ t : Fin m, cost (w t.castSucc.castSucc) (w t.castSucc.succ) =
            ∑ t : Fin m, cost (w' t.castSucc) (w' t.succ) := by
          apply Finset.sum_congr rfl; intro t _; rfl
        have h2 : cost (w (Fin.last m).castSucc) (w (Fin.last m).succ) =
            cost (w ⟨m, by omega⟩) (w ⟨m + 1, by omega⟩) := rfl
        rw [hsum_eq, h2]
        linarith
  -- Conversely, for every k and v, dp k v is achieved by some walk of length l ≤ k ending at v.
  have hdp_achieved : ∀ (k : ℕ) (v : V),
      ∃ l ≤ k, ∃ w : Fin (l + 1) → V,
        w ⟨l, Nat.lt_succ_self l⟩ = v ∧
        (∀ t : Fin l, adj (w t.castSucc) (w t.succ)) ∧
        ∑ t : Fin l, cost (w t.castSucc) (w t.succ) = dp k v := by
    intro k
    induction k with
    | zero =>
        intro v
        exact ⟨0, le_rfl, fun _ => v, rfl, fun t => Fin.elim0 t, by simp [dp]⟩
    | succ m ih =>
        intro v
        rcases exists_eq_minFold (Finset.univ.filter (fun u => adj u v)) (dp m v)
            (fun u => dp m u + cost u v) with hprev | ⟨u, hu, hstep⟩
        · rcases ih v with ⟨l, hlm, w, hwend, hwadj, hwsum⟩
          exact ⟨l, hlm.trans (Nat.le_succ m), w, hwend, hwadj, hwsum.trans hprev.symm⟩
        · have huv : adj u v := (Finset.mem_filter.mp hu).2
          rcases ih u with ⟨l, hlm, w, hwend, hwadj, hwsum⟩
          let w' : Fin (l + 1 + 1) → V := Fin.snoc (α := fun _ => V) w v
          refine ⟨l + 1, Nat.succ_le_succ hlm, w', by simp [w', Fin.snoc], ?_, ?_⟩
          · intro t
            refine Fin.lastCases ?_ ?_ t
            · dsimp only [w']
              rw [show (Fin.last l).succ = Fin.last (l + 1) from rfl, Fin.snoc_castSucc, Fin.snoc_last]
              simpa [Fin.last, hwend] using huv
            · intro r
              dsimp only [w']
              rw [Fin.snoc_castSucc, show r.castSucc.succ = r.succ.castSucc from rfl, Fin.snoc_castSucc]
              exact hwadj r
          · rw [Fin.sum_univ_castSucc]
            have hsum_init : ∑ t : Fin l, cost (w' t.castSucc.castSucc) (w' t.castSucc.succ) =
                ∑ t : Fin l, cost (w t.castSucc) (w t.succ) := by
              apply Finset.sum_congr rfl
              intro t _
              dsimp only [w']
              rw [Fin.snoc_castSucc, show t.castSucc.succ = t.succ.castSucc from rfl, Fin.snoc_castSucc]
            have hlast_eq : cost (w' (Fin.last l).castSucc) (w' (Fin.last l).succ) =
                cost u v := by
              dsimp only [w']
              rw [show (Fin.last l).succ = Fin.last (l + 1) from rfl, Fin.snoc_castSucc, Fin.snoc_last]
              simp [Fin.last, hwend]
            rw [hsum_init, hlast_eq, hwsum, ← hstep]
  -- Any walk of length l > Fintype.card V can be shortened by excising a nonnegative cycle!
  have hshorten : ∀ (l : ℕ) (w : Fin (l + 1) → V),
      (∀ t : Fin l, adj (w t.castSucc) (w t.succ)) →
      ∃ l' ≤ Fintype.card V, ∃ w' : Fin (l' + 1) → V,
        w' ⟨l', Nat.lt_succ_self l'⟩ = w ⟨l, Nat.lt_succ_self l⟩ ∧
        (∀ t : Fin l', adj (w' t.castSucc) (w' t.succ)) ∧
        ∑ t : Fin l', cost (w' t.castSucc) (w' t.succ) ≤ ∑ t : Fin l, cost (w t.castSucc) (w t.succ) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro w hw
      by_cases hle : l ≤ Fintype.card V
      · exact ⟨l, hle, w, rfl, hw, le_rfl⟩
      · -- l + 1 > Fintype.card V, so w repeats a vertex: w a = w b with a < b.
        have hnotinj : ¬ Function.Injective w := by
          intro hinj
          have := Fintype.card_le_of_injective w hinj
          simp at this; omega
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨a, b, hab, hne⟩
        -- Orient so a < b.
        have hex : ∃ a b : Fin (l + 1), a.val < b.val ∧ w a = w b := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact ⟨a, b, hlt, hab⟩
          · exact ⟨b, a, hlt, hab.symm⟩
        rcases hex with ⟨a, b, hlt, hab⟩
        -- The excised piece a..b is a directed cycle of length m = b - a > 0.
        let m := b.val - a.val
        have hm_pos : 0 < m := by omega
        let c : Fin m → V := fun i => w ⟨a.val + i.val, by omega⟩
        have hc_adj : ∀ i : Fin m, adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩) := by
          intro i
          by_cases hi : i.val + 1 < m
          · have hfin : (⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨i.val + 1, hi⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hi)
            rw [hfin]
            convert hw ⟨a.val + i.val, by omega⟩ using 2
            · ext; simp
            · ext; simp [Nat.add_assoc]
          · have hi' : i.val + 1 = m := by omega
            have hfin : (⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ :=
              Fin.ext (by dsimp; rw [hi', Nat.mod_self])
            rw [hfin]
            have heq_end : c ⟨0, hm_pos⟩ = w b := by
              simp only [c, Nat.add_zero]; exact hab
            rw [heq_end]
            have hstep := hw ⟨a.val + i.val, by omega⟩
            have h2 : (⟨a.val + i.val, by omega⟩ : Fin l).succ = b := Fin.ext (by simp; omega)
            rwa [h2] at hstep
        have hcyc_nonneg : 0 ≤ ∑ i : Fin m, cost (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩) :=
          hno_neg m hm_pos c hc_adj
        -- Build shorter walk w1 of length l1 = a + (l - b) < l.
        let l1 := a.val + (l - b.val)
        have hl1_lt : l1 < l := by omega
        let w1 : Fin (l1 + 1) → V := fun r =>
          if hr : r.val ≤ a.val then w ⟨r.val, by omega⟩
          else w ⟨b.val + (r.val - a.val), by omega⟩
        have hw1_end : w1 ⟨l1, Nat.lt_succ_self l1⟩ = w ⟨l, Nat.lt_succ_self l⟩ := by
          by_cases hbL : b.val = l
          · have hl1a : l1 = a.val := by omega
            simp only [w1, dif_pos hl1a.le]
            have : (⟨l1, by omega⟩ : Fin (l + 1)) = a := Fin.ext hl1a
            rw [this, hab]
            congr 1; exact Fin.ext hbL
          · have hcond : ¬ (l1 ≤ a.val) := by omega
            simp only [w1, dif_neg hcond]
            congr 1; exact Fin.ext (by dsimp; omega)
        have hw1_adj : ∀ t : Fin l1, adj (w1 t.castSucc) (w1 t.succ) := by
          intro t
          have htlt : t.val < l1 := t.isLt
          dsimp only [l1] at htlt
          by_cases h1 : t.val < a.val
          · have hcs : t.castSucc.val ≤ a.val := by simp; omega
            have hs : t.succ.val ≤ a.val := by simp; omega
            simp only [w1, dif_pos hcs, dif_pos hs]
            exact hw ⟨t.val, by omega⟩
          · by_cases h2 : t.val = a.val
            · have hcs : t.castSucc.val ≤ a.val := by simp; omega
              have hs : ¬ (t.succ.val ≤ a.val) := by simp; omega
              simp only [w1, dif_pos hcs, dif_neg hs]
              have ha1 : (⟨t.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = a := Fin.ext (by simp [h2])
              rw [ha1, hab]
              convert hw ⟨b.val, by omega⟩ using 2
              · ext; simp
              · ext; simp [h2]
            · have hcs : ¬ (t.castSucc.val ≤ a.val) := by simp; omega
              have hs : ¬ (t.succ.val ≤ a.val) := by simp; omega
              simp only [w1, dif_neg hcs, dif_neg hs]
              convert hw ⟨b.val + (t.val - a.val), by omega⟩ using 2
              · ext; simp
              · ext; simp; omega
        -- Relate the sum of edge costs: sum(w) = sum(w1) + sum(c)!
        have hcost_eq : ∑ t : Fin l, cost (w t.castSucc) (w t.succ) =
            (∑ t : Fin l1, cost (w1 t.castSucc) (w1 t.succ)) +
            (∑ i : Fin m, cost (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩)) := by
          -- Partition Fin l into three ranges: [0, a), [a, b), [b, l).
          let f : ℕ → ℝ := fun r =>
            if hr : r < l then cost (w ⟨r, by omega⟩) (w ⟨r + 1, by omega⟩) else 0
          have hsum_w : ∑ t : Fin l, cost (w t.castSucc) (w t.succ) = ∑ r ∈ Finset.range l, f r := by
            trans ∑ t : Fin l, f t.val
            · apply Finset.sum_congr rfl; intro t _; simp only [f, dif_pos t.isLt]; rfl
            · exact Fin.sum_univ_eq_sum_range f l
          have hsum_c : ∑ i : Fin m, cost (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩) =
              ∑ i ∈ Finset.range m, f (a.val + i) := by
            let gc : ℕ → ℝ := fun i =>
              if hi : i < m then cost (c ⟨i, hi⟩) (c ⟨(i + 1) % m, Nat.mod_lt _ hm_pos⟩) else 0
            trans ∑ i : Fin m, gc i.val
            · apply Finset.sum_congr rfl; intro i _; simp only [gc, dif_pos i.isLt]
            · rw [Fin.sum_univ_eq_sum_range gc m]
              apply Finset.sum_congr rfl
              intro i hi
              have hi' : i < m := Finset.mem_range.mp hi
              simp only [gc, dif_pos hi', f, dif_pos (show a.val + i < l by omega)]
              by_cases hlt' : i + 1 < m
              · have hfin : (⟨(i + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨i + 1, hlt'⟩ :=
                  Fin.ext (Nat.mod_eq_of_lt hlt')
                rw [hfin]; simp [c, Nat.add_assoc]
              · have hi1 : i + 1 = m := by omega
                have hfin : (⟨(i + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ :=
                  Fin.ext (by dsimp; rw [hi1, Nat.mod_self])
                rw [hfin]
                have h0 : c ⟨0, hm_pos⟩ = w ⟨a.val + i + 1, by omega⟩ := by
                  have hc0 : c ⟨0, hm_pos⟩ = w a := by simp [c]
                  rw [hc0, hab]; congr 1; exact Fin.ext (by dsimp; omega)
                rw [h0]
          have hsum_w1 : ∑ t : Fin l1, cost (w1 t.castSucc) (w1 t.succ) =
              (∑ r ∈ Finset.range a.val, f r) + (∑ r ∈ Finset.range (l - b.val), f (b.val + r)) := by
            let gw1 : ℕ → ℝ := fun r =>
              if hr : r < l1 then cost (w1 ⟨r, by omega⟩) (w1 ⟨r + 1, by omega⟩) else 0
            trans ∑ t : Fin l1, gw1 t.val
            · apply Finset.sum_congr rfl; intro t _; simp only [gw1, dif_pos t.isLt]; rfl
            · rw [Fin.sum_univ_eq_sum_range gw1 l1]
              rw [show l1 = a.val + (l - b.val) from rfl, Finset.sum_range_add]
              congr 1
              · apply Finset.sum_congr rfl
                intro r hr
                have hr' : r < a.val := Finset.mem_range.mp hr
                simp only [gw1, dif_pos (show r < l1 by omega), w1, dif_pos hr'.le,
                  dif_pos (show r + 1 ≤ a.val by omega), f, dif_pos (show r < l by omega)]
              · apply Finset.sum_congr rfl
                intro r hr
                have hr' : r < l - b.val := Finset.mem_range.mp hr
                simp only [gw1, dif_pos (show a.val + r < l1 by omega), f, dif_pos (show b.val + r < l by omega)]
                by_cases hr0 : r = 0
                · subst hr0
                  simp only [w1, Nat.add_zero, dif_pos (le_refl a.val),
                    dif_neg (show ¬ (a.val + 1 ≤ a.val) by omega)]
                  have haeq : w ⟨a.val, by omega⟩ = w ⟨b.val, by omega⟩ := hab
                  rw [haeq]
                  congr 2; ext; dsimp; omega
                · simp only [w1, dif_neg (show ¬ (a.val + r ≤ a.val) by omega),
                    dif_neg (show ¬ (a.val + r + 1 ≤ a.val) by omega)]
                  congr 2 <;> (ext; dsimp; omega)
          rw [hsum_w, hsum_w1, hsum_c]
          have hsplit1 : l = b.val + (l - b.val) := by omega
          have hsplit2 : b.val = a.val + m := by omega
          conv_lhs => rw [hsplit1, Finset.sum_range_add]
          conv_lhs => arg 1; rw [hsplit2, Finset.sum_range_add]
          ring
        rcases ih l1 hl1_lt w1 hw1_adj with ⟨l', hl'le, w', hw'end, hw'adj, hw'sum⟩
        refine ⟨l', hl'le, w', hw'end.trans hw1_end, hw'adj, ?_⟩
        linarith
  -- Conclude dp (n + 1) v = dp n v where n = Fintype.card V!
  let n := Fintype.card V
  have hstable : ∀ v : V, dp (n + 1) v = dp n v := by
    intro v
    apply le_antisymm (hdp_mono n v)
    rcases hdp_achieved (n + 1) v with ⟨l, _, w, hwend, hwadj, hwsum⟩
    rcases hshorten l w hwadj with ⟨l', hl'le, w', hw'end, hw'adj, hw'sum⟩
    have h1 := hwalk_ge l' w' hw'adj
    rw [hw'end, hwend] at h1
    have h2 := hdp_mono_le hl'le v
    linarith
  refine ⟨dp n, fun u v huv => ?_⟩
  have h1 := hdp_step n u v huv
  rw [hstable v] at h1
  linarith

end BellmanFord

/-! ## Section 5: Frank's Weight-Splitting Theorem -/

section FrankWeightSplitting

variable {α : Type*}

/-- Cyclic interval indicator helper on `Fin k` (`k ≥ 1`):
`cycMem a b s` means `s` lies in `{a, a + 1, ..., b - 1}` modulo `k` (empty if `a = b`). -/
def cycMem {k : ℕ} (a b s : Fin k) : Prop :=
  (s.val + k - a.val) % k < (b.val + k - a.val) % k

instance {k : ℕ} (a b s : Fin k) : Decidable (cycMem a b s) :=
  inferInstanceAs (Decidable (_ < _))

lemma cycMem_step_diff {k : ℕ} (hk : 0 < k) (a b s : Fin k) :
    ((if cycMem a b s then (1 : ℤ) else 0) -
     (if cycMem a b ⟨(s.val + k - 1) % k, Nat.mod_lt _ hk⟩ then (1 : ℤ) else 0)) =
      (if a = s then 1 else 0) - (if b = s then 1 else 0) := by
  by_cases hab : a = b
  · subst hab
    simp [cycMem]
  · have hstep : ((s.val + k - 1) % k + k - a.val) % k =
        if s = a then k - 1 else (s.val + k - a.val) % k - 1 := by
      have ha : a.val < k := a.isLt
      have hs : s.val < k := s.isLt
      by_cases hsa : s = a
      · subst hsa
        have h1 : (s.val + k - 1) % k = if s.val = 0 then k - 1 else s.val - 1 := by
          by_cases h0 : s.val = 0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show k - 1 < k by omega)]
          · rw [if_neg h0]
            have : s.val + k - 1 = (s.val - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [if_pos rfl, h1]
        split_ifs with h0
        · rw [h0]; simp [Nat.mod_eq_of_lt (show k - 1 < k by omega)]
        · have : s.val - 1 + k - s.val = k - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hsa]
        have hsne : s.val ≠ a.val := fun h => hsa (Fin.ext h)
        -- Both sides equal the mod-k predecessor of (s - a) mod k.
        have h1 : (s.val + k - 1) % k = if s.val = 0 then k - 1 else s.val - 1 := by
          by_cases h0 : s.val = 0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show k - 1 < k by omega)]
          · rw [if_neg h0]
            have : s.val + k - 1 = (s.val - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (s.val + k - a.val) % k = if a.val ≤ s.val then s.val - a.val else s.val + k - a.val := by
          split_ifs with hle
          · have : s.val + k - a.val = (s.val - a.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]
        split_ifs with h0 hle
        · omega
        · have : k - 1 + k - a.val = (k - 1 - a.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · have : s.val - 1 + k - a.val = (s.val - 1 - a.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hba_pos : 0 < (b.val + k - a.val) % k := by
      have ha : a.val < k := a.isLt
      have hb : b.val < k := b.isLt
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      by_cases hle : a.val ≤ b.val
      · have : b.val + k - a.val = (b.val - a.val) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hba_lt : (b.val + k - a.val) % k < k := Nat.mod_lt _ hk
    simp only [cycMem, hstep]
    by_cases hsa : s = a
    · subst hsa
      have hzero : (s.val + k - s.val) % k = 0 := by simp
      have hne_bs : b ≠ s := Ne.symm hab
      simp only [hzero, hba_pos, ↓reduceIte, hne_bs]
      have hnotlt : ¬ (k - 1 < (b.val + k - s.val) % k) := by omega
      simp [hnotlt]
    · have hne_as : a ≠ s := Ne.symm hsa
      simp only [hsa, hne_as, ↓reduceIte]
      have hsa_pos : 0 < (s.val + k - a.val) % k := by
        have ha : a.val < k := a.isLt
        have hs : s.val < k := s.isLt
        have hne : s.val ≠ a.val := fun h => hsa (Fin.ext h)
        by_cases hle : a.val ≤ s.val
        · have : s.val + k - a.val = (s.val - a.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hsb : b = s
      · subst hsb
        have hlt1 : (b.val + k - a.val) % k - 1 < (b.val + k - a.val) % k := by omega
        simp [hlt1]
      · have hneq_mod : (s.val + k - a.val) % k ≠ (b.val + k - a.val) % k := by
          intro hEq
          have ha : a.val < k := a.isLt
          have hs : s.val < k := s.isLt
          have hb : b.val < k := b.isLt
          have hs' : (s.val + k - a.val) % k = if a.val ≤ s.val then s.val - a.val else s.val + k - a.val := by
            split_ifs with hle
            · have : s.val + k - a.val = (s.val - a.val) + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · exact Nat.mod_eq_of_lt (by omega)
          have hb' : (b.val + k - a.val) % k = if a.val ≤ b.val then b.val - a.val else b.val + k - a.val := by
            split_ifs with hle
            · have : b.val + k - a.val = (b.val - a.val) + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [hs', hb'] at hEq
          split_ifs at hEq <;> exact hsb (Fin.ext (by omega))
        simp only [hsb, ↓reduceIte]
        by_cases hlt : (s.val + k - a.val) % k < (b.val + k - a.val) % k
        · have hlt1 : (s.val + k - a.val) % k - 1 < (b.val + k - a.val) % k := by omega
          simp [hlt, hlt1]
        · have hnotlt1 : ¬ ((s.val + k - a.val) % k - 1 < (b.val + k - a.val) % k) := by omega
          simp [hlt, hnotlt1]

/-- Split a sum over `range (2 * n)` into even and odd indices. -/
lemma sum_range_two_mul (f : ℕ → ℝ) :
    ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n), f i = ∑ q ∈ Finset.range n, (f (2 * q) + f (2 * q + 1))
  | 0 => by simp
  | n + 1 => by
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, sum_range_two_mul f n,
        Finset.sum_range_succ]
      ring

/-- **Frank's Weight-Splitting Theorem**:
Let `M₁, M₂` be finite matroids on a common ground set `E`, `w : α → ℝ`, and `B*` a common
basis maximizing `∑ e ∈ B*, w e` among all common bases of `M₁` and `M₂`.
Then there exist `w₁, w₂ : α → ℝ` with `w = w₁ + w₂` such that `B*` is locally optimal
for `M₁` under `w₁` and for `M₂` under `w₂`:
- `∀ x ∈ B*, ∀ y ∈ E \ B*, M₁.IsBase (insert y (B* \ {x})) → w₁ y ≤ w₁ x`
- `∀ x ∈ B*, ∀ y ∈ E \ B*, M₂.IsBase (insert y (B* \ {x})) → w₂ y ≤ w₂ x`. -/
theorem frank_weight_splitting [DecidableEq α] (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hE : M₁.E = M₂.E) (w : α → ℝ)
    (B : Finset α) (hB1 : M₁.IsBase (B : Set α)) (hB2 : M₂.IsBase (B : Set α))
    (hmax : ∀ B' : Finset α, M₁.IsBase (B' : Set α) → M₂.IsBase (B' : Set α) →
      ∑ e ∈ B', w e ≤ ∑ e ∈ B, w e) :
    ∃ w₁ w₂ : α → ℝ,
      (∀ e, w e = w₁ e + w₂ e) ∧
      (∀ x ∈ B, ∀ y ∈ M₁.E, y ∉ B → M₁.IsBase (insert y ((B : Set α) \ {x})) → w₁ y ≤ w₁ x) ∧
      (∀ x ∈ B, ∀ y ∈ M₁.E, y ∉ B → M₂.IsBase (insert y ((B : Set α) \ {x})) → w₂ y ≤ w₂ x) := by
  classical
  let Efin : Finset α := M₁.ground_finite.toFinset
  have hEfin : (Efin : Set α) = M₁.E := M₁.ground_finite.coe_toFinset
  -- Vertex type V = {e // e ∈ Efin}.
  let V := {e : α // e ∈ Efin}
  let adj1 : V → V → Prop := fun u v =>
    u.1 ∈ B ∧ v.1 ∉ B ∧ M₁.IsBase (insert v.1 ((B : Set α) \ {u.1}))
  let adj2 : V → V → Prop := fun u v =>
    u.1 ∉ B ∧ v.1 ∈ B ∧ M₂.IsBase (insert u.1 ((B : Set α) \ {v.1}))
  let adj : V → V → Prop := fun u v => adj1 u v ∨ adj2 u v
  let cost : V → V → ℝ := fun u v => if u.1 ∈ B then 0 else w v.1 - w u.1
  -- Show no negative directed cycle exists in (V, adj, cost).
  have hno_neg : ∀ (m : ℕ) (hm : 0 < m) (c : Fin m → V),
      (∀ i : Fin m, adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)) →
      0 ≤ ∑ i : Fin m, cost (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) := by
    by_contra hex_neg
    push Not at hex_neg
    -- Choose a negative directed cycle of MINIMUM length m.
    have hex_m : ∃ m : ℕ, ∃ hm : 0 < m, ∃ c : Fin m → V,
        (∀ i : Fin m, adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)) ∧
        ∑ i : Fin m, cost (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) < 0 := by
      rcases hex_neg with ⟨m, hm, c, hc, hlt⟩
      exact ⟨m, hm, c, hc, hlt⟩
    let Mlen := Nat.find hex_m
    have hMspec := Nat.find_spec hex_m
    rcases hMspec with ⟨hMpos, c, hcadj, hcneg⟩
    -- 1. All vertices of c are distinct (otherwise splitting gives two shorter cycles, one negative).
    have hc_inj : Function.Injective c := by
      have hord : ∀ a b : Fin Mlen, a.val < b.val → c a ≠ c b := by
        intro a b hlt hab
        let m1 := b.val - a.val
        let m2 := Mlen - m1
        have hm1_pos : 0 < m1 := by omega
        have hm2_pos : 0 < m2 := by have := b.isLt; omega
        have hm1_lt : m1 < Mlen := by have := b.isLt; omega
        have hm2_lt : m2 < Mlen := by omega
        let c1 : Fin m1 → V := fun i => c ⟨a.val + i.val, by have := b.isLt; omega⟩
        let c2 : Fin m2 → V := fun i => c ⟨(b.val + i.val) % Mlen, Nat.mod_lt _ hMpos⟩
        have hc1_adj : ∀ i : Fin m1, adj (c1 i) (c1 ⟨(i.val + 1) % m1, Nat.mod_lt _ hm1_pos⟩) := by
          intro i
          by_cases hi : i.val + 1 < m1
          · have hfin : (⟨(i.val + 1) % m1, Nat.mod_lt _ hm1_pos⟩ : Fin m1) = ⟨i.val + 1, hi⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hi)
            rw [hfin]
            have h := hcadj ⟨a.val + i.val, by have := b.isLt; omega⟩
            have hfin2 : (⟨(a.val + i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) =
                ⟨a.val + (i.val + 1), by have := b.isLt; omega⟩ :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]; omega)
            rw [hfin2] at h
            exact h
          · have hi1 : i.val + 1 = m1 := by omega
            have hfin : (⟨(i.val + 1) % m1, Nat.mod_lt _ hm1_pos⟩ : Fin m1) = ⟨0, hm1_pos⟩ :=
              Fin.ext (by dsimp; rw [hi1, Nat.mod_self])
            rw [hfin]
            have h := hcadj ⟨a.val + i.val, by have := b.isLt; omega⟩
            have hfin2 : (⟨(a.val + i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = b :=
              Fin.ext (by dsimp; rw [show a.val + i.val + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt])
            rw [hfin2] at h
            have h0 : c1 ⟨0, hm1_pos⟩ = c b := by simpa [c1] using hab
            rwa [h0]
        have hc2_adj : ∀ i : Fin m2, adj (c2 i) (c2 ⟨(i.val + 1) % m2, Nat.mod_lt _ hm2_pos⟩) := by
          intro i
          by_cases hi : i.val + 1 < m2
          · have hfin : (⟨(i.val + 1) % m2, Nat.mod_lt _ hm2_pos⟩ : Fin m2) = ⟨i.val + 1, hi⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hi)
            rw [hfin]
            have h := hcadj ⟨(b.val + i.val) % Mlen, Nat.mod_lt _ hMpos⟩
            have hfin2 : (⟨((b.val + i.val) % Mlen + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) =
                ⟨(b.val + (i.val + 1)) % Mlen, Nat.mod_lt _ hMpos⟩ :=
              Fin.ext (by dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
            rw [hfin2] at h
            exact h
          · have hi1 : i.val + 1 = m2 := by omega
            have hfin : (⟨(i.val + 1) % m2, Nat.mod_lt _ hm2_pos⟩ : Fin m2) = ⟨0, hm2_pos⟩ :=
              Fin.ext (by dsimp; rw [hi1, Nat.mod_self])
            rw [hfin]
            have h := hcadj ⟨(b.val + i.val) % Mlen, Nat.mod_lt _ hMpos⟩
            have hfin2 : (⟨((b.val + i.val) % Mlen + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = a :=
              Fin.ext (by
                dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : b.val + i.val + 1 = a.val + Mlen := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
            rw [hfin2] at h
            have h0 : c2 ⟨0, hm2_pos⟩ = c a := by
              have hfin3 : (⟨(b.val + 0) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = b :=
                Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
              simp only [c2, hfin3]
              exact hab.symm
            rwa [h0]
        -- Neither c1 nor c2 can be negative by minimality of Mlen!
        have hc1_nn : 0 ≤ ∑ i : Fin m1, cost (c1 i) (c1 ⟨(i.val + 1) % m1, Nat.mod_lt _ hm1_pos⟩) := by
          by_contra hneg; push Not at hneg
          exact Nat.find_min hex_m hm1_lt ⟨hm1_pos, c1, hc1_adj, hneg⟩
        have hc2_nn : 0 ≤ ∑ i : Fin m2, cost (c2 i) (c2 ⟨(i.val + 1) % m2, Nat.mod_lt _ hm2_pos⟩) := by
          by_contra hneg; push Not at hneg
          exact Nat.find_min hex_m hm2_lt ⟨hm2_pos, c2, hc2_adj, hneg⟩
        -- Sum of c1 and c2 equals sum of c!
        have hsum_split :
            (∑ i : Fin m1, cost (c1 i) (c1 ⟨(i.val + 1) % m1, Nat.mod_lt _ hm1_pos⟩)) +
            (∑ i : Fin m2, cost (c2 i) (c2 ⟨(i.val + 1) % m2, Nat.mod_lt _ hm2_pos⟩)) =
            ∑ i : Fin Mlen, cost (c i) (c ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) := by
          let g : ℕ → ℝ := fun r =>
            cost (c ⟨r % Mlen, Nat.mod_lt _ hMpos⟩) (c ⟨(r + 1) % Mlen, Nat.mod_lt _ hMpos⟩)
          have h1 : ∑ i : Fin m1, cost (c1 i) (c1 ⟨(i.val + 1) % m1, Nat.mod_lt _ hm1_pos⟩) =
              ∑ i ∈ Finset.range m1, g (a.val + i) := by
            let f1 : ℕ → ℝ := fun i =>
              if hi : i < m1 then cost (c1 ⟨i, hi⟩) (c1 ⟨(i + 1) % m1, Nat.mod_lt _ hm1_pos⟩) else 0
            trans ∑ i : Fin m1, f1 i.val
            · apply Finset.sum_congr rfl; intro i _; simp [f1, i.isLt]
            · rw [Fin.sum_univ_eq_sum_range f1 m1]
              apply Finset.sum_congr rfl
              intro i hi
              have hi' : i < m1 := Finset.mem_range.mp hi
              have hltM : a.val + i < Mlen := by have := b.isLt; omega
              simp only [f1, dif_pos hi', g, c1]
              have hfinA : (⟨(a.val + i) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = ⟨a.val + i, hltM⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hltM)
              rw [hfinA]
              congr 1
              by_cases hlt' : i + 1 < m1
              · congr 1; apply Fin.ext; dsimp
                rw [Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt (by have := b.isLt; omega)]; omega
              · have hi1 : i + 1 = m1 := by omega
                have hfin1 : (⟨a.val + (i + 1) % m1, by have := b.isLt; have := Nat.mod_lt (i + 1) hm1_pos; omega⟩ : Fin Mlen) = a :=
                  Fin.ext (by dsimp; rw [hi1, Nat.mod_self, Nat.add_zero])
                have hfin2 : (⟨(a.val + i + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = b :=
                  Fin.ext (by dsimp; rw [show a.val + i + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt])
                rw [hfin1, hfin2]; exact hab
          have h2 : ∑ i : Fin m2, cost (c2 i) (c2 ⟨(i.val + 1) % m2, Nat.mod_lt _ hm2_pos⟩) =
              ∑ i ∈ Finset.range m2, g (b.val + i) := by
            let f2 : ℕ → ℝ := fun i =>
              if hi : i < m2 then cost (c2 ⟨i, hi⟩) (c2 ⟨(i + 1) % m2, Nat.mod_lt _ hm2_pos⟩) else 0
            trans ∑ i : Fin m2, f2 i.val
            · apply Finset.sum_congr rfl; intro i _; simp [f2, i.isLt]
            · rw [Fin.sum_univ_eq_sum_range f2 m2]
              apply Finset.sum_congr rfl
              intro i hi
              have hi' : i < m2 := Finset.mem_range.mp hi
              simp only [f2, dif_pos hi', g, c2]
              congr 1
              by_cases hlt' : i + 1 < m2
              · congr 1; apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt hlt', Nat.add_assoc]
              · have hi1 : i + 1 = m2 := by omega
                have hfin1 : (⟨(b.val + (i + 1) % m2) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = b :=
                  Fin.ext (by dsimp; rw [hi1, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt b.isLt])
                have hfin2 : (⟨(b.val + i + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = a :=
                  Fin.ext (by
                    dsimp; have : b.val + i + 1 = a.val + Mlen := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
                rw [hfin1, hfin2]; exact hab.symm
          have h3 : ∑ i : Fin Mlen, cost (c i) (c ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) =
              ∑ i ∈ Finset.range Mlen, g (a.val + i) := by
            let sh : Equiv.Perm (Fin Mlen) :=
              { toFun := fun i => ⟨(a.val + i.val) % Mlen, Nat.mod_lt _ hMpos⟩
                invFun := fun i => ⟨(i.val + Mlen - a.val) % Mlen, Nat.mod_lt _ hMpos⟩
                left_inv := fun i => Fin.ext (by
                  dsimp; have ha := a.isLt; have hi := i.isLt
                  by_cases h : a.val + i.val < Mlen
                  · rw [Nat.mod_eq_of_lt h]
                    have h1 : a.val + i.val + Mlen - a.val = i.val + Mlen := by omega
                    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
                  · have hmod : (a.val + i.val) % Mlen = a.val + i.val - Mlen := by
                      have h1 : a.val + i.val = (a.val + i.val - Mlen) + Mlen := by omega
                      have hlt1 : a.val + i.val - Mlen < Mlen := by omega
                      conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
                    rw [hmod]
                    have h2 : a.val + i.val - Mlen + Mlen - a.val = i.val := by omega
                    rw [h2, Nat.mod_eq_of_lt hi])
                right_inv := fun i => Fin.ext (by
                  dsimp; have ha := a.isLt; have hi := i.isLt
                  by_cases h : a.val ≤ i.val
                  · have hmod : (i.val + Mlen - a.val) % Mlen = i.val - a.val := by
                      have h1 : i.val + Mlen - a.val = (i.val - a.val) + Mlen := by omega
                      have hlt1 : i.val - a.val < Mlen := by omega
                      conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
                    rw [hmod, show a.val + (i.val - a.val) = i.val by omega, Nat.mod_eq_of_lt hi]
                  · have hlt1 : i.val + Mlen - a.val < Mlen := by omega
                    rw [Nat.mod_eq_of_lt hlt1]
                    have h2 : a.val + (i.val + Mlen - a.val) = i.val + Mlen := by omega
                    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
            rw [← Equiv.sum_comp sh]
            let f3 : ℕ → ℝ := fun i =>
              if hi : i < Mlen then cost (c (sh ⟨i, hi⟩)) (c ⟨((sh ⟨i, hi⟩).val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) else 0
            trans ∑ i : Fin Mlen, f3 i.val
            · apply Finset.sum_congr rfl; intro i _; simp [f3, i.isLt]
            · rw [Fin.sum_univ_eq_sum_range f3 Mlen]
              apply Finset.sum_congr rfl
              intro i hi
              have hi' : i < Mlen := Finset.mem_range.mp hi
              simp only [f3, dif_pos hi', sh, g]
              congr 1; congr 1; apply Fin.ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, h2, h3]
          have hMsplit : Mlen = m1 + m2 := by omega
          have hrhs : ∑ i ∈ Finset.range Mlen, g (a.val + i) =
              (∑ i ∈ Finset.range m1, g (a.val + i)) +
              (∑ i ∈ Finset.range m2, g (a.val + (m1 + i))) := by
            have hrng : Finset.range Mlen = Finset.range (m1 + m2) := congrArg Finset.range hMsplit
            rw [hrng, Finset.sum_range_add]
          rw [hrhs]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          have : a.val + (m1 + i) = b.val + i := by omega
          rw [this]
        linarith
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hord a b hlt hab
      · exact hord b a hlt hab.symm
    -- 2. Since the graph is bipartite between B and E \ B, Mlen = 2 * k with k ≥ 1.
    -- Rotate c so that c 0 ∈ B.
    have hexB : ∃ i₀ : Fin Mlen, (c i₀).1 ∈ B := by
      rcases hcadj ⟨0, hMpos⟩ with ⟨hB0, _, _⟩ | ⟨_, hB1, _⟩
      · exact ⟨⟨0, hMpos⟩, hB0⟩
      · exact ⟨⟨1 % Mlen, Nat.mod_lt _ hMpos⟩, hB1⟩
    rcases hexB with ⟨i₀, hi₀⟩
    -- Work with shifted cycle c' i = c ((i₀ + i) % Mlen).
    let c' : Fin Mlen → V := fun i => c ⟨(i₀.val + i.val) % Mlen, Nat.mod_lt _ hMpos⟩
    have hc'_adj : ∀ i : Fin Mlen, adj (c' i) (c' ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) := by
      intro i
      have h := hcadj ⟨(i₀.val + i.val) % Mlen, Nat.mod_lt _ hMpos⟩
      have hfin : (⟨((i₀.val + i.val) % Mlen + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) =
          ⟨(i₀.val + (i.val + 1) % Mlen) % Mlen, Nat.mod_lt _ hMpos⟩ := Fin.ext (by
        dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        symm
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
      rw [hfin] at h
      exact h
    have hc'_neg : ∑ i : Fin Mlen, cost (c' i) (c' ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) < 0 := by
      let sh : Equiv.Perm (Fin Mlen) :=
        { toFun := fun i => ⟨(i₀.val + i.val) % Mlen, Nat.mod_lt _ hMpos⟩
          invFun := fun i => ⟨(i.val + Mlen - i₀.val) % Mlen, Nat.mod_lt _ hMpos⟩
          left_inv := fun i => Fin.ext (by
            dsimp; have hi0 := i₀.isLt; have hi := i.isLt
            by_cases h : i₀.val + i.val < Mlen
            · rw [Nat.mod_eq_of_lt h]
              have h1 : i₀.val + i.val + Mlen - i₀.val = i.val + Mlen := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hmod : (i₀.val + i.val) % Mlen = i₀.val + i.val - Mlen := by
                have h1 : i₀.val + i.val = (i₀.val + i.val - Mlen) + Mlen := by omega
                have hlt1 : i₀.val + i.val - Mlen < Mlen := by omega
                conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
              rw [hmod]
              have h2 : i₀.val + i.val - Mlen + Mlen - i₀.val = i.val := by omega
              rw [h2, Nat.mod_eq_of_lt hi])
          right_inv := fun i => Fin.ext (by
            dsimp; have hi0 := i₀.isLt; have hi := i.isLt
            by_cases h : i₀.val ≤ i.val
            · have hmod : (i.val + Mlen - i₀.val) % Mlen = i.val - i₀.val := by
                have h1 : i.val + Mlen - i₀.val = (i.val - i₀.val) + Mlen := by omega
                have hlt1 : i.val - i₀.val < Mlen := by omega
                conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
              rw [hmod, show i₀.val + (i.val - i₀.val) = i.val by omega, Nat.mod_eq_of_lt hi]
            · have hlt1 : i.val + Mlen - i₀.val < Mlen := by omega
              rw [Nat.mod_eq_of_lt hlt1]
              have h2 : i₀.val + (i.val + Mlen - i₀.val) = i.val + Mlen := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
      have hEq : ∑ i : Fin Mlen, cost (c' i) (c' ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) =
          ∑ i : Fin Mlen, cost (c (sh i)) (c ⟨((sh i).val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) := by
        apply Finset.sum_congr rfl
        intro i _
        have hfin : (⟨(i₀.val + (i.val + 1) % Mlen) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) =
            ⟨((sh i).val + 1) % Mlen, Nat.mod_lt _ hMpos⟩ := Fin.ext (by
          dsimp [sh]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          symm
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        dsimp only [c']
        rw [hfin]
        rfl
      rw [hEq, Equiv.sum_comp sh (fun i : Fin Mlen => cost (c i) (c ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩))]
      exact hcneg
    have hc'_inj : Function.Injective c' := by
      intro i j hij
      have h := congrArg Fin.val (hc_inj hij)
      dsimp at h
      have hi0 := i₀.isLt; have hi := i.isLt; have hj := j.isLt
      have hmod : ∀ x < Mlen, (i₀.val + x) % Mlen = if i₀.val + x < Mlen then i₀.val + x else i₀.val + x - Mlen := by
        intro x hx
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have h1 : i₀.val + x = (i₀.val + x - Mlen) + Mlen := by omega
          have hlt1 : i₀.val + x - Mlen < Mlen := by omega
          conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
      rw [hmod i.val hi, hmod j.val hj] at h
      split_ifs at h <;> exact Fin.ext (by omega)
    have hc'0 : (c' ⟨0, hMpos⟩).1 ∈ B := by
      have hfin : (⟨(i₀.val + 0) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = i₀ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
      simpa only [c', hfin] using hi₀
    have hpar : ∀ t : Fin Mlen,
        (t.val % 2 = 0 → (c' t).1 ∈ B) ∧ (t.val % 2 = 1 → (c' t).1 ∉ B) := by
      intro ⟨t, ht⟩
      induction t with
      | zero => exact ⟨fun _ => hc'0, fun h => by simp at h⟩
      | succ r ih =>
          have ih' := ih (by omega)
          have hstep := hc'_adj ⟨r, by omega⟩
          have hfin : (⟨(r + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = ⟨r + 1, ht⟩ :=
            Fin.ext (Nat.mod_eq_of_lt ht)
          rw [hfin] at hstep
          rcases hstep with ⟨huB, hvB, _⟩ | ⟨huB, hvB, _⟩
          · have hr0 : r % 2 = 0 := by
              by_contra h1; exact ih'.2 (by dsimp; omega) huB
            exact ⟨fun h => by simp at h; omega, fun _ => hvB⟩
          · have hr1 : r % 2 = 1 := by
              by_contra h0; exact huB (ih'.1 (by dsimp; omega))
            exact ⟨fun _ => hvB, fun h => by simp at h; omega⟩
    have hM_even : Mlen % 2 = 0 := by
      have hstep := hc'_adj ⟨Mlen - 1, by omega⟩
      have hfin : (⟨(Mlen - 1 + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = ⟨0, hMpos⟩ :=
        Fin.ext (by dsimp; rw [show Mlen - 1 + 1 = Mlen by omega, Nat.mod_self])
      rw [hfin] at hstep
      rcases hstep with ⟨_, hvB, _⟩ | ⟨huB, _, _⟩
      · exact absurd hc'0 hvB
      · by_contra hodd
        have hlast0 : (Mlen - 1) % 2 = 0 := by omega
        exact huB ((hpar ⟨Mlen - 1, by omega⟩).1 hlast0)
    let k := Mlen / 2
    have hk_pos : 0 < k := by omega
    have hM_eq : Mlen = 2 * k := by omega
    let x : Fin k → V := fun i => c' ⟨2 * i.val, by omega⟩
    let y : Fin k → V := fun i => c' ⟨2 * i.val + 1, by omega⟩
    have hxB : ∀ i : Fin k, (x i).1 ∈ B := fun i => (hpar ⟨2 * i.val, by omega⟩).1 (by simp)
    have hyB : ∀ i : Fin k, (y i).1 ∉ B := fun i => (hpar ⟨2 * i.val + 1, by omega⟩).2 (by simp)
    have hx_inj : Function.Injective (fun i => (x i).1) := fun i j h => by
      have := congrArg Fin.val (hc'_inj (Subtype.ext h)); dsimp at this; exact Fin.ext (by omega)
    have hy_inj : Function.Injective (fun i => (y i).1) := fun i j h => by
      have := congrArg Fin.val (hc'_inj (Subtype.ext h)); dsimp at this; exact Fin.ext (by omega)
    have hadj1_diag : ∀ i : Fin k, adj1 (x i) (y i) := by
      intro i
      have h := hc'_adj ⟨2 * i.val, by omega⟩
      have hfin : (⟨(2 * i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) = ⟨2 * i.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hfin] at h
      rcases h with h1 | ⟨huB, _, _⟩
      · exact h1
      · exact absurd (hxB i) huB
    have hadj2_diag : ∀ i : Fin k, adj2 (y i) (x ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
      intro i
      have h := hc'_adj ⟨2 * i.val + 1, by omega⟩
      have hfin : (⟨(2 * i.val + 1 + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) =
          ⟨2 * ((i.val + 1) % k), by have := Nat.mod_lt (i.val + 1) hk_pos; omega⟩ := Fin.ext (by
        dsimp
        by_cases hi : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]; omega
        · have hi1 : i.val + 1 = k := by omega
          rw [hi1, Nat.mod_self, show 2 * i.val + 1 + 1 = Mlen by omega, Nat.mod_self])
      rw [hfin] at h
      rcases h with ⟨huB, _, _⟩ | h2
      · exact absurd huB (hyB i)
      · exact h2
    -- Total cost of c' equals ∑_r w2(r) = ∑_r (w (x (r+1)) - w (y r)) = ∑ w(x) - ∑ w(y) < 0.
    let w2 : Fin k → ℝ := fun r => w (x ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩).1 - w (y r).1
    have hcost_c' : ∑ r : Fin k, w2 r < 0 := by
      have hEq : ∑ i : Fin Mlen, cost (c' i) (c' ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) =
          ∑ r : Fin k, w2 r := by
        let g : ℕ → ℝ := fun t =>
          if ht : t < Mlen then cost (c' ⟨t, ht⟩) (c' ⟨(t + 1) % Mlen, Nat.mod_lt _ hMpos⟩) else 0
        let fw2 : ℕ → ℝ := fun r => if hr : r < k then w2 ⟨r, hr⟩ else 0
        have hLHS : ∑ i : Fin Mlen, cost (c' i) (c' ⟨(i.val + 1) % Mlen, Nat.mod_lt _ hMpos⟩) =
            ∑ t ∈ Finset.range Mlen, g t := by
          trans ∑ i : Fin Mlen, g i.val
          · apply Finset.sum_congr rfl; intro i _; simp [g, i.isLt]
          · exact Fin.sum_univ_eq_sum_range g Mlen
        have hRHS : ∑ r : Fin k, w2 r = ∑ r ∈ Finset.range k, fw2 r := by
          trans ∑ r : Fin k, fw2 r.val
          · apply Finset.sum_congr rfl; intro r _; simp [fw2, r.isLt]
          · exact Fin.sum_univ_eq_sum_range fw2 k
        rw [hLHS, hRHS, hM_eq, sum_range_two_mul]
        apply Finset.sum_congr rfl
        intro r hr
        have hr' : r < k := Finset.mem_range.mp hr
        simp only [g, fw2, dif_pos (show 2 * r < Mlen by omega),
          dif_pos (show 2 * r + 1 < Mlen by omega), dif_pos hr']
        have h0 : cost (c' ⟨2 * r, by omega⟩) (c' ⟨(2 * r + 1) % Mlen, Nat.mod_lt _ hMpos⟩) = 0 := by
          simp only [cost, ite_eq_left_iff]; intro h; exact absurd (hxB ⟨r, hr'⟩) h
        have h1 : cost (c' ⟨2 * r + 1, by omega⟩) (c' ⟨(2 * r + 1 + 1) % Mlen, Nat.mod_lt _ hMpos⟩) = w2 ⟨r, hr'⟩ := by
          have hfin : (⟨(2 * r + 1 + 1) % Mlen, Nat.mod_lt _ hMpos⟩ : Fin Mlen) =
              ⟨2 * ((r + 1) % k), by have := Nat.mod_lt (r + 1) hk_pos; omega⟩ := Fin.ext (by
            dsimp
            by_cases hlt : r + 1 < k
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
            · have hr1 : r + 1 = k := by omega
              rw [hr1, Nat.mod_self, show 2 * r + 1 + 1 = Mlen by omega, Nat.mod_self])
          rw [hfin]
          simp only [cost, ite_eq_right_iff, w2, x, y]
          intro h; exact absurd h (hyB ⟨r, hr'⟩)
        rw [h0, zero_add, h1]
      linarith
    -- Helper: for any nonempty proper cyclic interval a..b (a ≠ b), the shortcut cycle
    -- starting with a type-1 arc x b → y a has length < Mlen, hence nonnegative cost ∑_{r ∈ [a,b)} w2 r ≥ 0.
    have hshort1_nn : ∀ a b : Fin k, a ≠ b → adj1 (x b) (y a) →
        0 ≤ ∑ r : Fin k, if cycMem a b r then w2 r else 0 := by
      intro a b hab hadj_ba
      let d := (b.val + k - a.val) % k
      have hd_pos : 0 < d := by
        dsimp only [d]
        have ha := a.isLt; have hb := b.isLt; have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        by_cases hle : a.val ≤ b.val
        · have : b.val + k - a.val = (b.val - a.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hd_lt : d < k := Nat.mod_lt _ hk_pos
      -- Build cycle of length 2*d < 2*k = Mlen: x b, y a, x(a+1), y(a+1), ..., x(b-1), y(b-1).
      let len := 2 * d
      have hlen_pos : 0 < len := by omega
      have hlen_lt : len < Mlen := by omega
      let sc : Fin len → V := fun t =>
        if t.val = 0 then x b
        else if t.val % 2 = 1 then y ⟨(a.val + t.val / 2) % k, Nat.mod_lt _ hk_pos⟩
        else x ⟨(a.val + t.val / 2) % k, Nat.mod_lt _ hk_pos⟩
      have hsc_adj : ∀ t : Fin len, adj (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) := by
        intro t
        by_cases ht0 : t.val = 0
        · have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [ht0, Nat.mod_eq_of_lt (show 1 < len by omega)])
          rw [hnext]
          have hsc0 : sc t = x b := by simp only [sc, ht0, ↓reduceIte]
          have hsc1 : sc ⟨1, by omega⟩ = y a := by
            simp only [sc, Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) % 2 = 1 by omega]
            congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt a.isLt])
          rw [hsc0, hsc1]
          exact Or.inl hadj_ba
        · by_cases hodd : t.val % 2 = 1
          · let q := t.val / 2
            have hq_lt : q < d := by omega
            have hsc_t : sc t = y ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, ht0, hodd, ↓reduceIte, q]
            rw [hsc_t]
            by_cases hqd : q + 1 < d
            · have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨2 * (q + 1), by omega⟩ :=
                Fin.ext (by dsimp; rw [show t.val + 1 = 2 * (q + 1) by omega, Nat.mod_eq_of_lt (by omega)])
              rw [hnext]
              have hsc_n : sc ⟨2 * (q + 1), by omega⟩ = x ⟨(a.val + (q + 1)) % k, Nat.mod_lt _ hk_pos⟩ := by
                simp only [sc, show 2 * (q + 1) ≠ 0 by omega, show (2 * (q + 1)) % 2 ≠ 1 by omega,
                  ↓reduceIte, show 2 * (q + 1) / 2 = q + 1 by omega]
              rw [hsc_n]
              have hstep := hadj2_diag ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩
              have hfin : (⟨((a.val + q) % k + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                  ⟨(a.val + (q + 1)) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by
                dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
              rw [hfin] at hstep
              exact Or.inr hstep
            · have hqd_eq : q + 1 = d := by omega
              have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨0, hlen_pos⟩ :=
                Fin.ext (by dsimp; rw [show t.val + 1 = len by omega, Nat.mod_self])
              rw [hnext]
              have hsc_n : sc ⟨0, hlen_pos⟩ = x b := by simp only [sc, ↓reduceIte]
              rw [hsc_n]
              have hstep := hadj2_diag ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩
              have hfin : (⟨((a.val + q) % k + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = b := Fin.ext (by
                dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hqd_eq]
                have ha := a.isLt; have hb := b.isLt
                by_cases hle : a.val ≤ b.val
                · have hd_eq : d = b.val - a.val := by
                    dsimp only [d]; have : b.val + k - a.val = (b.val - a.val) + k := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hd_eq, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
                · have hd_eq : d = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
                  rw [hd_eq, show a.val + (b.val + k - a.val) = b.val + k by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hb])
              rw [hfin] at hstep
              exact Or.inr hstep
          · let q := t.val / 2
            have hq_lt : q < d := by omega
            have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨2 * q + 1, by omega⟩ :=
              Fin.ext (by dsimp; rw [show t.val + 1 = 2 * q + 1 by omega, Nat.mod_eq_of_lt (by omega)])
            rw [hnext]
            have hsc_t : sc t = x ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, ht0, hodd, ↓reduceIte, q]
            have hsc_n : sc ⟨2 * q + 1, by omega⟩ = y ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, show 2 * q + 1 ≠ 0 by omega, show (2 * q + 1) % 2 = 1 by omega,
                ↓reduceIte, show (2 * q + 1) / 2 = q by omega]
            rw [hsc_t, hsc_n]
            exact Or.inl (hadj1_diag ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩)
      have hsc_nn : 0 ≤ ∑ t : Fin len, cost (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) := by
        by_contra hneg; push Not at hneg
        exact Nat.find_min hex_m hlen_lt ⟨hlen_pos, sc, hsc_adj, hneg⟩
      -- Evaluate the sum of sc: equals ∑_{q < d} w2((a + q) % k) = ∑_{r : cycMem a b r} w2 r!
      have hsc_sum : ∑ t : Fin len, cost (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) =
          ∑ r : Fin k, if cycMem a b r then w2 r else 0 := by
        let g : ℕ → ℝ := fun t =>
          if ht : t < len then cost (sc ⟨t, ht⟩) (sc ⟨(t + 1) % len, Nat.mod_lt _ hlen_pos⟩) else 0
        have hLHS : ∑ t : Fin len, cost (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) =
            ∑ t ∈ Finset.range len, g t := by
          trans ∑ t : Fin len, g t.val
          · apply Finset.sum_congr rfl; intro t _; simp [g, t.isLt]
          · exact Fin.sum_univ_eq_sum_range g len
        rw [hLHS, show len = 2 * d from rfl, sum_range_two_mul]
        have hstep_eval : ∑ q ∈ Finset.range d, (g (2 * q) + g (2 * q + 1)) =
            ∑ q ∈ Finset.range d, w2 ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
          apply Finset.sum_congr rfl
          intro q hq
          have hq' : q < d := Finset.mem_range.mp hq
          have h0 : g (2 * q) = 0 := by
            simp only [g, dif_pos (show 2 * q < len by omega), cost, sc]
            by_cases hq0 : q = 0
            · subst hq0; simp [hxB b]
            · simp [show 2 * q ≠ 0 by omega, show (2 * q) % 2 ≠ 1 by omega, hxB]
          have h1 : g (2 * q + 1) = w2 ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
            simp only [g, dif_pos (show 2 * q + 1 < len by omega), cost, w2]
            have hsc_l : sc ⟨2 * q + 1, by omega⟩ = y ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, show 2 * q + 1 ≠ 0 by omega, show (2 * q + 1) % 2 = 1 by omega,
                ↓reduceIte, show (2 * q + 1) / 2 = q by omega]
            rw [hsc_l]
            have hnotB : (y ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩).1 ∉ B := hyB _
            simp only [hnotB, ↓reduceIte]
            congr 1; congr 1
            by_cases hqd : q + 1 < d
            · have hnext : (⟨(2 * q + 1 + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨2 * (q + 1), by omega⟩ :=
                Fin.ext (by dsimp; rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, Nat.mod_eq_of_lt (by omega)])
              rw [hnext]
              simp only [sc, show 2 * (q + 1) ≠ 0 by omega, show (2 * (q + 1)) % 2 ≠ 1 by omega,
                ↓reduceIte, show 2 * (q + 1) / 2 = q + 1 by omega]
              congr 1; congr 1; apply Fin.ext; dsimp
              rw [← Nat.add_assoc]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            · have hqd_eq : q + 1 = d := by omega
              have hnext : (⟨(2 * q + 1 + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨0, hlen_pos⟩ :=
                Fin.ext (by dsimp; rw [show 2 * q + 1 + 1 = len by omega, Nat.mod_self])
              rw [hnext]
              simp only [sc, ↓reduceIte]
              congr 1; congr 1; apply Fin.ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hqd_eq]
              have ha := a.isLt; have hb := b.isLt
              by_cases hle : a.val ≤ b.val
              · have hd_eq : d = b.val - a.val := by
                  dsimp only [d]; have : b.val + k - a.val = (b.val - a.val) + k := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hd_eq, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
              · have hd_eq : d = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
                rw [hd_eq, show a.val + (b.val + k - a.val) = b.val + k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          rw [h0, zero_add, h1]
        rw [hstep_eval]
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun q => ⟨(a.val + q) % k, Nat.mod_lt _ hk_pos⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro q hq
          have hq' : q < d := Finset.mem_range.mp hq
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [cycMem]
          have hmod : ((a.val + q) % k + k - a.val) % k = q := by
            have ha := a.isLt
            by_cases hlt : a.val + q < k
            · rw [Nat.mod_eq_of_lt hlt]
              have : a.val + q + k - a.val = q + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hm : (a.val + q) % k = a.val + q - k := by
                have h1 : a.val + q = (a.val + q - k) + k := by omega
                have hlt1 : a.val + q - k < k := by omega
                conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
              rw [hm]
              have : a.val + q - k + k - a.val = q := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; exact hq'
        · intro q1 hq1 q2 hq2 heq
          have h1 : q1 < d := Finset.mem_range.mp hq1
          have h2 : q2 < d := Finset.mem_range.mp hq2
          have hval := congrArg Fin.val heq
          dsimp at hval
          have ha := a.isLt
          have hmod : ∀ q < d, (a.val + q) % k = if a.val + q < k then a.val + q else a.val + q - k := by
            intro q hq
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have h1 : a.val + q = (a.val + q - k) + k := by omega
              have hlt1 : a.val + q - k < k := by omega
              conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
          rw [hmod q1 h1, hmod q2 h2] at hval
          split_ifs at hval <;> omega
        · intro r hr
          have hr' : (r.val + k - a.val) % k < d := by
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
            simpa [cycMem, d] using this
          let q := (r.val + k - a.val) % k
          refine ⟨q, Finset.mem_coe.mpr (Finset.mem_range.mpr hr'), Fin.ext ?_⟩
          dsimp
          have ha := a.isLt; have hr_lt := r.isLt
          by_cases hle : a.val ≤ r.val
          · have hq_eq : q = r.val - a.val := by
              dsimp only [q]
              have h1 : r.val + k - a.val = (r.val - a.val) + k := by omega
              have hlt1 : r.val - a.val < k := by omega
              conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
            rw [hq_eq, show a.val + (r.val - a.val) = r.val by omega, Nat.mod_eq_of_lt hr_lt]
          · have hq_eq : q = r.val + k - a.val := Nat.mod_eq_of_lt (by omega)
            rw [hq_eq, show a.val + (r.val + k - a.val) = r.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
      linarith
    -- Helper 2: for any r, b with b ≠ (r + 1) % k and adj2 (y r) (x b), the shortcut cycle
    -- starting with y r → x b has length < Mlen, hence nonnegative cost
    -- (w (x b) - w (y r)) + ∑_{s : cycMem b r s} w2 s ≥ 0.
    have hshort2_nn : ∀ r b : Fin k, b.val ≠ (r.val + 1) % k → adj2 (y r) (x b) →
        0 ≤ (w (x b).1 - w (y r).1) + ∑ s : Fin k, if cycMem b r s then w2 s else 0 := by
      intro r b hne hadj_rb
      let d := (r.val + k - b.val) % k
      have hd_lt : d < k - 1 := by
        have hr := r.isLt; have hb := b.isLt
        have hd_eq : d = if b.val ≤ r.val then r.val - b.val else r.val + k - b.val := by
          dsimp only [d]
          split_ifs with hle
          · have : r.val + k - b.val = (r.val - b.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        have hr1 : (r.val + 1) % k = if r.val + 1 < k then r.val + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [show r.val + 1 = k by omega, Nat.mod_self]
        rw [hr1] at hne
        rw [hd_eq]
        split_ifs at hne ⊢ <;> omega
      -- Build cycle of length 2*(d + 1) < 2*k = Mlen:
      -- y r, x b, y b, x(b+1), y(b+1), ..., x r.
      let len := 2 * (d + 1)
      have hlen_pos : 0 < len := by omega
      have hlen_lt : len < Mlen := by omega
      let sc : Fin len → V := fun t =>
        if t.val = 0 then y r
        else if t.val % 2 = 1 then x ⟨(b.val + t.val / 2) % k, Nat.mod_lt _ hk_pos⟩
        else y ⟨(b.val + (t.val / 2 - 1)) % k, Nat.mod_lt _ hk_pos⟩
      have hsc_adj : ∀ t : Fin len, adj (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) := by
        intro t
        by_cases ht0 : t.val = 0
        · have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [ht0, Nat.mod_eq_of_lt (show 1 < len by omega)])
          rw [hnext]
          have hsc0 : sc t = y r := by simp only [sc, ht0, ↓reduceIte]
          have hsc1 : sc ⟨1, by omega⟩ = x b := by
            simp only [sc, Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) % 2 = 1 by omega]
            congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt b.isLt])
          rw [hsc0, hsc1]
          exact Or.inr hadj_rb
        · by_cases hodd : t.val % 2 = 1
          · let q := t.val / 2
            have hq_le : q ≤ d := by omega
            have hsc_t : sc t = x ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, ht0, hodd, ↓reduceIte, q]
            rw [hsc_t]
            by_cases hqd : q < d
            · have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨2 * (q + 1), by omega⟩ :=
                Fin.ext (by dsimp; rw [show t.val + 1 = 2 * (q + 1) by omega, Nat.mod_eq_of_lt (by omega)])
              rw [hnext]
              have hsc_n : sc ⟨2 * (q + 1), by omega⟩ = y ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
                simp only [sc, show 2 * (q + 1) ≠ 0 by omega, show (2 * (q + 1)) % 2 ≠ 1 by omega,
                  ↓reduceIte, show 2 * (q + 1) / 2 - 1 = q by omega]
              rw [hsc_n]
              exact Or.inl (hadj1_diag ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩)
            · have hqd_eq : q = d := by omega
              have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨0, hlen_pos⟩ :=
                Fin.ext (by dsimp; rw [show t.val + 1 = len by omega, Nat.mod_self])
              rw [hnext]
              have hsc_n : sc ⟨0, hlen_pos⟩ = y r := by simp only [sc, ↓reduceIte]
              rw [hsc_n]
              have hfin : (⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = r := Fin.ext (by
                dsimp; rw [hqd_eq]
                have hr := r.isLt; have hb := b.isLt
                by_cases hle : b.val ≤ r.val
                · have hd_eq : d = r.val - b.val := by
                    dsimp only [d]; have : r.val + k - b.val = (r.val - b.val) + k := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hd_eq, show b.val + (r.val - b.val) = r.val by omega, Nat.mod_eq_of_lt hr]
                · have hd_eq : d = r.val + k - b.val := Nat.mod_eq_of_lt (by omega)
                  rw [hd_eq, show b.val + (r.val + k - b.val) = r.val + k by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hr])
              rw [hfin]
              exact Or.inl (hadj1_diag r)
          · let q := t.val / 2 - 1
            have hq_lt : q < d := by omega
            have hnext : (⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨2 * (q + 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; rw [show t.val + 1 = 2 * (q + 1) + 1 by omega, Nat.mod_eq_of_lt (by omega)])
            rw [hnext]
            have hsc_t : sc t = y ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, ht0, hodd, ↓reduceIte, q]
            have hsc_n : sc ⟨2 * (q + 1) + 1, by omega⟩ = x ⟨(b.val + (q + 1)) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, show 2 * (q + 1) + 1 ≠ 0 by omega, show (2 * (q + 1) + 1) % 2 = 1 by omega,
                ↓reduceIte, show (2 * (q + 1) + 1) / 2 = q + 1 by omega]
            rw [hsc_t, hsc_n]
            have hstep := hadj2_diag ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩
            have hfin : (⟨((b.val + q) % k + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                ⟨(b.val + (q + 1)) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by
              dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
            rw [hfin] at hstep
            exact Or.inr hstep
      have hsc_nn : 0 ≤ ∑ t : Fin len, cost (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) := by
        by_contra hneg; push Not at hneg
        exact Nat.find_min hex_m hlen_lt ⟨hlen_pos, sc, hsc_adj, hneg⟩
      have hsc_sum : ∑ t : Fin len, cost (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) =
          (w (x b).1 - w (y r).1) + ∑ s : Fin k, if cycMem b r s then w2 s else 0 := by
        let g : ℕ → ℝ := fun t =>
          if ht : t < len then cost (sc ⟨t, ht⟩) (sc ⟨(t + 1) % len, Nat.mod_lt _ hlen_pos⟩) else 0
        have hLHS : ∑ t : Fin len, cost (sc t) (sc ⟨(t.val + 1) % len, Nat.mod_lt _ hlen_pos⟩) =
            ∑ t ∈ Finset.range len, g t := by
          trans ∑ t : Fin len, g t.val
          · apply Finset.sum_congr rfl; intro t _; simp [g, t.isLt]
          · exact Fin.sum_univ_eq_sum_range g len
        rw [hLHS, show len = 2 * (d + 1) from rfl, sum_range_two_mul]
        rw [Finset.sum_range_succ']
        have hbase : g (2 * 0) + g (2 * 0 + 1) = w (x b).1 - w (y r).1 := by
          have hg0 : g 0 = w (x b).1 - w (y r).1 := by
            simp only [g, dif_pos hlen_pos, cost]
            have hsc0 : sc ⟨0, hlen_pos⟩ = y r := by simp only [sc, ↓reduceIte]
            have hnext : (⟨(0 + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            have hsc1 : sc ⟨1, by omega⟩ = x b := by
              simp only [sc, Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) % 2 = 1 by omega]
              congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt b.isLt])
            rw [hsc0, hnext, hsc1]
            simp only [hyB r, ↓reduceIte]
          have hg1 : g 1 = 0 := by
            simp only [g, dif_pos (show 1 < len by omega), cost]
            have hsc1 : sc ⟨1, by omega⟩ = x b := by
              simp only [sc, Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) % 2 = 1 by omega]
              congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt b.isLt])
            rw [hsc1]
            simp only [hxB b, ↓reduceIte]
          simpa using congrArg₂ (· + ·) hg0 hg1
        rw [hbase, add_comm]
        congr 1
        have hstep_eval : ∑ q ∈ Finset.range d, (g (2 * (q + 1)) + g (2 * (q + 1) + 1)) =
            ∑ q ∈ Finset.range d, w2 ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
          apply Finset.sum_congr rfl
          intro q hq
          have hq' : q < d := Finset.mem_range.mp hq
          have h0 : g (2 * (q + 1)) = w2 ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
            simp only [g, dif_pos (show 2 * (q + 1) < len by omega), cost, w2]
            have hsc_l : sc ⟨2 * (q + 1), by omega⟩ = y ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, show 2 * (q + 1) ≠ 0 by omega, show (2 * (q + 1)) % 2 ≠ 1 by omega,
                ↓reduceIte, show 2 * (q + 1) / 2 - 1 = q by omega]
            have hnext : (⟨(2 * (q + 1) + 1) % len, Nat.mod_lt _ hlen_pos⟩ : Fin len) = ⟨2 * (q + 1) + 1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            have hsc_r : sc ⟨2 * (q + 1) + 1, by omega⟩ = x ⟨(b.val + (q + 1)) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, show 2 * (q + 1) + 1 ≠ 0 by omega, show (2 * (q + 1) + 1) % 2 = 1 by omega,
                ↓reduceIte, show (2 * (q + 1) + 1) / 2 = q + 1 by omega]
            rw [hsc_l, hnext, hsc_r]
            simp only [hyB, ↓reduceIte]
            congr 1; congr 1; congr 1; congr 1; apply Fin.ext; dsimp
            rw [← Nat.add_assoc]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1 : g (2 * (q + 1) + 1) = 0 := by
            simp only [g, dif_pos (show 2 * (q + 1) + 1 < len by omega), cost]
            have hsc_l : sc ⟨2 * (q + 1) + 1, by omega⟩ = x ⟨(b.val + (q + 1)) % k, Nat.mod_lt _ hk_pos⟩ := by
              simp only [sc, show 2 * (q + 1) + 1 ≠ 0 by omega, show (2 * (q + 1) + 1) % 2 = 1 by omega,
                ↓reduceIte, show (2 * (q + 1) + 1) / 2 = q + 1 by omega]
            rw [hsc_l]
            simp only [hxB, ↓reduceIte]
          rw [h0, h1, add_zero]
        rw [hstep_eval, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun q => ⟨(b.val + q) % k, Nat.mod_lt _ hk_pos⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro q hq
          have hq' : q < d := Finset.mem_range.mp hq
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [cycMem]
          have hmod : ((b.val + q) % k + k - b.val) % k = q := by
            have hb := b.isLt
            by_cases hlt : b.val + q < k
            · rw [Nat.mod_eq_of_lt hlt]
              have : b.val + q + k - b.val = q + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hm : (b.val + q) % k = b.val + q - k := by
                have h1 : b.val + q = (b.val + q - k) + k := by omega
                have hlt1 : b.val + q - k < k := by omega
                conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
              rw [hm]
              have : b.val + q - k + k - b.val = q := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; exact hq'
        · intro q1 hq1 q2 hq2 heq
          have h1 : q1 < d := Finset.mem_range.mp hq1
          have h2 : q2 < d := Finset.mem_range.mp hq2
          have hval := congrArg Fin.val heq; dsimp at hval
          have hb := b.isLt
          have hmod : ∀ q < d, (b.val + q) % k = if b.val + q < k then b.val + q else b.val + q - k := by
            intro q hq
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have h1 : b.val + q = (b.val + q - k) + k := by omega
              have hlt1 : b.val + q - k < k := by omega
              conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
          rw [hmod q1 h1, hmod q2 h2] at hval
          split_ifs at hval <;> omega
        · intro s hs
          have hs' : (s.val + k - b.val) % k < d := by
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
            simpa [cycMem, d] using this
          let q := (s.val + k - b.val) % k
          refine ⟨q, Finset.mem_coe.mpr (Finset.mem_range.mpr hs'), Fin.ext ?_⟩
          dsimp
          have hb := b.isLt; have hs_lt := s.isLt
          by_cases hle : b.val ≤ s.val
          · have hq_eq : q = s.val - b.val := by
              dsimp only [q]
              have h1 : s.val + k - b.val = (s.val - b.val) + k := by omega
              have hlt1 : s.val - b.val < k := by omega
              conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
            rw [hq_eq, show b.val + (s.val - b.val) = s.val by omega, Nat.mod_eq_of_lt hs_lt]
          · have hq_eq : q = s.val + k - b.val := Nat.mod_eq_of_lt (by omega)
            rw [hq_eq, show b.val + (s.val + k - b.val) = s.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
      linarith
    -- 3. Uniqueness of matching in M₁!
    have huniq1 : ∀ σ : Equiv.Perm (Fin k),
        (∀ i, M₁.IsBase (insert (y (σ i)).1 ((B : Set α) \ {(x i).1}))) → σ = 1 := by
      intro σ hσ
      by_contra hne1
      -- Some i₀ has σ i₀ ≠ i₀.
      have hex_ne : ∃ i₀ : Fin k, σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact hne1 (Equiv.ext hall)
      rcases hex_ne with ⟨i₀, hi₀_ne⟩
      -- Sum shortcut costs over all i : Fin k!
      have hsum_nn : 0 ≤ ∑ i : Fin k, ∑ r : Fin k, if cycMem (σ i) i r then w2 r else 0 := by
        apply Finset.sum_nonneg
        intro i _
        by_cases hfix : σ i = i
        · simp [hfix, cycMem]
        · exact hshort1_nn (σ i) i hfix ⟨hxB i, hyB (σ i), hσ i⟩
      -- Swap sums: coefficient cnt r = #{i | cycMem (σ i) i r} is CONSTANT across r!
      let cnt : Fin k → ℤ := fun r => ∑ i : Fin k, if cycMem (σ i) i r then (1 : ℤ) else 0
      have hcnt_step : ∀ r : Fin k,
          cnt r = cnt ⟨(r.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ := by
        intro r
        have hdiff : cnt r - cnt ⟨(r.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ = 0 := by
          simp only [cnt, ← Finset.sum_sub_distrib]
          have hrew : ∀ i : Fin k,
              ((if cycMem (σ i) i r then (1 : ℤ) else 0) -
               (if cycMem (σ i) i ⟨(r.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ then (1 : ℤ) else 0)) =
              (if σ i = r then (1 : ℤ) else 0) - (if i = r then (1 : ℤ) else 0) :=
            fun i => cycMem_step_diff hk_pos (σ i) i r
          simp_rw [hrew, Finset.sum_sub_distrib]
          rw [Equiv.sum_comp σ (fun j : Fin k => if j = r then (1 : ℤ) else 0), sub_self]
        omega
      have hcnt_const : ∀ r : Fin k, cnt r = cnt ⟨0, hk_pos⟩ := by
        intro ⟨r, hr⟩
        induction r with
        | zero => rfl
        | succ m ih =>
            have h1 := hcnt_step ⟨m + 1, hr⟩
            have hpred : (m + 1 + k - 1) % k = m := by
              have : m + 1 + k - 1 = m + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [show (⟨(m + 1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨m, by omega⟩ from Fin.ext hpred] at h1
            exact h1.trans (ih (by omega))
      -- cnt (σ i₀) ≥ 1 since cycMem (σ i₀) i₀ (σ i₀) holds!
      have hcnt_pos : (1 : ℤ) ≤ cnt ⟨0, hk_pos⟩ := by
        rw [← hcnt_const (σ i₀)]
        have hmem : cycMem (σ i₀) i₀ (σ i₀) := by
          simp only [cycMem]
          have h0 : ((σ i₀).val + k - (σ i₀).val) % k = 0 := by simp
          rw [h0]
          have h1 := (σ i₀).isLt; have h2 := i₀.isLt
          have hne : (σ i₀).val ≠ i₀.val := fun h => hi₀_ne (Fin.ext h)
          by_cases hle : (σ i₀).val ≤ i₀.val
          · have : i₀.val + k - (σ i₀).val = (i₀.val - (σ i₀).val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hle := Finset.single_le_sum (f := fun i : Fin k => if cycMem (σ i) i (σ i₀) then (1 : ℤ) else 0)
          (fun i _ => by split_ifs <;> omega) (Finset.mem_univ i₀)
        simpa only [hmem, ↓reduceIte, cnt] using hle
      -- Evaluate the double sum = (cnt 0 : ℝ) * ∑ r, w2 r < 0!
      have hdouble : (∑ i : Fin k, ∑ r : Fin k, if cycMem (σ i) i r then w2 r else 0) =
          (cnt ⟨0, hk_pos⟩ : ℝ) * ∑ r : Fin k, w2 r := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [← hcnt_const r]
        simp only [cnt, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      have hcnt_pos_R : (0 : ℝ) < (cnt ⟨0, hk_pos⟩ : ℝ) := by exact_mod_cast (show (0 : ℤ) < cnt ⟨0, hk_pos⟩ by omega)
      have hneg : (cnt ⟨0, hk_pos⟩ : ℝ) * ∑ r : Fin k, w2 r < 0 :=
        mul_neg_of_pos_of_neg hcnt_pos_R hcost_c'
      linarith
    -- 4. Uniqueness of matching in M₂!
    -- Index the M₂-matching by σ_shift(r) = (r + 1) % k: match y r to x (r + 1).
    let shift : Equiv.Perm (Fin k) :=
      { toFun := fun r => ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        invFun := fun r => ⟨(r.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
        left_inv := fun r => Fin.ext (by
          dsimp; have hr := r.isLt
          by_cases h : r.val + 1 < k
          · rw [Nat.mod_eq_of_lt h]
            have : r.val + 1 + k - 1 = r.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          · have hr1 : r.val + 1 = k := by omega
            rw [hr1, Nat.mod_self]
            have : 0 + k - 1 = k - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]; omega)
        right_inv := fun r => Fin.ext (by
          dsimp; have hr := r.isLt
          by_cases h0 : r.val = 0
          · rw [h0]
            have hmod : (0 + k - 1) % k = k - 1 := by
              have h1 : 0 + k - 1 = k - 1 := by omega
              have hlt1 : k - 1 < k := by omega
              rw [h1, Nat.mod_eq_of_lt hlt1]
            rw [hmod, show k - 1 + 1 = k by omega, Nat.mod_self]
          · have hmod : (r.val + k - 1) % k = r.val - 1 := by
              have h1 : r.val + k - 1 = (r.val - 1) + k := by omega
              have hlt1 : r.val - 1 < k := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
            rw [hmod, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr]) }
    have huniq2 : ∀ τ : Equiv.Perm (Fin k),
        (∀ r, M₂.IsBase (insert (y r).1 ((B : Set α) \ {(x (τ r)).1}))) → τ = shift := by
      intro τ hτ
      by_contra hne_sh
      have hex_ne : ∃ r₀ : Fin k, τ r₀ ≠ shift r₀ := by
        by_contra hall; push Not at hall; exact hne_sh (Equiv.ext hall)
      rcases hex_ne with ⟨r₀, hr₀_ne⟩
      -- Sum shortcut costs over all r with τ r ≠ shift r!
      have hsum_nn : 0 ≤ ∑ r : Fin k,
          if τ r = shift r then 0
          else (w (x (τ r)).1 - w (y r).1) + ∑ s : Fin k, if cycMem (τ r) r s then w2 s else 0 := by
        apply Finset.sum_nonneg
        intro r _
        split_ifs with hfix
        · exact le_rfl
        · have hne_val : (τ r).val ≠ (r.val + 1) % k := fun h => hfix (Fin.ext h)
          exact hshort2_nn r (τ r) hne_val ⟨hyB r, hxB (τ r), hτ r⟩
      -- Rewrite the sum as (1 + m') * ∑ s, w2 s!
      let cnt' : Fin k → ℤ := fun s =>
        (∑ r : Fin k, if τ r ≠ shift r ∧ cycMem (τ r) r s then (1 : ℤ) else 0) -
        (if τ s = shift s then (1 : ℤ) else 0)
      have hcnt'_step : ∀ s : Fin k,
          cnt' s = cnt' ⟨(s.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ := by
        intro s
        let sp : Fin k := ⟨(s.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
        have hsp_shift : shift sp = s := shift.right_inv s
        have hdiff : cnt' s - cnt' sp = 0 := by
          -- Express -(if τ s = shift s) + (if τ sp = shift sp) as sum over r!
          have hterm1 : (if τ s = shift s then (1 : ℤ) else 0) =
              ∑ r : Fin k, if τ r = shift r ∧ r = s then (1 : ℤ) else 0 := by
            rw [Finset.sum_eq_single s]
            · simp
            · intro r _ hrs; simp [hrs]
            · intro h; exact absurd (Finset.mem_univ s) h
          have hterm2 : (if τ sp = shift sp then (1 : ℤ) else 0) =
              ∑ r : Fin k, if τ r = shift r ∧ shift r = s then (1 : ℤ) else 0 := by
            rw [Finset.sum_eq_single sp]
            · simp [hsp_shift]
            · intro r _ hrsp
              have hne : shift r ≠ s := fun h => hrsp (shift.injective (h.trans hsp_shift.symm))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ sp) h
          simp only [cnt']
          have hrew : (∑ r : Fin k, if τ r ≠ shift r ∧ cycMem (τ r) r s then (1 : ℤ) else 0) -
              (if τ s = shift s then (1 : ℤ) else 0) -
              ((∑ r : Fin k, if τ r ≠ shift r ∧ cycMem (τ r) r sp then (1 : ℤ) else 0) -
              (if τ sp = shift sp then (1 : ℤ) else 0)) =
              ∑ r : Fin k, ((if τ r = s then (1 : ℤ) else 0) - (if r = s then (1 : ℤ) else 0)) := by
            rw [hterm1, hterm2]
            have hcombine : ∀ (a b c d : Fin k → ℤ),
                (∑ r, a r) - (∑ r, b r) - ((∑ r, c r) - (∑ r, d r)) =
                ∑ r, ((a r - c r) + (d r - b r)) := by
              intro a b c d
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
            rw [hcombine]
            apply Finset.sum_congr rfl
            intro r _
            by_cases hfix : τ r = shift r
            · simp only [hfix, ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_self, zero_add, true_and]
            · simp only [hfix, ne_eq, not_false_eq_true, true_and, false_and, ↓reduceIte, sub_self, add_zero]
              exact cycMem_step_diff hk_pos (τ r) r s
          rw [hrew, Finset.sum_sub_distrib,
            Equiv.sum_comp τ (fun j : Fin k => if j = s then (1 : ℤ) else 0), sub_self]
        dsimp only [sp] at hdiff
        omega
      have hcnt'_const : ∀ s : Fin k, cnt' s = cnt' r₀ := by
        have hzero : ∀ s : Fin k, cnt' s = cnt' ⟨0, hk_pos⟩ := by
          intro ⟨s, hs⟩
          induction s with
          | zero => rfl
          | succ m ih =>
              have h1 := hcnt'_step ⟨m + 1, hs⟩
              have hpred : (m + 1 + k - 1) % k = m := by
                have : m + 1 + k - 1 = m + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [show (⟨(m + 1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨m, by omega⟩ from Fin.ext hpred] at h1
              exact h1.trans (ih (by omega))
        intro s; exact (hzero s).trans (hzero r₀).symm
      have hcnt'_nn : (0 : ℤ) ≤ cnt' r₀ := by
        simp only [cnt', if_neg hr₀_ne, sub_zero]
        exact Finset.sum_nonneg (fun r _ => by split_ifs <;> omega)
      -- Evaluate the sum in hsum_nn as (1 + cnt' r₀ : ℝ) * ∑ s, w2 s!
      have hsum_eval :
          (∑ r : Fin k,
            if τ r = shift r then (0 : ℝ)
            else (w (x (τ r)).1 - w (y r).1) + ∑ s : Fin k, if cycMem (τ r) r s then w2 s else 0) =
          (1 + (cnt' r₀ : ℝ)) * ∑ s : Fin k, w2 s := by
        have hpart1 : (∑ r : Fin k, if τ r = shift r then (0 : ℝ) else w (x (τ r)).1 - w (y r).1) =
            (∑ s : Fin k, w2 s) - ∑ s : Fin k, if τ s = shift s then w2 s else 0 := by
          have h1 : ∑ r : Fin k, (w (x (τ r)).1 - w (y r).1) = ∑ s : Fin k, w2 s := by
            simp only [w2, Finset.sum_sub_distrib]
            have hsh : ∀ r : Fin k, w (x ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩).1 = w (x (shift r)).1 :=
              fun _ => rfl
            simp_rw [hsh]
            rw [Equiv.sum_comp τ (fun j : Fin k => w (x j).1),
              Equiv.sum_comp shift (fun j : Fin k => w (x j).1)]
          rw [← h1]
          have h2 : ∑ r : Fin k, (w (x (τ r)).1 - w (y r).1) =
              (∑ r : Fin k, if τ r = shift r then (0 : ℝ) else w (x (τ r)).1 - w (y r).1) +
              (∑ r : Fin k, if τ r = shift r then w2 r else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro r _
            split_ifs with hfix
            · simp only [zero_add, w2, hfix]; rfl
            · simp
          linarith
        have hsplit : (∑ r : Fin k,
            if τ r = shift r then (0 : ℝ)
            else (w (x (τ r)).1 - w (y r).1) + ∑ s : Fin k, if cycMem (τ r) r s then w2 s else 0) =
            (∑ r : Fin k, if τ r = shift r then (0 : ℝ) else w (x (τ r)).1 - w (y r).1) +
            (∑ r : Fin k, ∑ s : Fin k, if τ r ≠ shift r ∧ cycMem (τ r) r s then w2 s else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r _
          by_cases hfix : τ r = shift r
          · simp [hfix]
          · simp [hfix]
        rw [hsplit, hpart1, Finset.sum_comm]
        have hcomb : (∑ s : Fin k, w2 s) - (∑ s : Fin k, if τ s = shift s then w2 s else 0) +
            (∑ s : Fin k, ∑ r : Fin k, if τ r ≠ shift r ∧ cycMem (τ r) r s then w2 s else 0) =
            ∑ s : Fin k, (1 + (cnt' s : ℝ)) * w2 s := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s _
          simp only [cnt', Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
          have hA : (∑ r : Fin k, if τ r ≠ shift r ∧ cycMem (τ r) r s then w2 s else 0) =
              (∑ r : Fin k, if τ r ≠ shift r ∧ cycMem (τ r) r s then (1 : ℝ) else 0) * w2 s := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
          have hB : (if τ s = shift s then w2 s else 0) =
              (if τ s = shift s then (1 : ℝ) else 0) * w2 s := by split_ifs <;> ring
          rw [hA, hB]; ring
        rw [hcomb]
        simp_rw [hcnt'_const, ← Finset.mul_sum]
      have hpos_R : (0 : ℝ) < 1 + (cnt' r₀ : ℝ) := by
        have : (0 : ℝ) ≤ (cnt' r₀ : ℝ) := by exact_mod_cast hcnt'_nn
        linarith
      have hneg := mul_neg_of_pos_of_neg hpos_R hcost_c'
      linarith
    -- 5. Apply Unique Matching Lemma to BOTH M₁ and M₂!
    let f_x : Fin k → α := fun i => (x i).1
    let g_y : Fin k → α := fun i => (y i).1
    have hnew1 : M₁.IsBase (((B : Set α) \ Set.range f_x) ∪ Set.range g_y) :=
      isBase_sdiff_union_of_unique_matching hB1 f_x g_y hx_inj hy_inj
        (fun i => Finset.mem_coe.mpr (hxB i))
        (fun i => hEfin ▸ Finset.mem_coe.mpr (y i).2)
        (fun i h => hyB i (Finset.mem_coe.mp h))
        (fun i => (hadj1_diag i).2.2)
        huniq1
    -- For M₂, reindex x by shift so the diagonal matches (x (shift i), y i)!
    let f_x' : Fin k → α := fun i => (x (shift i)).1
    have hf'_range : Set.range f_x' = Set.range f_x := by
      ext e; simp only [f_x', f_x, Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨shift i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨shift.symm i, by simp⟩
    have hnew2 : M₂.IsBase (((B : Set α) \ Set.range f_x) ∪ Set.range g_y) := by
      rw [← hf'_range]
      apply isBase_sdiff_union_of_unique_matching hB2 f_x' g_y
        (hx_inj.comp shift.injective) hy_inj
        (fun i => Finset.mem_coe.mpr (hxB (shift i)))
        (fun i => hE ▸ hEfin ▸ Finset.mem_coe.mpr (y i).2)
        (fun i h => hyB i (Finset.mem_coe.mp h))
        (fun i => (hadj2_diag i).2.2)
      intro σ hσ
      -- Let τ := shift ∘ σ⁻¹: then τ (σ i) = shift i, so hσ gives M₂.IsBase for (y (σ i), x (shift i)),
      -- i.e. for r = σ i, M₂.IsBase for (y r, x (shift (σ⁻¹ r)))!
      let τ : Equiv.Perm (Fin k) := σ.symm.trans shift
      have hτ : ∀ r, M₂.IsBase (insert (y r).1 ((B : Set α) \ {(x (τ r)).1})) := by
        intro r
        have h := hσ (σ.symm r)
        simpa [τ, f_x', g_y] using h
      have hτ_eq : τ = shift := huniq2 τ hτ
      ext i
      have h1 : shift (σ.symm i) = shift i := by
        have := congrArg (fun p : Equiv.Perm (Fin k) => p i) hτ_eq
        simpa [τ] using this
      have h2 := shift.injective h1
      have h3 : i = σ i := by simpa using congrArg σ h2
      exact congrArg Fin.val h3.symm
    -- 6. Compute weight of B' := (B \ X) ∪ Y > w(B), contradicting hmax!
    let Xf : Finset α := Finset.univ.image f_x
    let Yf : Finset α := Finset.univ.image g_y
    let B' : Finset α := (B \ Xf) ∪ Yf
    have hB'_coe : (B' : Set α) = ((B : Set α) \ Set.range f_x) ∪ Set.range g_y := by
      ext e; simp [B', Xf, Yf]
    have hXf_sub : Xf ⊆ B := by
      intro e he; simp only [Xf, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with ⟨i, rfl⟩; exact hxB i
    have hdj_BY : Disjoint (B \ Xf) Yf := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Yf, Finset.mem_image, Finset.mem_univ, true_and] at he2
      rcases he2 with ⟨i, rfl⟩
      exact hyB i (Finset.mem_sdiff.mp he1).1
    have hwB' : ∑ e ∈ B', w e = (∑ e ∈ B, w e) - (∑ i : Fin k, w (f_x i)) + (∑ i : Fin k, w (g_y i)) := by
      rw [Finset.sum_union hdj_BY, Finset.sum_sdiff_eq_sub hXf_sub,
        Finset.sum_image (fun a _ b _ h => hx_inj h),
        Finset.sum_image (fun a _ b _ h => hy_inj h)]
    have hdiff_eq : (∑ i : Fin k, w (f_x i)) - (∑ i : Fin k, w (g_y i)) = ∑ r : Fin k, w2 r := by
      simp only [w2, Finset.sum_sub_distrib, f_x, g_y]
      have hsh : ∀ r : Fin k, w (x ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩).1 = w (x (shift r)).1 :=
        fun _ => rfl
      simp_rw [hsh]
      rw [Equiv.sum_comp shift (fun j : Fin k => w (x j).1)]
    have hle := hmax B' (by rwa [hB'_coe]) (by rwa [hB'_coe])
    linarith
  -- Apply Bellman–Ford to obtain potential p : V → ℝ!
  obtain ⟨p, hp⟩ := exists_potential_of_no_neg_cycle adj cost hno_neg
  let w₁ : α → ℝ := fun e => if he : e ∈ Efin then p ⟨e, he⟩ else 0
  let w₂ : α → ℝ := fun e => w e - w₁ e
  refine ⟨w₁, w₂, fun e => by simp [w₂], ?_, ?_⟩
  · intro x hxB y hyE hyNotB hbas
    have hxE : x ∈ Efin := M₁.ground_finite.mem_toFinset.mpr (hB1.subset_ground (Finset.mem_coe.mpr hxB))
    have hyE' : y ∈ Efin := M₁.ground_finite.mem_toFinset.mpr hyE
    have h := hp ⟨x, hxE⟩ ⟨y, hyE'⟩ (Or.inl ⟨hxB, hyNotB, hbas⟩)
    simp only [cost, if_pos hxB] at h
    simp only [w₁, dif_pos hxE, dif_pos hyE']
    linarith
  · intro x hxB y hyE hyNotB hbas
    have hxE : x ∈ Efin := M₁.ground_finite.mem_toFinset.mpr (hB1.subset_ground (Finset.mem_coe.mpr hxB))
    have hyE' : y ∈ Efin := M₁.ground_finite.mem_toFinset.mpr hyE
    have h := hp ⟨y, hyE'⟩ ⟨x, hxE⟩ (Or.inr ⟨hyNotB, hxB, hbas⟩)
    simp only [cost, if_neg hyNotB] at h
    simp only [w₂, w₁, dif_pos hxE, dif_pos hyE']
    linarith

end FrankWeightSplitting

/-! ## Section 6: Single-Matroid Base Polytope Optimization (Abel Summation) -/

section SingleMatroidOpt

variable {α : Type*} [DecidableEq α]

/-- If `B` is locally optimal for `w` in `M` (`∀ x ∈ B, y ∈ E \ B, B - x + y ∈ ℬ(M) → w y ≤ w x`),
then for every threshold `t : ℝ`, `B ∩ {e ∈ E | t ≤ w e}` has size equal to the rank of
`{e ∈ E | t ≤ w e}` in `M`. -/
lemma local_opt_threshold_rank (M : Matroid α) [M.Finite] (E : Finset α) (hE : M.E = (E : Set α))
    (w : α → ℝ) (B : Finset α) (hB : M.IsBase (B : Set α))
    (hloc : ∀ x ∈ B, ∀ y ∈ M.E, y ∉ B → M.IsBase (insert y ((B : Set α) \ {x})) → w y ≤ w x)
    (t : ℝ) :
    (B.filter (fun e => t ≤ w e)).card = rk M ((E.filter (fun e => t ≤ w e) : Finset α) : Set α) := by
  classical
  let S : Finset α := E.filter (fun e => t ≤ w e)
  let BS : Finset α := B.filter (fun e => t ≤ w e)
  have hBE : B ⊆ E := fun e he => Finset.mem_coe.mp (hE ▸ hB.subset_ground (Finset.mem_coe.mpr he))
  have hBS_sub : BS ⊆ S := Finset.filter_subset_filter _ hBE
  have hBS_ind : M.Indep (BS : Set α) := hB.indep.subset (by exact_mod_cast Finset.filter_subset _ B)
  -- Show S ⊆ M.closure BS!
  have hS_cl : (S : Set α) ⊆ M.closure (BS : Set α) := by
    intro y hyS
    have hyS' := Finset.mem_filter.mp (Finset.mem_coe.mp hyS)
    by_cases hyB : y ∈ B
    · exact M.subset_closure (BS : Set α)
        (by rw [hE]; exact_mod_cast (Finset.filter_subset _ B).trans hBE)
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hyB, hyS'.2⟩))
    · have hyE : y ∈ M.E := hE ▸ Finset.mem_coe.mpr hyS'.1
      have hC : M.IsCircuit (M.fundCircuit y (B : Set α)) := hB.fundCircuit_isCircuit hyE hyB
      have hC_sub : M.fundCircuit y (B : Set α) \ {y} ⊆ (BS : Set α) := by
        intro x ⟨hxC, hxne⟩
        have hxB : x ∈ B := by
          rcases Set.mem_insert_iff.mp (M.fundCircuit_subset_insert y (B : Set α) hxC) with rfl | hx
          · exact absurd rfl hxne
          · exact Finset.mem_coe.mp hx
        have hind : M.Indep (insert y (B : Set α) \ {x}) :=
          (hB.indep.mem_fundCircuit_iff (by rw [hB.closure_eq]; exact hyE) hyB).mp hxC
        have heq_set : insert y (B : Set α) \ {x} = insert y ((B : Set α) \ {x}) := by
          ext z; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hne⟩
          · rintro (rfl | ⟨hz, hne⟩)
            · exact ⟨Or.inl rfl, fun h => hyB (Finset.mem_coe.mp (h ▸ Finset.mem_coe.mpr hxB))⟩
            · exact ⟨Or.inr hz, hne⟩
        rw [heq_set] at hind
        have hbas : M.IsBase (insert y ((B : Set α) \ {x})) := by
          have hnotmem' : y ∉ (B : Set α) \ {x} := fun h => hyB (Finset.mem_coe.mp h.1)
          have hcard : (insert y ((B : Set α) \ {x})).ncard = rank M := by
            rw [Set.ncard_insert_of_notMem hnotmem' hB.finite.sdiff,
              Set.ncard_sdiff_singleton_of_mem (Finset.mem_coe.mpr hxB), ncard_eq_rank_of_isBase hB]
            have hpos : 0 < rank M := by
              rw [← ncard_eq_rank_of_isBase hB]
              exact (Set.ncard_pos hB.finite).mpr ⟨x, Finset.mem_coe.mpr hxB⟩
            omega
          exact (isBase_iff_indep_ncard hind.finite).mpr ⟨hind, hcard⟩
        have hwx : w y ≤ w x := hloc x hxB y hyE hyB hbas
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxB, hyS'.2.trans hwx⟩)
      exact (M.closure_subset_closure hC_sub)
        (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit y (B : Set α)))
  apply le_antisymm
  · have hle := rk_mono (M := M) (show (BS : Set α) ⊆ (S : Set α) by exact_mod_cast hBS_sub)
    rw [rk_eq_ncard_of_indep hBS_ind, Set.ncard_coe_finset] at hle
    exact hle
  · have hle := rk_mono (M := M) hS_cl
    rw [rk_closure, rk_eq_ncard_of_indep hBS_ind, Set.ncard_coe_finset] at hle
    exact hle

/-- **Single-Matroid Base Polytope Upper Bound (Abel Summation)**:
If `x` lies in the base polytope of `M` (`∑_{e ∈ A} x e ≤ rk M A` and `∑_{e ∈ E} x e = rank M`),
and `B` is locally optimal for `w`, then `∑_{e ∈ E} w e * x e ≤ ∑_{e ∈ B} w e`. -/
theorem base_polytope_le_of_local_opt (M : Matroid α) [M.Finite] (E : Finset α)
    (hE : M.E = (E : Set α)) (w : α → ℝ) (B : Finset α) (hB : M.IsBase (B : Set α))
    (hloc : ∀ x ∈ B, ∀ y ∈ M.E, y ∉ B → M.IsBase (insert y ((B : Set α) \ {x})) → w y ≤ w x)
    (x : α → ℝ)
    (hx_rk : ∀ A ⊆ E, ∑ e ∈ A, x e ≤ (rk M (A : Set α) : ℝ))
    (hx_tot : ∑ e ∈ E, x e = (rank M : ℝ)) :
    ∑ e ∈ E, w e * x e ≤ ∑ e ∈ B, w e := by
  classical
  -- Sort the distinct weight values on E in ascending order: v 0 < v 1 < ... < v (m - 1).
  let vals : List ℝ := (E.image w).sort (· ≤ ·)
  have hBE : B ⊆ E := fun e he => Finset.mem_coe.mp (hE ▸ hB.subset_ground (Finset.mem_coe.mpr he))
  -- General telescoping identity on any sorted ascending list `l` covering `{w e | e ∈ E}`:
  -- For any `f : α → ℝ` (we apply it to `x` and `1_B`),
  --   ∑_{e ∈ E} w e * f e = v₀ * (∑_{e ∈ E} f e) + ∑_{j=0}^{m-2} (v_{j+1} - v_j) * ∑_{e ∈ E, v_{j+1} ≤ w e} f e.
  have habel : ∀ (f : α → ℝ) (l : List ℝ), l.Pairwise (· ≤ ·) →
      (∀ e ∈ E, w e ∈ l) →
      match l with
      | [] => ∑ e ∈ E, w e * f e = 0
      | v0 :: vs =>
          ∑ e ∈ E, w e * f e =
            v0 * (∑ e ∈ E, f e) +
            ∑ j : Fin vs.length,
              ((v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩) *
              (∑ e ∈ E.filter (fun e => (v0 :: vs).get ⟨j.val + 1, by simp⟩ ≤ w e), f e) := by
    intro f l hsort hcov
    cases l with
    | nil =>
        have hEempty : E = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]
          intro he; exact List.not_mem_nil (hcov e he)
        simp [hEempty]
    | cons v0 vs =>
        -- Telescoping per element e ∈ E!
        have hper : ∀ e ∈ E,
            w e = v0 + ∑ j : Fin vs.length,
              if (v0 :: vs).get ⟨j.val + 1, by simp⟩ ≤ w e
              then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
              else 0 := by
          intro e he
          have hmem : w e ∈ v0 :: vs := hcov e he
          -- Find the LAST index k where (v0 :: vs)[k] ≤ w e; actually since w e ∈ v0 :: vs and sorted,
          -- let k be an index with (v0 :: vs).get k = w e!
          obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
          have hmono : ∀ i j : Fin (v0 :: vs).length, i.val ≤ j.val →
              (v0 :: vs).get i ≤ (v0 :: vs).get j := by
            intro i j hij
            rcases eq_or_lt_of_le hij with hEq | hlt
            · rw [Fin.ext hEq]
            · exact List.pairwise_iff_get.mp hsort i j hlt
          -- Notice for each j : Fin vs.length:
          -- if j.val < k.val, then (v0::vs)[j+1] ≤ (v0::vs)[k] = w e;
          -- if k.val ≤ j.val, then either (v0::vs)[j+1] = w e = (v0::vs)[j] (diff is 0!) or (v0::vs)[j+1] > w e!
          have hterm : ∀ j : Fin vs.length,
              (if (v0 :: vs).get ⟨j.val + 1, by simp⟩ ≤ w e
               then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
               else 0) =
              if j.val < k.val
              then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
              else 0 := by
            intro j
            by_cases hjk : j.val < k.val
            · have hle : (v0 :: vs).get ⟨j.val + 1, by simp⟩ ≤ w e := by
                rw [← hk]; exact hmono _ _ (by dsimp; omega)
              simp only [hjk, hle, ↓reduceIte]
            · simp only [hjk, ↓reduceIte]
              split_ifs with hle
              · have hge1 : w e ≤ (v0 :: vs).get ⟨j.val, by simp⟩ := by
                  rw [← hk]; exact hmono _ _ (by dsimp; omega)
                have hge2 : (v0 :: vs).get ⟨j.val, by simp⟩ ≤ (v0 :: vs).get ⟨j.val + 1, by simp⟩ :=
                  hmono _ _ (by dsimp; omega)
                linarith
              · rfl
          simp_rw [hterm]
          -- Telescoping sum over j < k!
          have htele : ∀ (m : ℕ) (hm : m ≤ vs.length),
              v0 + ∑ j : Fin vs.length,
                (if j.val < m
                 then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
                 else 0) = (v0 :: vs).get ⟨m, by simp; omega⟩ := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ r ih =>
                intro hr
                have hr' : r ≤ vs.length := by omega
                have hsplit : (∑ j : Fin vs.length,
                    if j.val < r + 1
                    then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
                    else 0) =
                    (∑ j : Fin vs.length,
                    if j.val < r
                    then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
                    else 0) +
                    ((v0 :: vs).get ⟨r + 1, by simp; omega⟩ - (v0 :: vs).get ⟨r, by simp; omega⟩) := by
                  have h1 : ∀ j : Fin vs.length,
                      (if j.val < r + 1
                       then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
                       else 0) =
                      (if j.val < r
                       then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
                       else 0) +
                      (if j = ⟨r, by omega⟩
                       then (v0 :: vs).get ⟨r + 1, by simp; omega⟩ - (v0 :: vs).get ⟨r, by simp; omega⟩
                       else 0) := by
                    intro j
                    by_cases hj : j = ⟨r, by omega⟩
                    · subst hj; simp
                    · have hne : j.val ≠ r := fun h => hj (Fin.ext h)
                      have hiff : j.val < r + 1 ↔ j.val < r := by omega
                      simp only [hj, hiff, ↓reduceIte, add_zero]
                  simp_rw [h1, Finset.sum_add_distrib]
                  simp
                rw [hsplit]
                have hih := ih hr'
                linarith
          have hk_le : k.val ≤ vs.length := by have := k.isLt; simp at this; omega
          rw [htele k.val hk_le]
          simpa using hk.symm
        calc ∑ e ∈ E, w e * f e
            = ∑ e ∈ E, (v0 + ∑ j : Fin vs.length,
                if (v0 :: vs).get ⟨j.val + 1, by simp⟩ ≤ w e
                then (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩
                else 0) * f e := Finset.sum_congr rfl (fun e he => by conv_lhs => rw [hper e he])
          _ = v0 * (∑ e ∈ E, f e) +
              ∑ e ∈ E, ∑ j : Fin vs.length,
                if (v0 :: vs).get ⟨j.val + 1, by simp⟩ ≤ w e
                then ((v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩) * f e
                else 0 := by
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
              congr 1; apply Finset.sum_congr rfl; intro e _
              apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
          _ = v0 * (∑ e ∈ E, f e) +
              ∑ j : Fin vs.length,
                ((v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩) *
                (∑ e ∈ E.filter (fun e => (v0 :: vs).get ⟨j.val + 1, by simp⟩ ≤ w e), f e) := by
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum, Finset.sum_filter]
  have hsort : vals.Pairwise (· ≤ ·) := Finset.pairwise_sort (E.image w) (· ≤ ·)
  have hcov : ∀ e ∈ E, w e ∈ vals := fun e he =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem w he)
  let indB : α → ℝ := fun e => if e ∈ B then 1 else 0
  have hBsum : ∑ e ∈ E, w e * indB e = ∑ e ∈ B, w e := by
    rw [← Finset.sum_subset hBE (fun e _ heB => by simp [indB, heB])]
    apply Finset.sum_congr rfl; intro e he; simp [indB, he]
  have hBtot : ∑ e ∈ E, indB e = (rank M : ℝ) := by
    simp only [indB, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBE]
    have hcard : B.card = rank M := by
      rw [← Set.ncard_coe_finset, ncard_eq_rank_of_isBase hB]
    exact_mod_cast hcard
  have h1 := habel x vals hsort hcov
  have h2 := habel indB vals hsort hcov
  rw [hBsum] at h2
  cases hvals : vals with
  | nil =>
      rw [hvals] at h1 h2
      linarith
  | cons v0 vs =>
      rw [hvals] at h1 h2 hsort
      rw [h1, h2, hx_tot, hBtot]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j _
      have hdiff_nn : 0 ≤ (v0 :: vs).get ⟨j.val + 1, by simp⟩ - (v0 :: vs).get ⟨j.val, by simp⟩ := by
        have hle := List.pairwise_iff_get.mp hsort ⟨j.val, by simp⟩ ⟨j.val + 1, by simp⟩
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
        linarith
      apply mul_le_mul_of_nonneg_left _ hdiff_nn
      let t := (v0 :: vs).get ⟨j.val + 1, by simp⟩
      have hle_rk := hx_rk (E.filter (fun e => t ≤ w e)) (Finset.filter_subset _ E)
      have hB_filt : ∑ e ∈ E.filter (fun e => t ≤ w e), indB e =
          ((B.filter (fun e => t ≤ w e)).card : ℝ) := by
        simp only [indB, Finset.sum_boole]
        congr 1; congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨_, ht⟩, hB'⟩ => ⟨hB', ht⟩, fun ⟨hB', ht⟩ => ⟨⟨hBE hB', ht⟩, hB'⟩⟩
      rw [hB_filt, local_opt_threshold_rank M E hE w B hB hloc t]
      exact hle_rk

end SingleMatroidOpt

/-! ## Section 7: Edmonds' Matroid Intersection Polytope & Carathéodory -/

section IntersectionPolytope

variable {α : Type*} [DecidableEq α]

/-- Elementary homogeneous linear dependence: any `n > m` vectors in `Fin m → ℝ` have a
nontrivial linear relation. Proved directly by Gaussian elimination (induction on `m`). -/
lemma exists_nontrivial_linear_dep :
    ∀ {m n : ℕ}, m < n → ∀ v : Fin n → Fin m → ℝ,
      ∃ c : Fin n → ℝ, (∃ i, c i ≠ 0) ∧ ∀ j : Fin m, ∑ i : Fin n, c i * v i j = 0
  | 0, n, hn, _ =>
      ⟨fun i => if i = ⟨0, hn⟩ then 1 else 0,
        ⟨⟨0, hn⟩, by simp⟩, fun j => Fin.elim0 j⟩
  | m + 1, n, hn, v => by
      classical
      by_cases hall0 : ∀ i : Fin n, v i (Fin.last m) = 0
      · -- Drop the zero last coordinate and apply IH.
        obtain ⟨c, hne, hsum⟩ := exists_nontrivial_linear_dep (by omega : m < n)
          (fun i (j : Fin m) => v i j.castSucc)
        refine ⟨c, hne, fun j => ?_⟩
        refine Fin.lastCases ?_ ?_ j
        · simp [hall0]
        · intro j'; exact hsum j'
      · push Not at hall0
        rcases hall0 with ⟨i₀, hi₀⟩
        -- n ≥ 2 since m + 1 < n; write n = n' + 1 with m < n'.
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hm_lt : m < n' := by omega
        -- Eliminate coordinate Fin.last m using pivot i₀!
        let w : Fin n' → Fin m → ℝ := fun r j =>
          v (i₀.succAbove r) j.castSucc -
            (v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m)) * v i₀ j.castSucc
        obtain ⟨d, ⟨r₀, hr₀⟩, hdsum⟩ := exists_nontrivial_linear_dep hm_lt w
        let c : Fin (n' + 1) → ℝ := fun i =>
          if hi : i = i₀ then
            - ∑ r : Fin n', d r * (v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m))
          else
            d ((Fin.exists_succAbove_eq hi).choose)
        have hc_succ : ∀ r : Fin n', c (i₀.succAbove r) = d r := by
          intro r
          simp only [c, dif_neg (Fin.succAbove_ne i₀ r)]
          have hc := (Fin.exists_succAbove_eq (Fin.succAbove_ne i₀ r)).choose_spec
          rw [Fin.succAbove_right_injective hc]
        have hc_i0 : c i₀ = - ∑ r : Fin n', d r * (v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m)) :=
          dif_pos rfl
        refine ⟨c, ⟨i₀.succAbove r₀, by rw [hc_succ]; exact hr₀⟩, fun j => ?_⟩
        rw [Fin.sum_univ_succAbove _ i₀, hc_i0]
        simp_rw [hc_succ]
        refine Fin.lastCases ?_ ?_ j
        · rw [neg_mul, Finset.sum_mul]
          have h1 : ∀ r : Fin n',
              d r * (v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m)) * v i₀ (Fin.last m) =
              d r * v (i₀.succAbove r) (Fin.last m) := by
            intro r
            have := div_mul_cancel₀ (v (i₀.succAbove r) (Fin.last m)) hi₀
            calc d r * (v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m)) * v i₀ (Fin.last m)
                = d r * ((v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m)) * v i₀ (Fin.last m)) := by ring
              _ = d r * v (i₀.succAbove r) (Fin.last m) := by rw [this]
          simp_rw [h1]; ring
        · intro j'
          have h0 := hdsum j'
          simp only [w, mul_sub, Finset.sum_sub_distrib] at h0
          rw [neg_mul, Finset.sum_mul]
          have h1 : ∑ r : Fin n',
              d r * (v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m)) * v i₀ j'.castSucc =
              ∑ r : Fin n', d r * ((v (i₀.succAbove r) (Fin.last m) / v i₀ (Fin.last m)) * v i₀ j'.castSucc) := by
            apply Finset.sum_congr rfl; intro r _; ring
          rw [h1]; linarith

/-- **Carathéodory's Theorem** for finite convex combinations in `E → ℝ`:
any convex combination of points in `E → ℝ` (indexed by a finite set `T`) can be reduced
to a convex combination of at most `E.card + 1` points from `T`. -/
theorem caratheodory_finset {β : Type*} [DecidableEq β] (E : Finset α) (pts : β → α → ℝ)
    (T : Finset β) (w : β → ℝ)
    (hw0 : ∀ b ∈ T, 0 ≤ w b) (hw1 : ∑ b ∈ T, w b = 1) :
    ∃ U ⊆ T, U.card ≤ E.card + 1 ∧
      ∃ w' : β → ℝ, (∀ b ∈ U, 0 ≤ w' b) ∧ ∑ b ∈ U, w' b = 1 ∧
        ∀ e ∈ E, ∑ b ∈ U, w' b * pts b e = ∑ b ∈ T, w b * pts b e := by
  classical
  -- Strong induction on T.card!
  suffices h : ∀ (k : ℕ) (T : Finset β), T.card = k →
      ∀ (w : β → ℝ), (∀ b ∈ T, 0 ≤ w b) → ∑ b ∈ T, w b = 1 →
      ∃ U ⊆ T, U.card ≤ E.card + 1 ∧
        ∃ w' : β → ℝ, (∀ b ∈ U, 0 ≤ w' b) ∧ ∑ b ∈ U, w' b = 1 ∧
          ∀ e ∈ E, ∑ b ∈ U, w' b * pts b e = ∑ b ∈ T, w b * pts b e by
    exact h T.card T rfl w hw0 hw1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hTcard w hw0 hw1
    by_cases hle : T.card ≤ E.card + 1
    · exact ⟨T, Finset.Subset.rfl, hle, w, hw0, hw1, fun _ _ => rfl⟩
    · -- T.card > E.card + 1: find an affine dependence among {pts b |_E : b ∈ T}.
      let eEquiv : Fin E.card ≃ {e // e ∈ E} := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
      let tEquiv : Fin T.card ≃ {b // b ∈ T} := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
      let vec : Fin T.card → Fin (E.card + 1) → ℝ := fun i j =>
        Fin.lastCases (1 : ℝ) (fun r => pts (tEquiv i).1 (eEquiv r).1) j
      obtain ⟨c, ⟨i_pos0, hi_pos0⟩, hcsum⟩ := exists_nontrivial_linear_dep (by omega : E.card + 1 < T.card) vec
      -- Ensure some coordinate of c is strictly positive (negate c if needed).
      have hex_pos : ∃ c' : Fin T.card → ℝ, (∃ i, 0 < c' i) ∧
          (∑ i : Fin T.card, c' i = 0) ∧
          (∀ e ∈ E, ∑ i : Fin T.card, c' i * pts (tEquiv i).1 e = 0) := by
        have hsum1 : ∑ i : Fin T.card, c i = 0 := by
          have := hcsum (Fin.last E.card)
          simpa [vec] using this
        have hsumE : ∀ e ∈ E, ∑ i : Fin T.card, c i * pts (tEquiv i).1 e = 0 := by
          intro e he
          let r := eEquiv.symm ⟨e, he⟩
          have := hcsum r.castSucc
          simpa [vec, r] using this
        rcases lt_or_gt_of_ne hi_pos0 with hneg | hpos
        · refine ⟨fun i => -c i, ⟨i_pos0, by linarith⟩, by simp only [Finset.sum_neg_distrib, hsum1, neg_zero], fun e he => ?_⟩
          simp only [neg_mul, Finset.sum_neg_distrib, hsumE e he, neg_zero]
        · exact ⟨c, ⟨i_pos0, hpos⟩, hsum1, hsumE⟩
      rcases hex_pos with ⟨c', ⟨i_pos, hi_pos⟩, hcsum0, hcsumE⟩
      -- Choose index i_min among {i | c' i > 0} minimizing w(tEquiv i) / c' i.
      let posSet : Finset (Fin T.card) := Finset.univ.filter (fun i => 0 < c' i)
      have hpos_ne : posSet.Nonempty := ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩⟩
      obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
        posSet.exists_min_image (fun i => w (tEquiv i).1 / c' i) hpos_ne
      have hcmin_pos : 0 < c' i_min := (Finset.mem_filter.mp hi_min_mem).2
      let lam : ℝ := w (tEquiv i_min).1 / c' i_min
      have hlam_nn : 0 ≤ lam := div_nonneg (hw0 _ (tEquiv i_min).2) hcmin_pos.le
      -- Define new weights w1 b := w b - lam * c'(tEquiv⁻¹ b) on T \ {tEquiv i_min}.
      let b0 : β := (tEquiv i_min).1
      have hb0T : b0 ∈ T := (tEquiv i_min).2
      let T' : Finset β := T.erase b0
      let w1 : β → ℝ := fun b =>
        if hb : b ∈ T then w b - lam * c' (tEquiv.symm ⟨b, hb⟩) else 0
      have hw1_b0 : w1 b0 = 0 := by
        simp only [w1, dif_pos hb0T]
        have hsym : tEquiv.symm ⟨b0, hb0T⟩ = i_min := tEquiv.symm_apply_apply i_min
        rw [hsym, show lam = w b0 / c' i_min from rfl, div_mul_cancel₀ _ hcmin_pos.ne', sub_self]
      have hw1_nn : ∀ b ∈ T, 0 ≤ w1 b := by
        intro b hb
        simp only [w1, dif_pos hb]
        let i := tEquiv.symm ⟨b, hb⟩
        have hb_eq : (tEquiv i).1 = b := by simp [i]
        by_cases hcp : 0 < c' i
        · have hle_min : lam ≤ w b / c' i := by
            have := hi_min_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩)
            rwa [hb_eq] at this
          have := (le_div_iff₀ hcp).mp hle_min
          linarith
        · have hcn : c' i ≤ 0 := le_of_not_gt hcp
          have h1 : lam * c' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_nn hcn
          have h2 : 0 ≤ w b := hw0 b hb
          linarith
      have hsum_T_eq : ∀ f : β → ℝ, ∑ b ∈ T, f b = ∑ i : Fin T.card, f (tEquiv i).1 := by
        intro f
        rw [← Finset.sum_attach T f]
        exact (Equiv.sum_comp tEquiv (fun x : {b // b ∈ T} => f x.1)).symm
      have hw1_sum : ∑ b ∈ T', w1 b = 1 := by
        have hadd := Finset.add_sum_erase T w1 hb0T
        rw [hw1_b0, zero_add] at hadd
        rw [hadd, hsum_T_eq]
        have hrew : ∀ i : Fin T.card, w1 (tEquiv i).1 = w (tEquiv i).1 - lam * c' i := by
          intro i
          simp only [w1, dif_pos (tEquiv i).2, Subtype.eta, Equiv.symm_apply_apply]
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hcsum0, mul_zero, sub_zero]
        rw [← hsum_T_eq, hw1]
      have hw1_pts : ∀ e ∈ E, ∑ b ∈ T', w1 b * pts b e = ∑ b ∈ T, w b * pts b e := by
        intro e he
        have hadd := Finset.add_sum_erase T (fun b => w1 b * pts b e) hb0T
        rw [hw1_b0, zero_mul, zero_add] at hadd
        rw [hadd, hsum_T_eq]
        have hrew : ∀ i : Fin T.card,
            w1 (tEquiv i).1 * pts (tEquiv i).1 e =
            w (tEquiv i).1 * pts (tEquiv i).1 e - lam * (c' i * pts (tEquiv i).1 e) := by
          intro i
          simp only [w1, dif_pos (tEquiv i).2, Subtype.eta, Equiv.symm_apply_apply]
          ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hcsumE e he, mul_zero, sub_zero]
        rw [← hsum_T_eq (fun b => w b * pts b e)]
      have hT'_card : T'.card < k := by
        rw [Finset.card_erase_of_mem hb0T]; omega
      obtain ⟨U, hUT', hUcard, w', hw'0, hw'1, hw'pts⟩ :=
        ih T'.card hT'_card T' rfl w1 (fun b hb => hw1_nn b (Finset.erase_subset _ _ hb)) hw1_sum
      refine ⟨U, hUT'.trans (Finset.erase_subset _ _), hUcard, w', hw'0, hw'1, fun e he => ?_⟩
      rw [hw'pts e he, hw1_pts e he]

/-- **Edmonds' Matroid Intersection Polytope Theorem**:
Let `M₁, M₂` be finite matroids on a common finite ground set `E` (`M₁.E = E`, `M₂.E = E`)
with equal ranks `rank M₁ = rank M₂`. Suppose `x : α → ℝ` satisfies:
- `∀ A ⊆ E, ∑ e ∈ A, x e ≤ rk M₁ A`
- `∀ A ⊆ E, ∑ e ∈ A, x e ≤ rk M₂ A`
- `∑ e ∈ E, x e = rank M₁`.
Then `x|_E` lies in the convex hull of indicator vectors of common bases of `M₁` and `M₂`. -/
theorem edmonds_intersection_polytope (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (E : Finset α) (hE1 : M₁.E = (E : Set α)) (hE2 : M₂.E = (E : Set α))
    (hrk : rank M₁ = rank M₂)
    (x : α → ℝ)
    (hx1 : ∀ A ⊆ E, ∑ e ∈ A, x e ≤ (rk M₁ (A : Set α) : ℝ))
    (hx2 : ∀ A ⊆ E, ∑ e ∈ A, x e ≤ (rk M₂ (A : Set α) : ℝ))
    (hxtot : ∑ e ∈ E, x e = (rank M₁ : ℝ)) :
    ∃ (Bset : Finset (Finset α)) (lam : Finset α → ℝ),
      (∀ B ∈ Bset, M₁.IsBase (B : Set α) ∧ M₂.IsBase (B : Set α)) ∧
      (∀ B ∈ Bset, 0 ≤ lam B) ∧
      (∑ B ∈ Bset, lam B = 1) ∧
      (∀ e ∈ E, x e = ∑ B ∈ Bset, lam B * (if e ∈ B then (1 : ℝ) else 0)) := by
  classical
  have hE12 : M₁.E = M₂.E := hE1.trans hE2.symm
  -- Step 1: Common bases exist (by Edmonds' unweighted matroid intersection)!
  let allCommon : Finset (Finset α) :=
    E.powerset.filter (fun B => M₁.IsBase (B : Set α) ∧ M₂.IsBase (B : Set α))
  have hallCommon_ne : allCommon.Nonempty := by
    have hcond : ∀ A ⊆ M₁.E, rank M₁ ≤ rk M₁ A + rk M₂ (M₁.E \ A) := by
      intro A hAE
      have hAfin : A.Finite := M₁.ground_finite.subset hAE
      let Af : Finset α := hAfin.toFinset
      have hAf_coe : (Af : Set α) = A := hAfin.coe_toFinset
      have hAfE : Af ⊆ E := by intro e he; exact Finset.mem_coe.mp (hE1 ▸ hAE (hAfin.mem_toFinset.mp he))
      have hEA_coe : ((E \ Af : Finset α) : Set α) = M₁.E \ A := by
        rw [Finset.coe_sdiff, hAf_coe, hE1]
      have h1 := hx1 Af hAfE
      have h2 := hx2 (E \ Af) Finset.sdiff_subset
      have hsum : ∑ e ∈ Af, x e + ∑ e ∈ E \ Af, x e = ∑ e ∈ E, x e := by
        rw [add_comm, Finset.sum_sdiff hAfE]
      rw [hAf_coe] at h1
      rw [hEA_coe] at h2
      have hreal : (rank M₁ : ℝ) ≤ (rk M₁ A : ℝ) + (rk M₂ (M₁.E \ A) : ℝ) := by linarith
      exact_mod_cast hreal
    obtain ⟨B, hB1, hB2⟩ := (exists_common_isBase_iff M₁ M₂ hE12 hrk).mpr hcond
    have hBfin : B.Finite := hB1.finite
    let Bf : Finset α := hBfin.toFinset
    have hBf_coe : (Bf : Set α) = B := hBfin.coe_toFinset
    refine ⟨Bf, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by rwa [hBf_coe], by rwa [hBf_coe]⟩⟩
    intro e he; exact Finset.mem_coe.mp (hE1 ▸ hB1.subset_ground (hBfin.mem_toFinset.mp he))
  -- Step 2: Work in the finite-dimensional space V := {e // e ∈ E} → ℝ!
  let V := {e : α // e ∈ E} → ℝ
  let indV : Finset α → V := fun B e => if e.1 ∈ B then 1 else 0
  let xV : V := fun e => x e.1
  let S : Set V := indV '' (allCommon : Set (Finset α))
  have hS_fin : S.Finite := allCommon.finite_toSet.image indV
  -- Prove xV ∈ convexHull ℝ S by contradiction via Hahn–Banach + Frank's Weight-Splitting!
  have hx_mem : xV ∈ convexHull ℝ S := by
    by_contra hxnot
    have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
    have hclosed : IsClosed (convexHull ℝ S) := hS_fin.isClosed_convexHull ℝ
    obtain ⟨f, u, hSlt, hultx⟩ := geometric_hahn_banach_closed_point hconv hclosed hxnot
    -- Extract weight function w : α → ℝ representing the continuous linear functional f!
    let w : α → ℝ := fun e => if he : e ∈ E then f (Pi.single ⟨e, he⟩ 1) else 0
    -- Clean evaluation of f on any v : V via E.attach:
    have hf_eq : ∀ v : V, f v = ∑ e : {e // e ∈ E}, w e.1 * v e := by
      intro v
      have hv_decomp : v = ∑ e : {e // e ∈ E}, v e • Pi.single e (1 : ℝ) := by
        ext a
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [map_smul, smul_eq_mul, mul_comm]
      simp [w, e.2]
    have hf_x : f xV = ∑ e ∈ E, w e * x e := by
      rw [hf_eq xV]
      rw [← Finset.sum_attach E (fun e => w e * x e)]
      rfl
    have hf_B : ∀ B ∈ allCommon, f (indV B) = ∑ e ∈ B, w e := by
      intro B hB
      have hBE : B ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      trans ∑ e ∈ E, w e * (if e ∈ B then (1 : ℝ) else 0)
      · rw [hf_eq (indV B)]
        exact Finset.sum_attach E (fun e => w e * (if e ∈ B then (1 : ℝ) else 0))
      · rw [← Finset.sum_subset hBE (fun e _ heB => by simp [heB])]
        apply Finset.sum_congr rfl; intro e he; simp [he]
    -- Maximize ∑ e ∈ B, w e over all common bases B ∈ allCommon!
    obtain ⟨Bstar, hBstar_mem, hBstar_max⟩ :=
      allCommon.exists_max_image (fun B => ∑ e ∈ B, w e) hallCommon_ne
    have hBstar_bases : M₁.IsBase (Bstar : Set α) ∧ M₂.IsBase (Bstar : Set α) :=
      (Finset.mem_filter.mp hBstar_mem).2
    have hmax_all : ∀ B' : Finset α, M₁.IsBase (B' : Set α) → M₂.IsBase (B' : Set α) →
        ∑ e ∈ B', w e ≤ ∑ e ∈ Bstar, w e := by
      intro B' h1 h2
      have hB'E : B' ⊆ E := fun e he => Finset.mem_coe.mp (hE1 ▸ h1.subset_ground (Finset.mem_coe.mpr he))
      exact hBstar_max B' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'E, h1, h2⟩)
    -- Apply Frank's Weight-Splitting Theorem to (M₁, M₂, w, Bstar)!
    obtain ⟨w₁, w₂, hw_add, hloc1, hloc2⟩ :=
      frank_weight_splitting M₁ M₂ hE12 w Bstar hBstar_bases.1 hBstar_bases.2 hmax_all
    -- Apply Single-Matroid Base Polytope Upper Bound to BOTH M₁ and M₂!
    have hle1 : ∑ e ∈ E, w₁ e * x e ≤ ∑ e ∈ Bstar, w₁ e :=
      base_polytope_le_of_local_opt M₁ E hE1 w₁ Bstar hBstar_bases.1 hloc1 x hx1 hxtot
    have hle2 : ∑ e ∈ E, w₂ e * x e ≤ ∑ e ∈ Bstar, w₂ e :=
      base_polytope_le_of_local_opt M₂ E hE2 w₂ Bstar hBstar_bases.2
        (fun a ha b hb => hloc2 a ha b (hE12.symm ▸ hb)) x hx2 (by rw [← hrk]; exact hxtot)
    have hsum_x : ∑ e ∈ E, w e * x e = (∑ e ∈ E, w₁ e * x e) + (∑ e ∈ E, w₂ e * x e) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _; rw [hw_add e, add_mul]
    have hsum_B : ∑ e ∈ Bstar, w e = (∑ e ∈ Bstar, w₁ e) + (∑ e ∈ Bstar, w₂ e) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _; exact hw_add e
    have hsep : f (indV Bstar) < f xV :=
      (hSlt (indV Bstar) (subset_convexHull ℝ S ⟨Bstar, hBstar_mem, rfl⟩)).trans hultx
    rw [hf_x, hf_B Bstar hBstar_mem] at hsep
    linarith
  -- Step 3: Unpack xV ∈ convexHull ℝ S into a finite convex combination of common bases!
  rw [mem_convexHull_iff_exists_fintype] at hx_mem
  rcases hx_mem with ⟨ι, hιfin, w_i, z_i, hw0, hw1, hzS, hzx⟩
  -- For each i : ι, choose a common basis B_i ∈ allCommon with indV (B_i) = z_i i.
  have hchoose : ∀ i : ι, ∃ B ∈ allCommon, indV B = z_i i := fun i => hzS i
  choose B_of hB_mem hB_ind using hchoose
  -- Aggregate weights by common basis B ∈ allCommon!
  let lam : Finset α → ℝ := fun B => ∑ i ∈ Finset.univ.filter (fun i => B_of i = B), w_i i
  refine ⟨allCommon, lam,
    fun B hB => (Finset.mem_filter.mp hB).2,
    fun B _ => Finset.sum_nonneg (fun i _ => hw0 i), ?_, ?_⟩
  · simp only [lam]
    rw [Finset.sum_fiberwise_of_maps_to (g := B_of) (fun i _ => hB_mem i) w_i]
    exact hw1
  · intro e he
    have h1 : ∑ i : ι, w_i i * z_i i ⟨e, he⟩ = x e := by
      have h0 : (∑ i : ι, w_i i • z_i i) ⟨e, he⟩ = x e := congrFun hzx ⟨e, he⟩
      rw [← h0, Finset.sum_apply]
      rfl
    rw [← h1]
    simp only [lam, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := allCommon) (g := B_of)
      (fun i _ => hB_mem i) (fun i => w_i i * z_i i ⟨e, he⟩)]
    apply Finset.sum_congr rfl
    intro B _
    apply Finset.sum_congr rfl
    intro i hi
    have hBi : B_of i = B := (Finset.mem_filter.mp hi).2
    have hzi : z_i i ⟨e, he⟩ = if e ∈ B then (1 : ℝ) else 0 := by
      rw [← hB_ind i, hBi]
    rw [hzi]

/-- **Edmonds' Matroid Intersection Polytope + Carathéodory**:
Under the same hypotheses, `x` is a convex combination of at most `E.card + 1` common bases
of `M₁` and `M₂`. -/
theorem edmonds_intersection_caratheodory (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (E : Finset α) (hE1 : M₁.E = (E : Set α)) (hE2 : M₂.E = (E : Set α))
    (hrk : rank M₁ = rank M₂)
    (x : α → ℝ)
    (hx1 : ∀ A ⊆ E, ∑ e ∈ A, x e ≤ (rk M₁ (A : Set α) : ℝ))
    (hx2 : ∀ A ⊆ E, ∑ e ∈ A, x e ≤ (rk M₂ (A : Set α) : ℝ))
    (hxtot : ∑ e ∈ E, x e = (rank M₁ : ℝ)) :
    ∃ (Bset : Finset (Finset α)) (lam : Finset α → ℝ),
      Bset.card ≤ E.card + 1 ∧
      (∀ B ∈ Bset, M₁.IsBase (B : Set α) ∧ M₂.IsBase (B : Set α)) ∧
      (∀ B ∈ Bset, 0 ≤ lam B) ∧
      (∑ B ∈ Bset, lam B = 1) ∧
      (∀ e ∈ E, x e = ∑ B ∈ Bset, lam B * (if e ∈ B then (1 : ℝ) else 0)) := by
  obtain ⟨T, w, hTbas, hw0, hw1, hxe⟩ :=
    edmonds_intersection_polytope M₁ M₂ E hE1 hE2 hrk x hx1 hx2 hxtot
  obtain ⟨U, hUT, hUcard, w', hw'0, hw'1, hw'eq⟩ :=
    caratheodory_finset E (fun (B : Finset α) (e : α) => if e ∈ B then (1 : ℝ) else 0) T w hw0 hw1
  refine ⟨U, w', hUcard, fun B hB => hTbas B (hUT hB), hw'0, hw'1, fun e he => ?_⟩
  rw [hxe e he, ← hw'eq e he]

end IntersectionPolytope

end RotaSeries.Common
