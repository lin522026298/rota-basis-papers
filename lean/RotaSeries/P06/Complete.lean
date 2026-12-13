module

public import RotaSeries.Common.MatroidPolytope

/-!
# Completing partially filled columns (paper 06, Section 2)

The multiplicities refer to occurrences of the original basis elements.
We pull contractions back to the product of the basis and a set of labels
before applying the matroid partition theorem.
-/

@[expose] public section
open Matroid RotaSeries.Common RotaSeries.Common.FinMatroid
namespace RotaSeries.P06

variable {α : Type*} [DecidableEq α] {k c : ℕ}

/-- Count the sets containing a given element. -/
def mult {ι : Type*} [Fintype ι] (V : ι → Finset α) (x : α) : ℕ :=
  ∑ i, if x ∈ V i then 1 else 0

/-- Count incidences by elements or by sets. -/
lemma sum_mult {ι : Type*} [Fintype ι] (V : ι → Finset α) (T : Finset α) :
    ∑ x ∈ T, mult V x = ∑ i, (T ∩ V i).card := by
  unfold mult
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.card_filter]
  exact congrArg Finset.card (by ext x; simp)

lemma sum_mult_all {ι : Type*} [Fintype ι] {V : ι → Finset α} {T : Finset α}
    (h : ∀ i, V i ⊆ T) :
    ∑ x ∈ T, mult V x = ∑ i, (V i).card := by
  rw [sum_mult]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.inter_eq_right.mpr (h i)]

/-- The repeated-demand version of Edmonds' partition criterion. The
matroids need only have ground sets containing X. -/
theorem partition_copies (X : Finset α) (N : Fin k → Matroid α)
    [∀ j, (N j).RankFinite] (c : ℕ)
    (hr : ∀ T ⊆ X, T.card * c ≤ ∑ j, rk (N j) (T : Set α)) :
    ∃ V : Fin k → Finset α, (∀ j, V j ⊆ X) ∧
      (∀ j, (N j).Indep (V j : Set α)) ∧ (∀ x ∈ X, mult V x = c) := by
  classical
  let E : Finset (α × Fin c) := X ×ˢ Finset.univ
  let L := fun j => ((N j).comap (Prod.fst : α × Fin c → α)) ↾ (E : Set _)
  have hE : ∀ j, (L j).E = (E : Set _) := fun _ => rfl
  let _ : ∀ j, (L j).Finite := fun j => ⟨by rw [hE]; exact E.finite_toSet⟩
  have hcond : ∀ S ⊆ E, S.card ≤ ∑ j, rk (L j) (S : Set _) := by
    intro S hS
    let T := S.image Prod.fst
    have hTX : T ⊆ X :=
      Finset.image_subset_iff.mpr fun e he => (Finset.mem_product.mp (hS he)).1
    have hsize : S.card ≤ T.card * c := by
      have hsub : S ⊆ T ×ˢ (Finset.univ : Finset (Fin c)) :=
        fun e he => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
      simpa using Finset.card_le_card hsub
    refine (hsize.trans (hr T hTX)).trans (le_of_eq (Finset.sum_congr rfl ?_))
    intro j _
    dsimp [L]
    rw [rk_restrict_of_subset (Finset.coe_subset.mpr hS)]
    simp only [T, Finset.coe_image, rk, Matroid.eRk_comap]
  obtain ⟨J, hJ, hdis, hcover⟩ := (edmonds_matroid_partition E L hE).mpr hcond
  have hsub (j : Fin k) : J j ⊆ E :=
    Finset.coe_subset.mp (Matroid.restrict_indep_iff.mp (hJ j)).2
  have hinj (j : Fin k) : Set.InjOn Prod.fst (J j : Set (α × Fin c)) :=
    (Matroid.comap_indep_iff.mp (Matroid.restrict_indep_iff.mp (hJ j)).1).2
  refine ⟨fun j => (J j).image Prod.fst, ?_, ?_, ?_⟩
  · exact fun j => Finset.image_subset_iff.mpr
      fun e he => (Finset.mem_product.mp (hsub j he)).1
  · intro j
    rw [Finset.coe_image]
    exact (Matroid.comap_indep_iff.mp (Matroid.restrict_indep_iff.mp (hJ j)).1).1
  · intro x hx
    let w := fun e : α × Fin c => if e.1 = x then 1 else 0
    have heq (j : Fin k) :
        (if x ∈ (J j).image Prod.fst then 1 else 0) = ∑ e ∈ J j, w e := by
      calc
        _ = ∑ y ∈ (J j).image Prod.fst, if y = x then 1 else 0 := by simp
        _ = _ := Finset.sum_image (hinj j)
    unfold mult
    rw [Finset.sum_congr rfl (fun j _ => heq j), ← Finset.sum_biUnion
        (show (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint J from
          fun i _ j _ hij => hdis i j hij), hcover]
    dsimp only [E]
    rw [Finset.sum_product]
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [w]
    · intro y _ hy; simp [w,hy]

/-- Rank gain after contracting T, allowing overlap in the two arguments. -/
noncomputable def gain (M : Matroid α) (T V : Finset α) : ℕ :=
  rk M ((T : Set α) ∪ (V : Set α)) - rk M (T : Set α)

variable {M : Matroid α} [M.Finite] {D : Fin k → Finset α} {X : Finset α}

omit [DecidableEq α] in
lemma gain_add (M : Matroid α) [M.Finite] (T V : Finset α) :
    gain M T V + rk M (T : Set α) = rk M ((T : Set α) ∪ (V : Set α)) :=
  Nat.sub_add_cancel (rk_mono (M := M) Set.subset_union_left)

omit [DecidableEq α] in
lemma gain_le (M : Matroid α) [M.Finite] (T V : Finset α) :
    gain M T V ≤ rank M - rk M (T : Set α) :=
  Nat.sub_le_sub_right (rk_le_rank _) _

omit [DecidableEq α] in
lemma gain_mono (M : Matroid α) [M.Finite] (T : Finset α) {V W : Finset α} (h : V ⊆ W) :
    gain M T V ≤ gain M T W :=
  Nat.sub_le_sub_right (rk_mono (Set.union_subset_union (Set.Subset.refl _) (Finset.coe_subset.mpr h))) _

omit [DecidableEq α] in
lemma gain_base {V : Finset α} (T : Finset α) (h : M.IsBase (V : Set α)) :
    gain M T V = rank M - rk M (T : Set α) := by
  have hh := rk_mono (M := M)
    (Set.subset_union_right : (V : Set α) ⊆ (T : Set α) ∪ (V : Set α))
  rw [rk_eq_card_of_indep h.indep, card_eq_rank_of_isBase h] at hh
  exact le_antisymm (gain_le M T V) (Nat.sub_le_sub_right hh _)

omit [DecidableEq α] in
/-- The fill inequality expressed in the ranks of the column contractions.
Here k = s+c. -/
lemma fill_rank_iff {s : ℕ} (hs : s+c=k)
    (hX : M.IsBase (X : Set α))
    (hD : ∀ j, M.Indep (D j : Set α))
    (hd : ∀ j, Disjoint X (D j))
    (hsize : ∑ j, (D j).card = s * rank M)
    {T : Finset α} (hT : T ⊆ X) :
    s * (rank M - rk M (T : Set α)) ≤ ∑ j, gain M T (D j) ↔
    T.card * c ≤ ∑ j, rk (M ／ (D j : Set α)) (T : Set α) := by
  have hTind := hX.indep.subset (Finset.coe_subset.mpr hT)
  have hr := rk_eq_card_of_indep hTind
  have h1 : ∀ j, gain M T (D j) + rk M (T : Set α) =
      rk (M ／ (D j : Set α)) (T : Set α) + (D j).card := by
    intro j
    rw [gain_add, ← rk_eq_card_of_indep (hD j)]
    exact (rk_contract_add (M := M) (Finset.disjoint_coe.mpr
      ((hd j).mono_left hT))).symm
  have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h1 j)
  have hmul : k * rk M (T : Set α) = s * T.card + T.card * c := by
    rw [← hs, add_mul, hr, mul_comm c]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsize, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, hmul] at h2
  rw [Nat.mul_sub,hr]
  omega

/-- Incidence counting under an input rank bound (Lemma 2.1 of the manuscript). -/
theorem complete_iff {s : ℕ} (hs : s+c=k)
    (hX : M.IsBase (X : Set α))
    (hD : ∀ j, M.Indep (D j : Set α))
    (hd : ∀ j, Disjoint X (D j))
    (hsize : ∑ j, (D j).card = s * rank M) :
    (∃ V : Fin k → Finset α, (∀ j, V j ⊆ X) ∧
      (∀ x ∈ X, mult V x = c) ∧ (∀ j, M.IsBase ((V j : Set α) ∪ (D j : Set α)))) ↔
    ∀ T ⊆ X, s * (rank M - rk M (T : Set α)) ≤ ∑ j, gain M T (D j) := by
  classical
  constructor
  · rintro ⟨V, hsub, hm, hb⟩ T hT
    apply (fill_rank_iff hs hX hD hd hsize hT).mpr
    calc
      T.card * c = ∑ x ∈ T, mult V x := by
        rw [Finset.sum_congr rfl (show ∀ x ∈ T, mult V x = c from
          fun x hx => hm x (hT hx))]
        simp
      _ = ∑ j, (T ∩ V j).card := sum_mult V T
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have hj : (M ／ (D j : Set α)).Indep (V j : Set α) :=
          (hD j).contract_indep_iff.mpr
            ⟨Finset.disjoint_coe.mpr ((hd j).mono_left (hsub j)), (hb j).indep⟩
        have hp := hj.subset (Finset.coe_subset.mpr
          (Finset.inter_subset_right (s₁ := T)))
        rw [← rk_eq_card_of_indep hp]
        exact rk_mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  · intro h
    obtain ⟨V,hsub,hi,hm⟩ := partition_copies X (fun j => M ／ (D j : Set α)) c
      (fun _ hT => (fill_rank_iff hs hX hD hd hsize hT).mp (h _ hT))
    refine ⟨V,hsub,hm,?_⟩
    have hcard : ∑ j, (V j).card = rank M * c := by
      rw [← sum_mult_all hsub, Finset.sum_congr rfl hm]
      simp [card_eq_rank_of_isBase hX]
    have hind (j : Fin k) := ((hD j).contract_indep_iff.mp (hi j)).2
    have hu (j : Fin k) : rk M ((V j : Set α) ∪ (D j : Set α)) = (V j).card + (D j).card := by
      rw [← Finset.coe_union]
      exact (rk_eq_card_of_indep (M := M) (s := V j ∪ D j)
        (by simpa using hind j)).trans (Finset.card_union_of_disjoint
          ((hd j).mono_left (hsub j)))
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin k)), (V j).card + (D j).card ≤ rank M :=
      fun j _ => by rw [← hu]; apply rk_le_rank
    have heq : (∑ j, ((V j).card + (D j).card)) = ∑ _j : Fin k, rank M := by
      rw [Finset.sum_add_distrib, hcard, hsize, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← hs]; ring
    intro j
    apply (isBase_iff_indep_ncard ((V j).finite_toSet.union (D j).finite_toSet)).mpr
    exact ⟨hind j, by rw [← rk_eq_ncard_of_indep (hind j), hu]
                      exact (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ _)⟩

/-- Counting any maximal independent set in a subset S of a basis Q
of the uncontracted matroid, before extending it inside Q.
Every symbol has at least s occurrences and each member of S has
at least one further occurrence. -/
theorem cover_with_bonus {ι : Type*} [Fintype ι] {Q S T : Finset α} {V : ι → Finset α}
    (hQ : M.IsBase (Q : Set α)) (hSQ : S ⊆ Q) (hQT : Disjoint Q T)
    (hV : ∀ i, V i ⊆ Q) {s : ℕ}
    (hm : ∀ x ∈ Q, s + (if x ∈ S then 1 else 0) ≤ mult V x) :
    s * (rank M - rk M (T : Set α)) + gain M T S ≤ ∑ i, gain M T (V i) := by
  classical
  let C := M ／ (T : Set α)
  have hQr : (Q : Set α) ⊆ C.E := by
    intro x hx
    exact ⟨hQ.subset_ground hx, (Finset.disjoint_left.mp hQT hx)⟩
  have hgain (W : Finset α) (hw : W ⊆ Q) : gain M T W = rk C W := by
    have hgt := gain_add M T W
    rw [Set.union_comm] at hgt
    exact Nat.add_right_cancel (hgt.trans
      (rk_contract_add (M := M) (Finset.disjoint_coe.mpr (hQT.mono_left hw))).symm)
  obtain ⟨I, J, hI, hJ, hIJ⟩ :=
    C.exists_isBasis_subset_isBasis (Finset.coe_subset.mpr hSQ) hQr
  let F := hJ.indep.finite.toFinset
  have hF : (F : Set α) = J := by simp [F]
  have hFQ : F ⊆ Q := Finset.coe_subset.mp (hF ▸ hJ.subset : (F : Set α) ⊆ Q)
  have hcard : F.card = rank M - rk M (T : Set α) := by
    rw [← gain_base T hQ,hgain Q (fun _ h => h)]
    have ha := hJ.eRk_eq_eRk
    rw [← rk_coe, ← rk_coe] at ha
    have := (Nat.cast_inj (R := ℕ∞)).mp ha
    rw [← this, ← hF]
    exact (rk_eq_card_of_indep (hF ▸ hJ.indep : C.Indep (F : Set α))).symm
  have hIS : gain M T S ≤ (F ∩ S).card := by
    rw [hgain S hSQ]
    have ha := hI.eRk_eq_eRk
    rw [← rk_coe, ← rk_coe] at ha
    have := (Nat.cast_inj (R := ℕ∞)).mp ha
    rw [← this,rk_eq_ncard_of_indep hI.indep,← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (F ∩ S).finite_toSet
    rw [Finset.coe_inter,hF]
    exact Set.subset_inter hIJ hI.subset
  calc
    _ ≤ s * F.card + (F ∩ S).card := by rw [hcard]; exact Nat.add_le_add_left hIS _
    _ = ∑ x ∈ F, (s + (if x ∈ S then 1 else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm s,
        ← Finset.card_filter]
      exact congrArg (F.card * s + ·) (congrArg Finset.card (by ext x; simp))
    _ ≤ ∑ x ∈ F, mult V x := Finset.sum_le_sum fun x hx => hm x (hFQ hx)
    _ = ∑ i, (F ∩ V i).card := sum_mult V F
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : C.Indep (F : Set α) := by rw [hF]; exact hJ.indep
      rw [hgain _ (hV i), ← rk_eq_card_of_indep
        (hi.subset (Finset.coe_subset.mpr (Finset.inter_subset_left (s₂ := V i))))]
      exact rk_mono (Finset.coe_subset.mpr Finset.inter_subset_right)

/-- A family of subsets V of a basis Q with constant multiplicity s
can be completed from P so that every member of P is used k-s times. -/
theorem cover_complete {Q P : Finset α} (hQ : M.IsBase (Q : Set α)) (hP : M.IsBase (P : Set α))
    (hd : Disjoint Q P) (hV : ∀ j, D j ⊆ Q) {s : ℕ} (hs : s+c=k)
    (hm : ∀ x ∈ Q, mult D x = s) :
    ∃ V : Fin k → Finset α, (∀ j, V j ⊆ P) ∧
      (∀ x ∈ P, mult V x = c) ∧ (∀ j, M.IsBase ((V j : Set α) ∪ (D j : Set α))) := by
  have hsize : ∑ j, (D j).card = s * rank M := by
    rw [← sum_mult_all hV, Finset.sum_congr rfl hm]
    simp [card_eq_rank_of_isBase hQ,mul_comm]
  apply (complete_iff hs hP (fun j => hQ.indep.subset (Finset.coe_subset.mpr (hV j)))
    (fun j => hd.symm.mono_right (hV j)) hsize).mpr
  intro T ht
  have hu := cover_with_bonus (S := ∅) (s := s) hQ (Finset.empty_subset Q)
    (hd.mono_right ht) hV (fun x hx => by simp [hm x hx])
  exact le_trans (Nat.le_add_right _ _) hu

end RotaSeries.P06
