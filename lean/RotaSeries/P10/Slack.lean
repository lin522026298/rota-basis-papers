module
public import RotaSeries.P10.Minors

/-! An integral substitute for the facet description. Minimize the sum,
over bases, of slack in a violated rank inequality. Disconnectedness
of either minor splits the slack into two strictly positive parts. -/
@[expose] public section
namespace RotaSeries.P10
open Finset Matroid RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
variable {A B C E P : Finset α}

def NoSep (M : Matroid α) : Prop :=
  ∀ X : Set α, IsSeparator M X → X = ∅ ∨ X = M.E

noncomputable def slack (M : Matroid α) [M.Finite] (A P : Finset α) : ℤ :=
  (rk M A : ℤ) - (P ∩ A).card

noncomputable def bases (M : Matroid α) (E : Finset α) : Finset (Finset α) := by
  classical
  exact E.powerset.filter (fun P => M.IsBase (P : Set α))

omit [M.Finite] [DecidableEq α] in
lemma in_bases : P ∈ bases M E ↔ P ⊆ E ∧ M.IsBase (P : Set α) := by
  classical
  simp [bases]

noncomputable def weight (M : Matroid α) [M.Finite] (E A : Finset α) : ℤ :=
  ∑ P ∈ bases M E, slack M A P

lemma slack_nonneg (hp : M.IsBase (P : Set α)) (A : Finset α) : 0 ≤ slack M A P := by
  have le : (P ∩ A).card ≤ rk M A := by
    rw [← rk_eq_card_of_indep (hp.indep.subset (coe_subset.mpr (inter_subset_left (s₂:=A))))]
    exact rk_mono (coe_subset.mpr inter_subset_right)
  unfold slack
  omega

lemma slack_add (M : Matroid α) [M.Finite] (A B P : Finset α)
    (h : rk M A + rk M B = rk M (A ∩ B : Finset α) + rk M (A ∪ B : Finset α)) :
    slack M A P + slack M B P =
    slack M (A ∩ B) P + slack M (A ∪ B) P := by
  have hc := card_union_add_card_inter (P ∩ A) (P ∩ B)
  rw [← inter_union_distrib_left, show P ∩ A ∩ (P ∩ B) = P ∩ (A ∩ B) by
    ext; simp only [mem_inter]; tauto] at hc
  unfold slack
  omega

lemma slack_full (he : (E : Set α) = M.E) (hp : P ⊆ E) (hc : P.card = rank M) :
    slack M E P = 0 := by
  simp [slack,inter_eq_left.mpr hp,he,hc,rank]

lemma weight_pos (he : (E : Set α) = M.E) (hn : NoSep M) (ha : A ⊆ E)
    (h1 : A ≠ ∅) (h2 : A ≠ E) : 0 < weight M E A := by
  apply sum_pos' (fun P hp => slack_nonneg (in_bases.mp hp).2 A)
  have ae : (A : Set α) ⊆ M.E := he ▸ coe_subset.mpr ha
  have gap : rank M < rk M A + rk M (M.E \ A) := by
    apply lt_of_le_of_ne (rk_add_rk_compl_ge ae)
    intro eq
    rcases hn A ⟨ae,eq.symm⟩ with z|z
    · exact h1 (coe_injective (by rw [z,coe_empty]))
    exact h2 (coe_injective (z.trans he.symm))
  obtain ⟨I,hi⟩ := M.exists_isBasis (M.E \ A) Set.sdiff_subset
  obtain ⟨B,hb,ib⟩ := hi.indep.exists_isBase_superset
  have bf := hb.indep.finite
  let P := bf.toFinset
  have eq : (P : Set α) = B := bf.coe_toFinset
  have ps : P ⊆ E := coe_subset.mp (by rw [eq,he]; exact hb.subset_ground)
  have pb : M.IsBase (P : Set α) := eq.symm ▸ hb
  refine ⟨P,in_bases.mpr ⟨ps,pb⟩,?_⟩
  have sub : I ⊆ ((P \ A : Finset α) : Set α) := by
    rw [coe_sdiff,eq]
    exact fun i h => ⟨ib h,(hi.subset h).2⟩
  have hc := Set.ncard_le_ncard sub (P \ A).finite_toSet
  rw [Set.ncard_coe_finset,
     ((isBasis_iff_indep_ncard hi.indep.finite hi.subset Set.sdiff_subset).mp hi).2] at hc
  have hpa := card_sdiff_add_card_inter P A
  have hpr := card_eq_rank_of_isBase pb
  unfold slack
  omega

def Cut (M : Matroid α) (E A : Finset α) : Prop :=
  A ⊆ E ∧ A ≠ ∅ ∧ A ≠ E ∧ NoSep (M ↾ (A : Set α)) ∧ NoSep (M ／ (A : Set α))

lemma minimal_splitting (he : (E : Set α) = M.E) (hn : NoSep M)
    (hp : P ⊆ E) (hc : P.card = rank M) (bad : slack M A P < 0)
    (least : ∀ D ⊆ E, slack M D P < 0 → weight M E A ≤ weight M E D)
    (hb : B ⊆ E) (hb' : B ≠ ∅) (hb'' : B ≠ E)
    (hd : C ⊆ E) (hd' : C ≠ ∅) (hd'' : C ≠ E)
    (split : ∀ T ⊆ E, T.card = rank M → slack M A T = slack M B T + slack M C T) :
    False := by
  have wb := weight_pos he hn hb hb' hb''
  have wc := weight_pos he hn hd hd' hd''
  have eq : weight M E A = weight M E B + weight M E C := by
    unfold weight
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    exact split T (in_bases.mp ht).1 (card_eq_rank_of_isBase (in_bases.mp ht).2)
  rw [split P hp hc] at bad
  by_cases e : slack M B P < 0
  · have := least _ hb e
    omega
  have := least _ hd (by omega)
  omega


lemma sep_finite (he : (E : Set α) = M.E) (h : ¬ NoSep M) :
    ∃ B ⊆ E, B ≠ ∅ ∧ E \ B ≠ ∅ ∧ rk M B + rk M (E \ B : Finset α) = rank M := by
  unfold NoSep at h
  push Not at h
  obtain ⟨X,hx,hn,hne⟩ := h
  let B := (M.ground_finite.subset hx.1).toFinset
  have eq : (B : Set α) = X := Set.Finite.coe_toFinset _
  have hb : B ⊆ E := coe_subset.mp (by rw [eq,he];exact hx.1)
  refine ⟨B,hb,?_,?_,?_⟩
  · intro e
    exact hn.ne_empty (by rw [← eq,e,coe_empty])
  · intro e
    exact hne (by rw [← eq,← he,Subset.antisymm hb (sdiff_eq_empty_iff_subset.mp e)])
  rw [coe_sdiff,eq,he]
  exact hx.2

lemma minimum_cut (he : (E : Set α) = M.E) (hn : NoSep M)
    (ha : A ⊆ E) (hp : P ⊆ E) (hc : P.card = rank M) (bad : slack M A P < 0)
    (least : ∀ D ⊆ E, slack M D P < 0 → weight M E A ≤ weight M E D) : Cut M E A := by
  have h0 : A ≠ ∅ := by
    rintro rfl
    simp [slack] at bad
  have h1 : A ≠ E := by
    rintro rfl
    rw [slack_full he hp hc] at bad
    omega
  refine ⟨ha,h0,h1,?_,?_⟩
  · let : (M ↾ (A : Set α)).Finite := finite_restrict _ A.finite_toSet
    by_contra hh
    obtain ⟨B,hb,b0,c0,r⟩ := sep_finite (M:= M ↾ (A : Set α)) (E:=A) rfl hh
    rw [rk_restrict_of_subset (coe_subset.mpr hb),
      rk_restrict_of_subset (coe_subset.mpr sdiff_subset),rank_restrict] at r
    have s : ∀ D ⊆ A, D ≠ E := fun D hd e => h1 (Subset.antisymm ha (e ▸ hd))
    refine minimal_splitting he hn hp hc bad least (hb.trans ha) b0 (s _ hb)
      (sdiff_subset.trans ha) c0 (s _ sdiff_subset) ?_
    intro T _ _
    have hu : B ∪ (A \ B) = A := by ext x; simp only [mem_union,mem_sdiff];grind
    have hd : B ∩ (A \ B) = ∅ := by ext; simp
    have h := slack_add M B (A \ B) T (by rw [hu,hd,coe_empty]; simpa [rk] using r)
    rw [hu,hd] at h
    simpa [slack,rk] using h.symm
  · by_contra hh
    obtain ⟨B,hb,b0,c0,r⟩ := sep_finite (M:=M ／ (A : Set α)) (E:=E \ A)
      (by rw [coe_sdiff,he,contract_ground]) hh
    let C := (E \ A) \ B
    have sub : C ⊆ E \ A := sdiff_subset
    have b1 : B ⊆ E := hb.trans sdiff_subset
    have c1 : C ⊆ E := sub.trans sdiff_subset
    have hdis : Disjoint B A := disjoint_left.mpr fun x h => (mem_sdiff.mp (hb h)).2
    have hdis' : Disjoint C A := disjoint_left.mpr fun x h => (mem_sdiff.mp (sub h)).2
    have hbc : Disjoint C B := disjoint_left.mpr fun x h => (mem_sdiff.mp h).2
    have hb' : B ∪ A ≠ E := by
      intro z
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr c0
      have h := c1 hx
      rw [← z] at h
      exact (mem_union.mp h).elim (disjoint_left.mp hbc hx) (disjoint_left.mp hdis' hx)
    have hc' : C ∪ A ≠ E := by
      intro z
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr b0
      have h := b1 hx
      rw [← z] at h
      exact (mem_union.mp h).elim (disjoint_left.mp hbc.symm hx) (disjoint_left.mp hdis hx)
    have un : (B ∪ A) ∪ (C ∪ A) = E := by
      refine Subset.antisymm (union_subset (union_subset b1 ha) (union_subset c1 ha)) ?_
      intro x hx
      simp only [C,mem_union,mem_sdiff]
      tauto
    have it : (B ∪ A) ∩ (C ∪ A) = A := by
      ext x
      simp only [C,mem_inter,mem_union,mem_sdiff]
      tauto
    have r1 := rk_contract_add (M:=M) (disjoint_coe.mpr hdis)
    have r2 := rk_contract_add (M:=M) (disjoint_coe.mpr hdis')
    have r3 := rank_contract_add (M:=M) (A : Set α)
    change rk (M ／ (A : Set α)) B + rk (M ／ (A : Set α)) C = _ at r
    refine minimal_splitting he hn hp hc bad least (union_subset b1 ha)
      (fun z => b0 (Subset.antisymm (by rw [← z]; exact subset_union_left) (empty_subset _))) hb'
      (union_subset c1 ha) (fun z => c0 (Subset.antisymm (by rw [← z]; exact subset_union_left) (empty_subset _))) hc' ?_
    intro T ht htc
    have hz := slack_add M (B ∪ A) (C ∪ A) T (by
      rw [it,un,coe_union,coe_union,he]
      rw [rk_ground]
      omega)
    rw [it,un,slack_full he ht htc,add_zero] at hz
    exact hz.symm


noncomputable def cuts (M : Matroid α) (E : Finset α) : Finset (Finset α) := by
  classical
  exact E.powerset.filter (Cut M E)

omit [M.Finite] [DecidableEq α] in
lemma mem_cuts : A ∈ cuts M E ↔ Cut M E A := by
  classical
  simp only [cuts,mem_filter,mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

/-- Every nonbase of the correct size violates a connected-minor cut.
No polyhedral representation theorem is needed. -/
theorem rank_presentation (he : (E : Set α) = M.E) (hn : NoSep M) :
    Presented E (fun B => M.IsBase (B : Set α)) (rank M) (cuts M E)
      (fun A => rk M A) := by
  classical
  intro P hp
  constructor
  · intro hb
    refine ⟨card_eq_rank_of_isBase hb,?_⟩
    intro A _
    change (P ∩ A).card ≤ rk M A
    have h := slack_nonneg hb A
    unfold slack at h
    omega
  rintro ⟨hc,hcut⟩
  have hp' : (P : Set α) ⊆ M.E := he ▸ coe_subset.mpr hp
  refine (isBase_iff_indep_ncard P.finite_toSet).mpr ⟨?_,by simpa using hc⟩
  refine (indep_iff_rk_eq_ncard P.finite_toSet hp').mpr ?_
  rw [Set.ncard_coe_finset]
  by_contra hbad
  have lt : rk M P < P.card := lt_of_le_of_ne (rk_le_card P) hbad
  let D := E.powerset.filter (fun A => slack M A P < 0)
  have pd : P ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr hp,?_⟩
    rw [slack,inter_self]; omega
  obtain ⟨A,hA,least⟩ := exists_min_image D (weight M E) ⟨P,pd⟩
  obtain ⟨ha,bad⟩ := mem_filter.mp hA
  have c := minimum_cut he hn (mem_powerset.mp ha) hp hc bad
    (fun B hb h => least B (mem_filter.mpr ⟨mem_powerset.mpr hb,h⟩))
  have good : (P ∩ A).card ≤ rk M A := hcut A (mem_cuts.mpr c)
  unfold slack at bad
  omega
end RotaSeries.P10
