module
public import RotaSeries.P02.Weighted

/-!
# Equitable balancing within a prescribed group of columns

A minimum of the sum of the squared column weights is optimal for
every two-column move. The complementary group is balanced at the
same time and both groups retain their original occurrence sets.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {M : Matroid α} [M.Finite]
    {A B E : Finset α} {C : ι → Finset α} {i j : ι} {w : α → ℝ}

def replacePair (C : ι → Finset α) (i j : ι) (A B : Finset α) (k : ι) : Finset α :=
  if k = i then A else if k = j then B else C k

lemma replace_union (hij : i ≠ j) (hu : A ∪ B = C i ∪ C j)
    {L : Finset ι} (hl : i ∈ L ↔ j ∈ L) :
    L.biUnion (replacePair C i j A B) = L.biUnion C := by
  ext e
  have hx : e ∈ A ∨ e ∈ B ↔ e ∈ C i ∨ e ∈ C j := by rw [← mem_union, ← mem_union,hu]
  simp only [mem_biUnion,replacePair]
  constructor
  · rintro ⟨k,hk,h⟩
    split_ifs at h
    · subst k
      rcases hx.mp (Or.inl h) with hh|hh
      · exact ⟨i,hk,hh⟩
      · exact ⟨j,hl.mp hk,hh⟩
    · subst k
      rcases hx.mp (Or.inr h) with hh|hh
      · exact ⟨i,hl.mpr hk,hh⟩
      · exact ⟨j,hk,hh⟩
    · exact ⟨k,hk,h⟩
  · rintro ⟨k,hk,h⟩
    by_cases he : k = i ∨ k = j
    · have hi : i ∈ L := by rcases he with rfl|rfl; exact hk; exact hl.mpr hk
      have hm : e ∈ C i ∨ e ∈ C j := by rcases he with rfl|rfl; exact Or.inl h; exact Or.inr h
      rcases hx.mpr hm with ha|hb
      · exact ⟨i,hi,by simp [ha]⟩
      · exact ⟨j,hl.mp hi,by simp [hij.symm,hb]⟩
    · exact ⟨k,hk,by simp [not_or.mp he |>.1,not_or.mp he |>.2,h]⟩

lemma replace_disjoint (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (h : Blocks M (C i ∪ C j) A B) :
    Pairwise (fun l k => Disjoint (replacePair C i j A B l) (replacePair C i j A B k)) := by
  have hd (k : ι) (hki : k ≠ i) (hkj : k ≠ j) :
      Disjoint (C k) (C i ∪ C j) := disjoint_union_right.mpr ⟨hp hki,hp hkj⟩
  intro l k hlk
  unfold replacePair
  split_ifs <;> first
    | solve | subst_vars; contradiction
    | exact h.disj
    | exact h.disj.symm
    | exact (hd _ (by assumption) (by assumption)).mono_right h.left_sub
    | exact (hd _ (by assumption) (by assumption)).mono_right h.swap.left_sub
    | exact ((hd _ (by assumption) (by assumption)).mono_right h.left_sub).symm
    | exact ((hd _ (by assumption) (by assumption)).mono_right h.swap.left_sub).symm
    | exact hp hlk

variable [Fintype ι]

lemma pair_change (hij : i ≠ j) (f : Finset α → ℝ) :
    (∑ k, f (replacePair C i j A B k)) + f (C i) + f (C j) =
    (∑ k, f (C k)) + f A + f B := by
  have hj : j ∈ (univ : Finset ι).erase i := by simp [hij.symm]
  have he (g : ι → ℝ) : ∑ k, g k =
      (∑ k ∈ (univ.erase i).erase j, g k) + g j + g i := by
    rw [sum_erase_add _ _ hj, sum_erase_add _ _ (mem_univ _)]
  rw [he (fun k => f (replacePair C i j A B k)),he (fun k => f (C k))]
  have hh : ∑ k ∈ (univ.erase i).erase j, f (replacePair C i j A B k) =
      ∑ k ∈ (univ.erase i).erase j, f (C k) := by
    apply sum_congr rfl
    intro k hk
    simp [replacePair,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
  rw [hh]
  simp [replacePair,hij.symm]
  ring

/-- For any two-group partition of the indices, rebalance all bases
while preserving both pools. Taking J = univ recovers the usual
weighted equitability theorem. -/
theorem balance_pools (hC : ∀ i, M.IsBase (C i : Set α))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (J : Finset ι)
    (hw : ∀ e ∈ univ.biUnion C, 0 ≤ w e ∧ w e ≤ 1) :
    ∃ P : ι → Finset α,
      (∀ i, M.IsBase (P i : Set α)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      univ.biUnion P = univ.biUnion C ∧
      J.biUnion P = J.biUnion C ∧
      (univ \ J).biUnion P = (univ \ J).biUnion C ∧
      ∀ i j, (i ∈ J ↔ j ∈ J) → gap w (P i) (P j) ≤ 1 := by
  classical
  let E := univ.biUnion C
  let F := (Fintype.piFinset (fun _ : ι => E.powerset)).filter (fun P =>
      (∀ i, M.IsBase (P i : Set α)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      univ.biUnion P = E ∧
      J.biUnion P = J.biUnion C ∧
      (univ \ J).biUnion P = (univ \ J).biUnion C)
  have hsub {P : ι → Finset α} (hp : univ.biUnion P = E) :
      P ∈ Fintype.piFinset (fun _ : ι => E.powerset) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_powerset.mpr
    intro e he
    rw [← hp]
    exact mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have hn : F.Nonempty := ⟨C,mem_filter.mpr ⟨hsub rfl,hC,hd,rfl,rfl,rfl⟩⟩
  let f := fun A : Finset α => (∑ e ∈ A, w e)^2
  obtain ⟨P,hP,hmin⟩ := exists_min_image F (fun P => ∑ i, f (P i)) hn
  obtain ⟨_,hb,hp,hu,hJ,hK⟩ := mem_filter.mp hP
  refine ⟨P,hb,hp,hu,hJ,hK,?_⟩
  intro i j hij
  by_contra! hgap
  have hne : i ≠ j := fun h => by subst j; norm_num [gap] at hgap
  have hh : Blocks M (P i ∪ P j) (P i) (P j) := ⟨hb i,hb j,hp hne,rfl⟩
  have hs : P i ∪ P j ⊆ E := by
    rw [← hu]
    exact union_subset (fun e he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
      (fun e he => mem_biUnion.mpr ⟨j,mem_univ _,he⟩)
  obtain ⟨A,B,hab,hsmall⟩ := balance_pair hh (fun e he => hw e (hs he))
  let Q := replacePair P i j A B
  have hu' : univ.biUnion Q = E :=
    (replace_union hne hab.cover (by simp)).trans hu
  have hQ : Q ∈ F := by
    refine mem_filter.mpr ⟨hsub hu',?_, replace_disjoint hp hab,hu',
      (replace_union hne hab.cover hij).trans hJ,
      (replace_union hne hab.cover (by simpa using not_congr hij)).trans hK⟩
    intro k
    unfold Q replacePair
    split_ifs
    · exact hab.left
    · exact hab.right
    · exact hb k
  have minimizes : f (P i) + f (P j) ≤ f A + f B := by
    have hmin' : (∑ k, f (P k)) ≤ ∑ k, f (replacePair P i j A B k) := hmin Q hQ
    linarith only [pair_change (C:=P) (A:=A) (B:=B) hne f,hmin']
  have htotal : (∑ e ∈ A, w e) + (∑ e ∈ B, w e) =
      (∑ e ∈ P i, w e) + (∑ e ∈ P j, w e) := by
    rw [← sum_union hab.disj,hab.cover,sum_union (hp hne)]
  have smallsq : (gap w A B)^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    simpa using h
  have bigsq : 1 < (gap w (P i) (P j))^2 := by nlinarith
  unfold f at minimizes
  unfold gap at smallsq bigsq
  linarith only [smallsq,bigsq,minimizes,congrArg (fun u : ℝ => u^2) htotal]

lemma column_le (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    {L : Finset ι} (hi : i ∈ L) {x : ℝ}
    (hg : ∀ j ∈ L, gap w (C i) (C j) ≤ 1)
    (hmean : ∑ e ∈ L.biUnion C, w e ≤ (L.card : ℝ) * x) :
    ∑ e ∈ C i, w e ≤ x + 1 := by
  have h1 : (L.card : ℝ) * ((∑ e ∈ C i, w e) - 1) ≤ ∑ e ∈ L.biUnion C, w e := by
    rw [sum_biUnion (fun i _ j _ hij => hd hij), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    have h := hg j hj
    unfold gap at h
    linarith
  have hpos : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  exact sub_le_iff_le_add.mp (le_of_mul_le_mul_left (h1.trans hmean) hpos)

end RotaSeries.P02
