module

public import RotaSeries.P07.Singleton

/-! A capacity cut for prescribed columns. The cut may be chosen after
seeing the rows. We also treat the cut of elements with one or two
occurrences and give a uniform bound for pairwise disjoint blocks. -/

@[expose] public section
noncomputable section

namespace RotaSeries.P07.Singleton

open Finset
open scoped Classical

variable {X E : Type*} [Fintype X] [Fintype E] [DecidableEq E]
variable {w : X → ℝ} {n k : ℕ}


def rowsOf (B : Fin n → Finset E) (e : E) : Finset (Fin n) :=
  univ.filter (fun i => e ∈ B i)

def demand (B : Fin n → Finset E) (H : Finset E) : ℕ :=
  ∑ e ∈ H, (rowsOf B e).card

def available (B : Fin n → Finset E) (H : Finset E) : Finset (Fin n × Fin n) :=
  H.biUnion (fun e => (rowsOf B e).offDiag)

omit [Fintype E] in
/-- Any subset H of symbols gives a cut. Each position outside the cut
is either an error or one of the n cells on the permuted diagonal. -/
theorem capacity_cut (B : Fin n → Finset E) (cell : Fin n → Fin n → E)
    (hrow : ∀ i, univ.image (cell i) = B i) (σ : Equiv.Perm (Fin n)) (H : Finset E) :
    demand B H ≤ errors B id cell σ + n + (available B H).card := by
  let c : Fin n × Fin n → E := fun p => cell p.1 p.2
  let P := univ.filter (fun p => c p ∈ H)
  let bad := univ.filter (fun p : Fin n × Fin n => c p ∉ B (σ p.2))
  let diag := univ.image (fun j => (σ j,j))
  let perm : Fin n × Fin n → Fin n × Fin n := fun p => (p.1,σ.symm p.2)
  have hc : demand B H ≤ P.card := by
    unfold P demand
    rw [← sum_card_fiberwise_eq_card_filter]
    apply sum_le_sum
    intro e _
    let F := univ.filter (fun p => c p = e)
    have hf : rowsOf B e ⊆ F.image Prod.fst := by
      intro i hi
      have he := (mem_filter.mp hi).2
      rw [← hrow i] at he
      obtain ⟨j,_,hj⟩ := mem_image.mp he
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    exact (card_le_card hf).trans card_image_le
  have hs : P ⊆ (bad ∪ diag) ∪ (available B H).image perm := by
    rintro ⟨i,j⟩ h
    have he : cell i j ∈ H := (mem_filter.mp h).2
    by_cases hbad : cell i j ∉ B (σ j)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hbad⟩))
    by_cases hd : i = σ j
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨j,mem_univ _,Prod.ext hd.symm rfl⟩))
    have h₁ : cell i j ∈ B i := by
      rw [← hrow i]
      exact mem_image_of_mem _ (mem_univ j)
    have h₂ : cell i j ∈ B (σ j) := not_not.mp hbad
    refine mem_union_right _ (mem_image.mpr ⟨(i,σ j),?_,by simp [perm]⟩)
    exact mem_biUnion.mpr ⟨cell i j,he,mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩,hd⟩⟩
  have hd : diag.card ≤ n := card_image_le.trans (by simp)
  exact (hc.trans (card_le_card hs)).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hd _)) card_image_le))

omit [Fintype E] in
/-- For rows that are equal or disjoint the number of correct cells
is exactly the sum of the squares of the multiplicities. This is an
identity for every row ordering and every permutation of the columns. -/
theorem block_identity (B : Fin n → Finset E) (cell : Fin n → Fin n → E)
    (hrow : ∀ i, univ.image (cell i) = B i) (σ : Equiv.Perm (Fin n))
    (blocks : ∀ i j, B i = B j ∨ Disjoint (B i) (B j)) :
    errors B id cell σ + ∑ i, (univ.filter (fun j => B i = B j)).card = n^2 := by
  have hm (i j : Fin n) : cell i j ∈ B i := by
    rw [← hrow i]
    exact mem_image_of_mem _ (mem_univ j)
  have he (i j : Fin n) : cell i j ∈ B (σ j) ↔ B i = B (σ j) := by
    constructor
    · intro h
      exact (blocks i (σ j)).resolve_right (fun d => disjoint_left.mp d (hm i j) h)
    · intro h
      rw [← h]
      exact hm i j
  unfold errors
  rw [card_filter, ← univ_product_univ, sum_product]
  simp only [id_eq, he, card_filter]
  rw [← sum_add_distrib]
  have heq (i : Fin n) :
      (∑ j, if ¬ B i = B (σ j) then 1 else 0) +
      (∑ j, if B i = B j then 1 else 0) = n := by
    rw [← Equiv.sum_comp σ (fun j => if B i = B j then (1:ℕ) else 0), ← sum_add_distrib]
    calc
      _ = ∑ _j : Fin n, 1 := by
        apply sum_congr rfl
        intro j _
        by_cases h : B i = B (σ j) <;> simp [h]
      _ = _ := by simp
  simp only [heq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq]

omit [Fintype E] in
/-- Even rank: n/2 disjoint paths repeated twice. -/
theorem paired_rows (B : Fin n → Finset E) (cell : Fin n → Fin n → E)
    (hrow : ∀ i, univ.image (cell i) = B i) (σ : Equiv.Perm (Fin n))
    (blocks : ∀ i j, B i = B j ∨ Disjoint (B i) (B j))
    (pairs : ∀ i, (univ.filter (fun j => B i = B j)).card = 2) :
    errors B id cell σ = n^2 - 2*n := by
  have h := block_identity B cell hrow σ blocks
  simp only [pairs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

omit [Fintype E] in
/-- Odd rank: a single exceptional path and (n−1)/2 disjoint pairs. -/
theorem paired_rows_one_exception (B : Fin n → Finset E) (cell : Fin n → Fin n → E)
    (hrow : ∀ i, univ.image (cell i) = B i) (σ : Equiv.Perm (Fin n))
    (blocks : ∀ i j, B i = B j ∨ Disjoint (B i) (B j))
    (a : Fin n)
    (pairs : ∀ i, (univ.filter (fun j => B i = B j)).card = if i = a then 1 else 2) :
    errors B id cell σ = (n-1)^2 := by
  have h := block_identity B cell hrow σ blocks
  have hs : (∑ i : Fin n, if i = a then (1:ℕ) else 2) + 1 = 2*n := by
    have hone : (1:ℕ) = ∑ i : Fin n, if i = a then (1:ℕ) else 0 := by simp
    conv_lhs => rhs; rw [hone]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, 2 := by
        apply sum_congr rfl
        intro i _
        by_cases hia : i = a <;> simp [hia]
      _ = _ := by simp [mul_comm]
  simp only [pairs] at h
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hp : (n-1)^2 + 2*n = n^2+1 := by
    cases n with
    | zero => omega
    | succ m => rw [Nat.succ_sub_one]; ring
  omega


def small (B : Fin n → Finset E) : Finset E :=
  univ.filter (fun e => (rowsOf B e).card ≤ 2)

def score (B : Fin n → Finset E) (H : Finset E) : ℝ :=
  (demand B H : ℝ) - (available B H).card

def pairScore (B : Fin n → Finset E) : ℝ := score B (small B)

/-- One symbol on at most two rows needs at least as many positions
as the number of off-diagonal positions it makes available. -/
theorem small_cost (B : Fin n → Finset E) (T : Finset E) (ht : T ⊆ small B) :
    (available B T).card ≤ demand B T ∧ demand B T ≤ 2*T.card := by
  constructor
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro e he
    have hle := (mem_filter.mp (ht he)).2
    rw [offDiag_card]
    have hm := Nat.mul_le_mul_left (rowsOf B e).card hle
    omega
  · unfold demand
    have := sum_le_card_nsmul T (fun e => (rowsOf B e).card) 2
      (fun e he => (mem_filter.mp (ht he)).2)
    simpa [mul_comm] using this

theorem score_sandwich (B : Fin n → Finset E) (H : Finset E) (hs : H ⊆ small B) :
    score B H ≤ pairScore B ∧
      pairScore B ≤ score B H + 2 * (((small B \ H).card) : ℝ) := by
  let T := small B \ H
  have ht : T ⊆ small B := sdiff_subset
  have hu : H ∪ T = small B := union_sdiff_of_subset hs
  have hd : Disjoint H T := disjoint_sdiff_self_right
  have hm : demand B (small B) = demand B H + demand B T := by
    rw [← hu, demand, sum_union hd]
    rfl
  have ha : (available B H).card ≤ (available B (small B)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨e,hs he,hp⟩
  have hb : (available B (small B)).card ≤ (available B H).card + (available B T).card := by
    rw [← hu, available, union_biUnion]
    exact card_union_le _ _
  obtain ⟨hc,hd'⟩ := small_cost B T ht
  have ha' : ((available B H).card : ℝ) ≤ (available B (small B)).card := by exact_mod_cast ha
  have hb' : ((available B (small B)).card : ℝ) ≤ (available B H).card + (demand B T : ℝ) := by
    exact_mod_cast hb.trans (Nat.add_le_add_left hc _)
  have hc' : (demand B T : ℝ) ≤ 2*(T.card:ℝ) := by exact_mod_cast hd'
  unfold pairScore score
  rw [hm, Nat.cast_add]
  change _ ∧ _ ≤ _ + 2*(T.card:ℝ)
  constructor <;> linarith

omit [Fintype E] in
theorem score_agree (B C : Fin n → Finset E) (H : Finset E)
    (h : ∀ e ∈ H, rowsOf B e = rowsOf C e) : score B H = score C H := by
  have hd : demand B H = demand C H := sum_congr rfl (fun e he => congrArg card (h e he))
  have ha : available B H = available C H := by
    ext p
    simp only [available, mem_biUnion]
    constructor <;> rintro ⟨e,he,hp⟩
    · exact ⟨e,he,by rw [← h e he]; exact hp⟩
    · exact ⟨e,he,by rw [h e he]; exact hp⟩
  simp only [score, hd, ha]

theorem pairScore_change (B C : Fin n → Finset E) (i : Fin n)
    (hb : (B i).card = k) (hc : (C i).card = k)
    (h : ∀ j, j ≠ i → B j = C j) :
    pairScore B ≤ pairScore C + 4 * k := by
  let D := B i ∪ C i
  let H := small B \ D
  have agree : ∀ e ∈ H, rowsOf B e = rowsOf C e := by
    intro e he
    have hd := (mem_sdiff.mp he).2
    simp only [D, mem_union, not_or] at hd
    ext j
    by_cases hj : j = i
    · simp [rowsOf,hj,hd.1,hd.2]
    · simp [rowsOf,h j hj]
  have hs : H ⊆ small C := by
    intro e he
    have hh := (mem_sdiff.mp he).1
    simpa only [small, mem_filter, agree e he] using hh
  have hcard : (small B \ H).card ≤ 2*k := by
    have hsub : small B \ H ⊆ D := by
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      by_contra hn'
      exact hn (mem_sdiff.mpr ⟨he,hn'⟩)
    apply (card_le_card hsub).trans
    have := card_union_le (B i) (C i)
    rw [hb,hc,← two_mul] at this
    exact this
  have hupper := (score_sandwich B H sdiff_subset).2
  rw [score_agree B C H agree] at hupper
  have hlower := (score_sandwich C H hs).1
  have hcard' : ((small B \ H).card : ℝ) ≤ 2*k := by exact_mod_cast hcard
  linarith

/-- Concentration about the expected cut surplus counts collisions
between pairs of rows, in addition to the singleton obstruction. -/
theorem variance_pairScore (hw : Law w) (s : X → Finset E)
    (hk : ∀ x, (s x).card = k) (n : ℕ) :
    variance (iid w n) (fun u => pairScore (s ∘ u)) ≤ 16 * n * (k:ℝ)^2 := by
  apply le_trans (variance_iid hw (4*k) _ _)
  · exact le_of_eq (by ring)
  · intro i u v huv
    exact pairScore_change (s ∘ u) (s ∘ v) i (hk _) (hk _) (fun j hj =>
      congrArg s (huv j hj))

theorem pair_obstruction (hw : Law w) (s : X → Finset E)
    (hn : 0 < n) (hk : ∀ x, (s x).card = n)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := avg (iid w n) (fun u => pairScore (s ∘ u))
    ∑ u ∈ shortfall s n (μ - ε * n^2 - n), iid w n u ≤ 16 / (ε^2 * n) := by
  intro μ
  let S := shortfall s n (μ - ε * n^2 - n)
  have hs : ∀ u ∈ S, pairScore (s ∘ u) + ε * (n:ℝ)^2 ≤ μ := by
    intro u hu
    obtain ⟨_,cell,σ,hrow,hb⟩ := mem_filter.mp hu
    have hc := capacity_cut (s ∘ u) cell hrow σ (small (s ∘ u))
    have hc' : (demand (s ∘ u) (small (s ∘ u)) : ℝ) ≤
        (errors s u cell σ : ℝ) + n + ((available (s ∘ u) (small (s ∘ u))).card : ℝ) := by
      exact_mod_cast hc
    unfold pairScore score
    linarith
  have ht := (lower_tail (hw.iid n) (fun u => pairScore (s ∘ u)) S (by positivity) hs).trans
    (variance_pairScore hw s hk n)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  change (∑ u ∈ S, iid w n u) * (ε^2 * n) * _ ≤ _
  linarith

end RotaSeries.P07.Singleton
