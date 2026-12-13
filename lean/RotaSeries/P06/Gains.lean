module
public import RotaSeries.P06.Blocks

/-! # Rank bounds from paired columns. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06

variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
  {X Y I Q : Finset α}

/-- The union of two columns is a basis. In every contraction their
total rank therefore pays for a basis and whatever they share. -/
lemma gain_pair (T : Finset α) (h : M.IsBase (↑(X ∪ Y : Finset α) : Set α))
    (hi : I ⊆ X) (hj : I ⊆ Y) :
    rank M - rk M (T : Set α) + gain M T I ≤ gain M T X + gain M T Y := by
  have hs := rk_submod (M := M) ((T : Set α) ∪ (X : Set α)) ((T : Set α) ∪ (Y : Set α))
  have hleft : (T : Set α) ∪ (I : Set α) ⊆
      ((T : Set α) ∪ (X : Set α)) ∩ ((T : Set α) ∪ (Y : Set α)) :=
    Set.subset_inter (Set.union_subset_union (Set.Subset.refl _) (Finset.coe_subset.mpr hi))
      (Set.union_subset_union (Set.Subset.refl _) (Finset.coe_subset.mpr hj))
  have hright : (↑(X ∪ Y : Finset α) : Set α) ⊆
      ((T : Set α) ∪ (X : Set α)) ∪ ((T : Set α) ∪ (Y : Set α)) := by
    rw [Finset.coe_union];exact Set.union_subset_union Set.subset_union_right Set.subset_union_right
  have h₁ := rk_mono (M := M) hleft
  have h₂ := rk_mono (M := M) hright
  rw [rk_eq_card_of_indep h.indep, card_eq_rank_of_isBase h] at h₂
  have hx := gain_add M T X
  have hy := gain_add M T Y
  have hi' := gain_add M T I
  have hu := rk_le_rank (M := M) (T : Set α)
  omega

lemma gain_single (T : Finset α) (h : M.IsBase (↑(X ∪ Y : Finset α) : Set α)) :
    rank M - rk M (T : Set α) ≤ gain M T X + gain M T Y := by
  have h' := gain_pair (I := ∅) T h (Finset.empty_subset X) (Finset.empty_subset Y)
  exact (Nat.le_add_right _ _).trans h'

/-- Split an even-sized finset into two disjoint halves. -/
lemma halves {m : ℕ} (h : X.card = 2*m) :
    ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = X ∧ A.card = m ∧ B.card = m := by
  obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq (s := X) (n := m) (by omega)
  refine ⟨A,X \ A,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hA,hc,?_⟩
  rw [Finset.card_sdiff_of_subset hA]
  omega

/-- Split H and V into two starts of sizes a,b, retaining I in both. -/
lemma pair_halves {a b c n : ℕ} (hn : n=a+b+c) (hac : a ≤ c) (hc : 2*c≤n)
    {H V I : Finset α} (hi : I ⊆ V) (hI : I.card = n-2*c) (hV : V.card = n-2*a)
    (hh : H.card=2*a) :
    ∃ A B C D : Finset α,
      Disjoint A B ∧ A ∪ B = H ∧ A.card=a ∧ B.card=a ∧
      C ∪ D = V ∧ C ∩ D = I ∧ C.card=b ∧ D.card=b := by
  obtain ⟨A,B,hdis,heq,ha,hb⟩ := halves hh
  have hsub : (V \ I).card = 2*(c-a) := by
    rw [Finset.card_sdiff_of_subset hi]; omega
  obtain ⟨F,G,hfg,he,cf,cg⟩ := halves hsub
  have hu : Disjoint I (F ∪ G) := by rw [he]; exact Finset.disjoint_sdiff
  obtain ⟨hif,hig⟩ := Finset.disjoint_union_right.mp hu
  refine ⟨A,B,I ∪ F,I ∪ G,hdis,heq,ha,hb,?_,?_,?_,?_⟩
  · rw [← Finset.union_assoc,Finset.union_right_comm I F I,Finset.union_idempotent,
      Finset.union_assoc,he,Finset.union_sdiff_of_subset hi]
  · ext x
    have h' : x ∈ F → x ∉ G := fun hx => Finset.disjoint_left.mp hfg hx
    simp only [Finset.mem_inter,Finset.mem_union]
    tauto
  · rw [Finset.card_union_of_disjoint hif];omega
  · rw [Finset.card_union_of_disjoint hig];omega

/-- Counting over a two-way disjoint union of the indexing types. -/
lemma mult_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → Finset α) (G : κ → Finset α)
    (x : α) : mult (Sum.elim F G) x = mult F x + mult G x := by
  unfold mult; rw [Fintype.sum_sum_type]; rfl

lemma mult_disjoint {ι : Type*} [Fintype ι] {F G H : ι → Finset α}
    (hd : ∀ i, Disjoint (F i) (G i)) (hu : ∀ i, F i ∪ G i = H i) (x : α) :
    mult F x + mult G x = mult H x := by
  unfold mult
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← hu i,Finset.mem_union]
  by_cases hx : x ∈ F i
  · simp [hx,Finset.disjoint_left.mp (hd i) hx]
  · simp [hx]

lemma mult_union_inter {ι : Type*} [Fintype ι] {F G H I : ι → Finset α}
    (hu : ∀ i, F i ∪ G i = H i) (hi : ∀ i, F i ∩ G i = I i) (x : α) :
    mult F x + mult G x = mult H x + mult I x := by
  unfold mult
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← hu i,← hi i,Finset.mem_union,Finset.mem_inter]
  by_cases hx : x ∈ F i <;> by_cases hy : x ∈ G i <;> simp [hx,hy]

end RotaSeries.P06
