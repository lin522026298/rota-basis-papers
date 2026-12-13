module
public import RotaSeries.P02.Exchange

/-!
# Weighted balancing of bases

We prove the equitability assertion of Bérczi, Liu, Reis and Tarnawski
(arXiv:2608.13983, Theorem 1). For two complementary bases, cap the
weights successively at their distinct values, from largest to smallest.
If every gap is greater than one in absolute value, all orientations of
the gaps persist when the cap is lowered. This is impossible at the
last value, when the weights are constant. The proof needs no LP duality.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {M : Matroid α} [M.Finite]
    {B D S E : Finset α} {w : α → ℝ} {a b : ℝ}

def gap (w : α → ℝ) (B D : Finset α) : ℝ :=
  (∑ e ∈ B, w e) - ∑ e ∈ D, w e

lemma Blocks.left_sub (h : Blocks M E B D) : B ⊆ E := h.cover ▸ subset_union_left

lemma Blocks.gap_sum (h : Blocks M E B D) (w : α → ℝ) :
    gap w B D = 2 * (∑ e ∈ B, w e) - ∑ e ∈ E, w e := by
  rw [← h.cover, sum_union h.disj, gap]
  ring

lemma sum_split (w : α → ℝ) (B S : Finset α) (h : ∀ e ∈ B ∩ S, w e = a) :
    (∑ e ∈ B, w e) = (∑ e ∈ B \ S, w e) + ((B ∩ S).card : ℝ) * a := by
  rw [← nsmul_eq_mul,← sum_const,← sum_congr rfl h]
  rw [← sum_union (Finset.disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2))]
  congr 1
  ext e
  simp

lemma step_gap {B' D' : Finset α} {t : α} (h : Blocks M E B D) (h' : Blocks M E B' D')
    (ht : t ∈ D \ S) (hl : B' ⊆ insert t (B ∪ S)) (hr : D' ⊆ (D ∪ S).erase t) :
    (B' ∩ S).card + 1 = (B ∩ S).card ∧
      ∀ w : α → ℝ, ∀ c : ℝ, (∀ e ∈ S, w e = c) →
        gap w B' D' = gap w B D - 2*(c - w t) := by
  obtain ⟨htD,htS⟩ := mem_sdiff.mp ht
  have htB := Finset.disjoint_left.mp h.disj.symm htD
  have he : B' \ S = insert t (B \ S) := by
    have hu := h.cover.trans h'.cover.symm
    have hd := Finset.disjoint_left.mp h.disj
    ext e
    simp only [Finset.subset_iff,mem_insert,mem_union,mem_erase,mem_sdiff] at hl hr ⊢
    have he' : e ∈ B ∨ e ∈ D ↔ e ∈ B' ∨ e ∈ D' := by
      rw [← mem_union, ← mem_union,hu]
    by_cases hB : e ∈ B
    · have := hd hB
      grind only
    · grind only
  have hc := card_sdiff_add_card_inter B' S
  rw [he,card_insert_of_notMem (by simp [htB])] at hc
  have hh := card_sdiff_add_card_inter B S
  have hh' := (card_eq_rank_of_isBase h.left).trans (card_eq_rank_of_isBase h'.left).symm
  have hh'' : (B' ∩ S).card + 1 = (B ∩ S).card := by omega
  refine ⟨hh'',?_⟩
  intro w c hw
  rw [h'.gap_sum, h.gap_sum,
    sum_split w B' S (a:=c) (fun e he => hw _ (mem_inter.mp he).2),
    sum_split w B S (a:=c) (fun e he => hw _ (mem_inter.mp he).2),
    he, sum_insert (by simp [htB]), ← hh'']
  push_cast
  ring

def cap (w : α → ℝ) (a : ℝ) (e : α) : ℝ := min a (w e)

lemma cap_sum (B : Finset α) (hB : B ⊆ E) (hS : S = E.filter (fun e => a ≤ w e))
    (hle : b ≤ a) (hnext : ∀ e ∈ E, w e < a → w e ≤ b) :
    (∑ e ∈ B, cap w a e) =
      (∑ e ∈ B, cap w b e) + ((B ∩ S).card : ℝ) * (a-b) := by
  have h1 : ∀ e ∈ S, a ≤ w e := by
    intro e he
    rw [hS] at he
    exact (mem_filter.mp he).2
  rw [sum_split (cap w a) B S (a:=a)
      (fun e he => min_eq_left (h1 e (mem_inter.mp he).2)),
      sum_split (cap w b) B S (a:=b)
      (fun e he => min_eq_left (hle.trans (h1 e (mem_inter.mp he).2)))]
  have he : ∑ e ∈ B \ S, cap w a e = ∑ e ∈ B \ S, cap w b e := by
    apply sum_congr rfl
    intro e he
    obtain ⟨h,hnot⟩ := mem_sdiff.mp he
    have hw : w e < a := lt_of_not_ge (fun hg => hnot (by rw [hS]; exact mem_filter.mpr ⟨hB h,hg⟩))
    exact (min_eq_right hw.le).trans (min_eq_right (hnext e (hB h) hw)).symm
  rw [he]
  ring

def Separated (M : Matroid α) (E : Finset α) (w : α → ℝ) : Prop :=
  ∀ B D, Blocks M E B D → 1 < |gap w B D|

lemma lower_cap (h : Blocks M E B D) (hw : ∀ e ∈ E, 0 ≤ w e)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b ≤ a)
    (hnext : ∀ e ∈ E, w e < a → w e ≤ b) (hsep : Separated M E (cap w a))
    (hpos : 1 < gap (cap w a) B D) : 1 < gap (cap w b) B D := by
  let S := E.filter (fun e => a ≤ w e)
  have hs : ∀ e ∈ S, a ≤ w e := fun e he => (mem_filter.mp he).2
  induction hnum : (B ∩ S).card using Nat.strong_induction_on generalizing B D with
  | ind k ih =>
    by_cases hc : (B ∩ S).card ≤ (D ∩ S).card
    · unfold gap at hpos ⊢
      rw [cap_sum B h.left_sub rfl hb hnext, cap_sum D h.swap.left_sub rfl hb hnext] at hpos
      have hle : ((B ∩ S).card : ℝ) ≤ (D ∩ S).card := by exact_mod_cast hc
      have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hb)
      change (∑ e ∈ B, cap w b e) + ((B ∩ S).card : ℝ) * (a-b) -
             ((∑ e ∈ D, cap w b e) + ((D ∩ S).card : ℝ) * (a-b)) > 1 at hpos
      linarith
    · obtain ⟨t,ht,B',D',h',hl,hr⟩ := exchange_through h (lt_of_not_ge hc)
      obtain ⟨hcard,hsum⟩ := step_gap h h' ht hl hr
      have hstep := hsum (cap w a) a (fun e he => min_eq_left (hs e he))
      have hstep' := hsum (cap w b) b (fun e he => min_eq_left (hb.trans (hs e he)))
      have ht0 : 0 ≤ cap w a t :=
        le_min ha (hw t (h.swap.left_sub (mem_sdiff.mp ht).1))
      have ht1 : cap w b t ≤ b := min_le_left _ _
      have hnew : 1 < gap (cap w a) B' D' := by
        rcases lt_abs.mp (hsep B' D' h') with ht | ht
        · exact ht
        · linarith
      have hh := ih _ (by omega : (B' ∩ S).card < k) h' hnew rfl
      linarith

lemma no_separation (h : Blocks M E B D) (hw : ∀ e ∈ E, 0 ≤ w e)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : ¬ Separated M E (cap w a) := by
  induction hk : (E.filter (fun e => w e < a)).card using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    intro hsep
    by_cases hn : (E.filter (fun e => w e < a)).Nonempty
    · obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image _ w hn
      have hz0 := (mem_filter.mp hz).1
      have hz1 := (mem_filter.mp hz).2
      have hnext : ∀ e ∈ E, w e < a → w e ≤ w z :=
        fun e he he' => hmax e (mem_filter.mpr ⟨he,he'⟩)
      have hlt : (E.filter (fun e => w e < w z)).card < k := by
        rw [← hk]
        apply card_lt_card
        refine ⟨fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hz1⟩,?_⟩
        intro hs
        have := (mem_filter.mp (hs hz)).2
        exact (lt_irrefl _ this)
      apply ih _ hlt (hw z hz0) (hz1.le.trans ha') rfl
      intro A C hh
      rcases lt_abs.mp (hsep A C hh) with hpos | hneg
      · exact lt_abs.mpr (.inl (lower_cap hh hw ha ha' hz1.le hnext hsep hpos))
      · have hswap (c : ℝ) : gap (cap w c) C A = -gap (cap w c) A C := by
          unfold gap
          ring
        apply lt_abs.mpr
        right
        rw [← hswap]
        apply lower_cap hh.swap hw ha ha' hz1.le hnext hsep
        rw [hswap]
        exact hneg
    · have he (A : Finset α) (hs : A ⊆ E) : (∑ e ∈ A, cap w a e) = (A.card : ℝ) * a := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro e he
        exact min_eq_left (le_of_not_gt (fun hlt => hn ⟨e,mem_filter.mpr ⟨hs he,hlt⟩⟩))
      have hp := hsep B D h
      rw [gap,he B h.left_sub,he D h.swap.left_sub,card_eq_rank_of_isBase h.left,
        card_eq_rank_of_isBase h.right,sub_self,abs_zero] at hp
      norm_num at hp

/-- Two disjoint bases can be redivided with weight difference at most
one for any assignment of weights in [0,1]. -/
theorem balance_pair (h : Blocks M E B D) (hw : ∀ e ∈ E, 0 ≤ w e ∧ w e ≤ 1) :
    ∃ A C, Blocks M E A C ∧ |gap w A C| ≤ 1 := by
  have hsep := no_separation h (fun e he => (hw e he).1) zero_le_one le_rfl
  unfold Separated at hsep
  push Not at hsep
  obtain ⟨A,C,h',hh⟩ := hsep
  refine ⟨A,C,h',?_⟩
  have he (U : Finset α) (hs : U ⊆ E) :
      (∑ e ∈ U, cap w 1 e) = ∑ e ∈ U, w e := by
    exact sum_congr rfl (fun e he => min_eq_right (hw e (hs he)).2)
  unfold gap at hh ⊢
  rwa [he A h'.left_sub, he C h'.swap.left_sub] at hh

end RotaSeries.P02
