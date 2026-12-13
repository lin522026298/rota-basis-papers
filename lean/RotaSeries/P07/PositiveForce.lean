module
public import RotaSeries.P07.PositiveCompletion

/-!
# Completing a sparse partial square
-/
@[expose] public section
namespace RotaSeries.P07.Positive.Holes
open Finset
open scoped Classical
open RotaSeries.P07.Design
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E A : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Nonempty I]
variable {B : I → Finset E} {χ : E → A} {F : I → I → E → Prop}
    {f g : I → I → A} {w : A → E → ℝ} {a : A} {K L M T P : ℕ}
    {lo hi δ : ℝ}


def wrong (χ : E → A) (F : I → I → E → Prop) (g : I → I → A) (i j : I) :=
  ∃ e, F i j e ∧ g i j ≠ χ e
def wr (χ : E → A) (F : I → I → E → Prop) (g : I → I → A) (i : I) :=
  occupied (wrong χ F g i)
def wc (χ : E → A) (F : I → I → E → Prop) (g : I → I → A) (j : I) :=
  occupied (fun i => wrong χ F g i j)

lemma bad_r (hp : Sparse F P) (g : I → I → A) (χ : E → A) (i : I) :
    (wr χ F g i).card ≤ P :=
  occ_mono (hp.rc i) (fun _ => Exists.imp fun _ h => h.1)
lemma bad_c (hp : Sparse F P) (g : I → I → A) (χ : E → A) (j : I) :
    (wc χ F g j).card ≤ P :=
  occ_mono (hp.cc j) (fun _ => Exists.imp fun _ h => h.1)

lemma choose_source {Q : ℕ} (hp : Sparse F P)
    (hr : ∀ i a, count (g i) a = count (f i) a)
    (hd : ∀ i, dist (f i) (g i) ≤ 2 * P)
    (i : I) (a : A) (h : Fintype.card I * (2 * P) < (count (f i) a - P) * Q) :
    ∃ k, g i k = a ∧ k ∉ rowCell F i ∧ dist (col f k) (col g k) < Q := by
  let S := univ.filter (fun k => g i k = a) \ rowCell F i
  have hS : count (f i) a - P ≤ S.card := by
    rw [← hr]
    have him := card_sdiff_add_card_inter (univ.filter (fun k => g i k = a)) (rowCell F i)
    have hsub := (card_le_card (inter_subset_right (s₁ := univ.filter (fun k => g i k = a))
      (s₂ := rowCell F i))).trans (hp.rc i)
    unfold count S
    omega
  by_contra! hn
  apply h.not_ge
  calc
    _ ≤ S.card * Q := Nat.mul_le_mul_right _ hS
    _ = ∑ _k ∈ S, Q := by simp
    _ ≤ ∑ k ∈ S, dist (col f k) (col g k) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk1,hk2⟩ := mem_sdiff.mp hk
      exact hn k (mem_filter.mp hk1).2 hk2
    _ ≤ ∑ k, dist (col f k) (col g k) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ i, dist (f i) (g i) := by
      simp only [dist,card_filter]
      exact sum_comm (f:=fun k i => if f i k ≠ g i k then (1 : ℕ) else 0)
    _ ≤ ∑ _i : I, 2 * P := sum_le_sum (fun _ _ => hd _)
    _ = _ := by simp

lemma progress {i j k : I} {e : E}
    (hv : Valid (fun _ _ => True) B F)
    (hf : F i j e) (hw : g i j ≠ χ e)
    (hk : g i k = χ e) (hfree : k ∉ rowCell F i) :
    (wr χ F (turn g i j k) i).card < (wr χ F g i).card ∧
    (wc χ F (turn g i j k) j).card < (wc χ F g j).card ∧
    (∀ r, r ≠ i → wr χ F (turn g i j k) r = wr χ F g r) := by
  have ok : ¬ wrong χ F (turn g i j k) i j := by
    rintro ⟨e',he',hn⟩
    rw [hv.cell i j e' e he' hf] at hn
    exact hn (by simp [turn,hk])
  have sub (r t : I) : wrong χ F (turn g i j k) r t → wrong χ F g r t := by
    intro hu
    by_cases hr : r = i
    · subst r
      by_cases ht : t = j
      · exact False.elim (ok (ht ▸ hu))
      by_cases ht' : t = k
      · obtain ⟨d,hd,_⟩ := hu
        exact False.elim (hfree (mem_occupied.mpr ⟨d,ht' ▸ hd⟩))
      simpa [wrong,turn,Equiv.swap_apply_of_ne_of_ne ht ht'] using hu
    · simpa [wrong,turn,hr] using hu
  refine ⟨card_lt_card ?_,card_lt_card ?_,?_⟩
  · refine ⟨fun t ht => mem_occupied.mpr (sub i t (mem_occupied.mp ht)),?_⟩
    intro hn
    exact ok (mem_occupied.mp (hn (mem_occupied.mpr ⟨e,hf,hw⟩)))
  · have mem (q : I → I → A) (r : I) : r ∈ wc χ F q j ↔ wrong χ F q r j := mem_occupied
    refine ⟨fun r hr => (mem g r).mpr (sub r j ((mem _ r).mp hr)),?_⟩
    intro hn
    exact ok ((mem _ i).mp (hn ((mem g i).mpr ⟨e,hf,hw⟩)))
  · intro r hr
    ext t
    simp [wr,wrong,turn,hr]

/-- Enforce all prescribed classes by swaps inside rows, without
sacrificing control over any column. Q is a cut-off for auxiliary
column use. The abundance test is sufficient for *all* valid patterns. -/
theorem force_classes {Q : ℕ} (hv : Valid (fun _ _ => True) B F)
    (hp : Sparse F P) (χ : E → A)
    (hroom : ∀ i a, Fintype.card I * (2 * P) < (count (f i) a - P) * Q) :
    ∃ g : I → I → A, (∀ i a, count (g i) a = count (f i) a) ∧
      (∀ i, dist (f i) (g i) ≤ 2 * P) ∧
      (∀ j, dist (col f j) (col g j) ≤ Q + P) ∧ agrees χ g F := by
  let ok (g : I → I → A) := (∀ i a, count (g i) a = count (f i) a) ∧
    (∀ i, dist (f i) (g i) + 2 * (wr χ F g i).card ≤ 2 * P) ∧
    (∀ j, dist (col f j) (col g j) + (wc χ F g j).card ≤ Q + P)
  let score (g : I → I → A) := ∑ i, (wr χ F g i).card
  have hf : ok f := by
    refine ⟨fun _ _ => rfl,?_,?_⟩
    · intro i
      simpa [dist] using Nat.mul_le_mul_left 2 (bad_r hp f χ i)
    · intro j
      simpa [dist] using (bad_c hp f χ j).trans (Nat.le_add_left P Q)
  obtain ⟨g,hg,hmin⟩ := exists_min_image (univ.filter ok) score
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨hrow,hr,hc⟩ := (mem_filter.mp hg).2
  have hrl : ∀ i, dist (f i) (g i) ≤ 2 * P :=
    fun i => (Nat.le_add_right _ _).trans (hr i)
  refine ⟨g,hrow,hrl,fun j => (Nat.le_add_right _ _).trans (hc j),?_⟩
  intro i j e he
  by_contra hn
  obtain ⟨k,hk,hfree,hk'⟩ := choose_source hp hrow hrl i (χ e) (hroom i (χ e))
  obtain ⟨h1,h2,h3⟩ := progress hv he hn hk hfree
  let G := turn g i j k
  have hOK : ok G := by
    refine ⟨fun r c => (turn_count g i j k r c).trans (hrow r c),?_,?_⟩
    · intro r
      by_cases hh : r = i
      · subst r
        have := turn_row f g i j k
        have := hr i
        unfold G
        omega
      · have hx : G r = g r := by funext u; simp [G,turn,hh]
        unfold G at hx ⊢
        rw [hx,h3 r hh]
        exact hr r
    · intro t
      unfold G
      have hcol := hc t
      have hm := turn_col f g i j k t
      by_cases ht : t = j
      · subst t; omega
      by_cases hu : t = k
      · subst t
        have := bad_c hp (turn g i j k) χ k
        omega
      have hx : wc χ F (turn g i j k) t = wc χ F g t := by
        ext r
        simp [wc,wrong,turn,Equiv.swap_apply_of_ne_of_ne ht hu]
      rw [turn_other g i j k ht hu,hx]
      exact hcol
  have hdecr : score G < score g := by
    unfold score G
    apply sum_lt_sum
    · intro t _
      by_cases ht : t = i
      · subst t; exact h1.le
      rw [h3 t ht]
    · exact ⟨i,mem_univ _,h1⟩
  exact hdecr.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,hOK⟩))

lemma count_loss (u v : I → A) (a : A) :
    count u a ≤ count v a + dist u v := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  by_cases he : u i = v i
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he.symm.trans (mem_filter.mp hi).2⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma dist_triangle (u v z : I → A) : dist u z ≤ dist u v + dist v z := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  by_cases he : u i = v i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      fun h => (mem_filter.mp hi).2 (he.trans h)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem err_loss (b : A) (j : I) (hr : ∀ i a, count (g i) a = count (f i) a)
    {Z : ℕ} (hc : dist (col f j) (col g j) ≤ Z) :
    err b (col g j) (g j) ≤ err b (col f j) (f j) + Fintype.card A * Z := by
  have hadd : (∑ _a ∈ univ.erase b, Z) ≤ Fintype.card A * Z := by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  apply le_trans _ (Nat.add_le_add_left hadd _)
  unfold err
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hu := count_loss (col f j) (col g j) a
  have hv := count_loss (col g j) (col f j) a
  rw [dist_comm] at hv
  rw [hr]
  omega

theorem free_pairs_loss (hp : Sparse F P) {Z : ℕ}
    (hc : ∀ j, dist (col f j) (col g j) ≤ Z) (j k : I) (a b : A) :
    (pairs f j k a b).card - 2 * (Z + P) ≤
      (freePairs (colCell F) g j k a b).card := by
  let X := fun t => univ.filter (fun i => f i t ≠ g i t) ∪ colCell F t
  let Y := freePairs (colCell F) g j k a b
  have hx (t : I) : (X t).card ≤ Z + P :=
    (card_union_le _ _).trans (Nat.add_le_add (hc t) (hp.cc t))
  have sub : pairs f j k a b ⊆ Y ∪ (X j ∪ X k) := by
    intro i hi
    by_cases hu : i ∈ X j ∪ X k
    · exact mem_union_right _ hu
    have hh (t : I) (ht : i ∉ X t) : f i t = g i t ∧ i ∉ colCell F t := by
      constructor
      · by_contra hne
        exact ht (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hne⟩))
      · exact fun hh' => ht (mem_union_right _ hh')
    obtain ⟨h1,h2⟩ := hh j (fun hj => hu (mem_union_left _ hj))
    obtain ⟨h3,h4⟩ := hh k (fun hk => hu (mem_union_right _ hk))
    obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,h1.symm.trans ha,h3.symm.trans hb⟩,h2,h4⟩)
  have htot := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add (hx j) (hx k))) _))
  change _ ≤ Y.card
  omega

/-- Simultaneous sparse completion. The witnesses in the assumptions
are chosen before the partial array F, which is universally quantified
in the conclusion. T includes all repairs. Q bounds the auxiliary
columns used while imposing the supplied entries. -/
theorem prescribe_all {D R Q : ℕ} (b : A)
    (habund : ∀ i a, Fintype.card I * (2 * P) < (count (f i) a - P) * Q)
    (hD : ∀ j, err b (col f j) (f j) + Fintype.card A * (Q + P) ≤ D)
    (hroom : ∀ j k, j ≠ k → ∀ a, a ≠ b →
      Fintype.card I * D < ((pairs f j k a b).card - 2 * (Q + P + P) - D - D) * R)
    (ht : max (2 * P + (R + 1)) (Q + P + D) ≤ T)
    (h : ∀ a, Initial B χ f a (w a) K (L + K * P) M T lo hi δ)
    (input : DesignInput3 I E K L M lo hi (δ + (T + 1 : ℝ) * hi + 2 * P * hi)) :
    ∀ F : I → I → E → Prop, Valid (fun _ _ => True) B F → Sparse F P →
    ∃ x, Prescribed B x ∧ (∀ i, Function.Injective (x i)) ∧
      (∀ j, Function.Injective (fun i => x i j)) ∧ (∀ i j e, F i j e → x i j = e) := by
  intro F hv hp
  obtain ⟨u,hu,h1,h2,hagree⟩ := force_classes hv hp χ habund
  have hub : ∀ j, err b (col u j) (u j) ≤ D :=
    fun j => (err_loss b j hu (h2 j)).trans (hD j)
  have hrm : ∀ j k, j ≠ k → ∀ a, a ≠ b →
      Fintype.card I * D < ((freePairs (colCell F) u j k a b).card - D - D) * R := by
    intro j k hjk a ha
    have hlow := free_pairs_loss hp h2 j k a b
    exact (hroom j k hjk a ha).trans_le (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.sub_le_sub_right hlow D) D))
  obtain ⟨g,hr,hc,dr,dc,hl⟩ := correct_protected (colCell F) u b D R hub hrm
  apply finish (g:=g) h input (fun i a => (hr i a).trans (hu i a))
    (fun j a => (hc j a).trans (hu j a)) _ _ hv hp
  · exact fun i j e he => (hl j i (mem_occupied.mpr ⟨e,he⟩)).trans (hagree i j e he)
  · exact fun i => (dist_triangle (f i) (u i) (g i)).trans
      ((Nat.add_le_add (h1 i) (dr i)).trans ((le_max_left _ _).trans ht))
  · exact fun j => (dist_triangle (col f j) (col u j) (col g j)).trans
      ((Nat.add_le_add (h2 j) (dc j)).trans ((le_max_right _ _).trans ht))

end
end RotaSeries.P07.Positive.Holes
