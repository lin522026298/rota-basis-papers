module
public import RotaSeries.P02.Mask

/-!
# A finite lopsided local lemma

This version needs only conditional counting and a weighted union
bound. Neighbourhoods may include the event itself. All probabilities
and conditional estimates are expressed as inequalities of counts.
-/

@[expose] public section
namespace RotaSeries.P02.LLL
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {σ β : Type*} [DecidableEq σ] [DecidableEq β]
    {Ω : Finset σ} {E T U : Finset β} {H : β → σ → Prop} {a : β}
    {p : β → ℝ} {N : β → β → Prop}

noncomputable def avoid (Ω : Finset σ) (H : β → σ → Prop) (T : Finset β) : Finset σ :=
  Ω.filter fun x => ∀ b ∈ T, ¬ H b x

noncomputable def bad (Ω : Finset σ) (H : β → σ → Prop) (T : Finset β) (a : β) : Finset σ :=
  (avoid Ω H T).filter (H a)

@[simp] lemma mem_avoid {x : σ} :
    x ∈ avoid Ω H T ↔ x ∈ Ω ∧ ∀ b ∈ T, ¬ H b x := by simp [avoid]

@[simp] lemma mem_bad {x : σ} :
    x ∈ bad Ω H T a ↔ x ∈ avoid Ω H T ∧ H a x := by simp only [bad,mem_filter]

lemma bad_mono (hu : U ⊆ T) : bad Ω H T a ⊆ bad Ω H U a := by
  intro x hx
  obtain ⟨hy,ha⟩ := mem_bad.mp hx
  obtain ⟨hx0,hh⟩ := mem_avoid.mp hy
  exact mem_bad.mpr ⟨mem_avoid.mpr ⟨hx0,fun b hb => hh b (hu hb)⟩,ha⟩

lemma deleted_le (Ω : Finset σ) (H : β → σ → Prop) (T U : Finset β) :
    ((avoid Ω H U).card : ℝ) ≤
      (avoid Ω H T).card + ∑ b ∈ T \ U, ((bad Ω H U b).card : ℝ) := by
  have hs : avoid Ω H U ⊆ avoid Ω H T ∪ (T \ U).biUnion (bad Ω H U) := by
    intro x hx
    obtain ⟨hx0,hh⟩ := mem_avoid.mp hx
    by_cases h : ∀ b ∈ T, ¬ H b x
    · exact mem_union_left _ (mem_avoid.mpr ⟨hx0,h⟩)
    push Not at h
    obtain ⟨b,hb,hbb⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun h => hh b h hbb⟩,
      mem_bad.mpr ⟨hx,hbb⟩⟩)
  have hle := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le (s:=T \ U) (t:=bad Ω H U)) _))
  exact_mod_cast hle

/-- Strengthen the counting inequality from avoiding only non-neighbours
to avoiding an arbitrary family. The argument does not divide by counts. -/
lemma conditional_bound
    (hp : ∀ a ∈ E, 0 ≤ p a)
    (hN : ∀ a ∈ E, ∑ b ∈ E.filter (N a), p b ≤ 0.222)
    (hcond : ∀ a ∈ E, ∀ U ⊆ E, (∀ b ∈ U, ¬ N a b) →
        ((bad Ω H U a).card : ℝ) ≤ p a * (avoid Ω H U).card)
    (hT : T ⊆ E) (ha : a ∈ E) :
    ((bad Ω H T a).card : ℝ) ≤ 2 * p a * (avoid Ω H T).card := by
  induction hk : T.card using Nat.strong_induction_on generalizing T a with
  | ind k ih =>
    let R := T.filter (fun b => ¬N a b)
    have hRT : R ⊆ T := filter_subset _ _
    have hRE := hRT.trans hT
    have hh := hcond a ha R hRE (fun b hb => (mem_filter.mp hb).2)
    have hm : ((bad Ω H T a).card : ℝ) ≤ (bad Ω H R a).card := by
      exact_mod_cast card_le_card (bad_mono hRT)
    have hl : ((avoid Ω H R).card : ℝ) ≤ 2 * (avoid Ω H T).card := by
      by_cases he : R = T
      · rw [he]; linarith [Nat.cast_nonneg (α:=ℝ) (avoid Ω H T).card]
      have hlt : R.card < k := hk ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hRT,he⟩)
      have hs : T \ R ⊆ E.filter (N a) := by
        intro b hb
        obtain ⟨ht,hn⟩ := mem_sdiff.mp hb
        exact mem_filter.mpr ⟨hT ht,by by_contra hn'; exact hn (mem_filter.mpr ⟨ht,hn'⟩)⟩
      have hsum : ∑ b ∈ T \ R, p b ≤ 0.222 :=
        (sum_le_sum_of_subset_of_nonneg hs (fun b hb _ => hp b (mem_filter.mp hb).1)).trans (hN _ ha)
      have h1 : ∑ b ∈ T \ R, ((bad Ω H R b).card : ℝ) ≤
          ∑ b ∈ T \ R, 2 * p b * (avoid Ω H R).card :=
        sum_le_sum fun b hb => ih _ hlt hRE (hT (mem_sdiff.mp hb).1) rfl
      rw [← sum_mul,← mul_sum] at h1
      have hn := Nat.cast_nonneg (α:=ℝ) (avoid Ω H R).card
      linarith only [deleted_le Ω H T R,h1,hn,mul_le_mul_of_nonneg_right hsum hn]
    apply (hm.trans hh).trans
    linarith only [mul_le_mul_of_nonneg_left hl (hp a ha)]

theorem finite_lopsided (hn : Ω.Nonempty)
    (hp : ∀ a ∈ E, 0 ≤ p a ∧ 2 * p a < 1)
    (hN : ∀ a ∈ E, ∑ b ∈ E.filter (N a), p b ≤ 0.222)
    (hcond : ∀ a ∈ E, ∀ U ⊆ E, (∀ b ∈ U, ¬ N a b) →
        ((bad Ω H U a).card : ℝ) ≤ p a * (avoid Ω H U).card) :
    ∃ x ∈ Ω, ∀ b ∈ E, ¬ H b x := by
  have he : ∀ T ⊆ E, (avoid Ω H T).Nonempty := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa [avoid] using hn
    | @insert a T hnot ih =>
      intro h
      have ha := h (mem_insert_self a T)
      have hs : T ⊆ E := (subset_insert _ _).trans h
      have h0 : 0 < ((avoid Ω H T).card : ℝ) := by exact_mod_cast card_pos.mpr (ih hs)
      have hl := conditional_bound (fun a ha => (hp a ha).1) hN hcond hs ha
      have hlt : (bad Ω H T a).card < (avoid Ω H T).card := by
        exact_mod_cast hl.trans_lt (mul_lt_of_lt_one_left h0 (hp a ha).2)
      obtain ⟨x,hx,hb⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hxa : ¬ H a x := fun h => hb (mem_bad.mpr ⟨hx,h⟩)
      obtain ⟨hx0,hg⟩ := mem_avoid.mp hx
      refine ⟨x,mem_avoid.mpr ⟨hx0,?_⟩⟩
      intro b hb
      rcases mem_insert.mp hb with rfl | hb'
      · exact hxa
      · exact hg b hb'
  obtain ⟨x,hx⟩ := he E (Subset.refl _)
  exact ⟨x,mem_avoid.mp hx⟩

/-- Convert the incident mass per index into a bound over a whole event. -/
lemma neighbours {γ : Type*} [DecidableEq γ] (F : β → Finset γ)
    (hp : ∀ a ∈ E, 0 ≤ p a) (hs : (F a).card ≤ 4)
    (hg : ∀ i, ∑ b ∈ E.filter (fun b => i ∈ F b), p b ≤ 0.0555) :
    ∑ b ∈ E.filter (fun b => ¬ Disjoint (F a) (F b)), p b ≤ 0.222 := by
  have hh : ∑ b ∈ E.filter (fun b => ¬ Disjoint (F a) (F b)), p b ≤
      ∑ i ∈ F a, ∑ b ∈ E.filter (fun b => i ∈ F b), p b := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro b hb
    have hn (i : γ) (_ : i ∈ F a) : 0 ≤ if i ∈ F b then p b else 0 := by
      split <;> simp [hp b hb]
    split
    · rename_i h
      obtain ⟨i,hi,hb'⟩ := Finset.not_disjoint_iff.mp h
      simpa [hb'] using single_le_sum hn hi
    · exact sum_nonneg hn
  apply hh.trans
  apply (sum_le_sum (s:=F a) (fun i _ => hg i)).trans
  rw [sum_const,nsmul_eq_mul]
  have h : ((F a).card : ℝ) ≤ 4 := by exact_mod_cast hs
  linarith

end RotaSeries.P02.LLL
