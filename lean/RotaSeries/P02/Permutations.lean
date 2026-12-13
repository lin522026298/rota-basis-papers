module
public import RotaSeries.P02.LocalLemma

/-!
# Avoidance in a product of permutations

Canonical events are finite lists of assignments using at most one
entry of each permutation. A switch breaks one assignment. The new
configuration determines the switch and cannot create a forbidden
event disjoint from both the switched domain and range index.
-/

@[expose] public section
namespace RotaSeries.P02.Permutations
open Finset LLL
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

abbrev Entry (ι κ : Type*) := ι × κ × κ
abbrev Event (ι κ : Type*) := Finset (Entry ι κ)
abbrev Place (ι κ : Type*) := ι × Sum κ κ
abbrev State (ι κ : Type*) := ι → Equiv.Perm κ

def row (a : Entry ι κ) : Place ι κ := (a.1,.inl a.2.1)
def col (a : Entry ι κ) : Place ι κ := (a.1,.inr a.2.2)
def places (A : Event ι κ) : Finset (Place ι κ) :=
  A.biUnion fun a => {row a,col a}

def valid (I J : ι → Finset κ) (σ : State ι κ) : Prop :=
  ∀ e, ∀ i ∈ I e, σ e i ∈ J e

def holds (A : Event ι κ) (σ : State ι κ) : Prop :=
  ∀ a ∈ A, σ a.1 a.2.1 = a.2.2

def switch (a : Entry ι κ) (σ : State ι κ) (k : κ) : State ι κ :=
  fun e => if e = a.1 then (Equiv.swap a.2.1 k).trans (σ e) else σ e

noncomputable def prob (I : ι → Finset κ) (A : Event ι κ) : ℝ :=
  ∏ a ∈ A, ((I a.1).card : ℝ)⁻¹

variable {A B : Event ι κ} {a : Entry ι κ} {σ : State ι κ}
    {k : κ} {I J : ι → Finset κ}

lemma switch_self (a : Entry ι κ) (σ : State ι κ) (k : κ) :
    switch a (switch a σ k) k = σ := by
  funext e
  ext x
  by_cases h : e = a.1 <;> simp [switch,h]

lemma switch_valid (hv : valid I J σ) (ha : a.2.1 ∈ I a.1) (hk : k ∈ I a.1) :
    valid I J (switch a σ k) := by
  intro e i hi
  by_cases he : e = a.1
  · subst e
    simp only [switch, ite_true, Equiv.trans_apply]
    apply hv
    by_cases h : i = a.2.1
    · simp [h,hk]
    by_cases h' : i = k
    · simp [h',ha]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    exact hi
  · simpa [switch,he] using hv e i hi

lemma switch_no_new (hσ : σ a.1 a.2.1 = a.2.2)
    (hr : row a ∉ places B) (hc : col a ∉ places B)
    (hh : holds B (switch a σ k)) : holds B σ := by
  intro b hb
  have h := hh b hb
  by_cases he : b.1 = a.1
  · have hir : b.2.1 ≠ a.2.1 := by
      intro h'
      exact hr (mem_biUnion.mpr ⟨b,hb,by simp [row,he,h']⟩)
    have hic : b.2.2 ≠ a.2.2 := by
      intro h'
      exact hc (mem_biUnion.mpr ⟨b,hb,by simp [col,he,h']⟩)
    simp only [switch,he,ite_true,Equiv.trans_apply] at h
    by_cases hk : b.2.1 = k
    · rw [hk, Equiv.swap_apply_right,hσ] at h
      exact False.elim (hic h.symm)
    · rw [Equiv.swap_apply_of_ne_of_ne hir hk] at h
      rw [he]
      exact h
  · simpa [switch,he] using h

variable [Fintype ι] [Fintype κ]

noncomputable def states (I J : ι → Finset κ) : Finset (State ι κ) :=
  univ.filter (valid I J)

lemma states_nonempty (hc : ∀ e, (I e).card = (J e).card) : (states I J).Nonempty := by
  let f (e : ι) : {x // x ∈ I e} ≃ {x // x ∈ J e} :=
    Fintype.equivOfCardEq (by simp [hc])
  exact ⟨fun e => (f e).extendSubtype,mem_filter.mpr ⟨mem_univ _,
    fun e i hi => (f e).extendSubtype_mem i hi⟩⟩

variable {T : Finset (Event ι κ)}

lemma switching_count (ha : a.2.1 ∈ I a.1)
    (hneq : ∀ b ∈ A, b.1 ≠ a.1)
    (hn : ∀ B ∈ T, Disjoint (places (insert a A)) (places B)) :
    (bad (states I J) holds T (insert a A)).card * (I a.1).card ≤
    (bad (states I J) holds T A).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => switch a x.1 x.2)
  · rintro ⟨σ,k⟩ hx
    obtain ⟨hs,hk⟩ := mem_product.mp hx
    obtain ⟨hg,hf⟩ := mem_bad.mp hs
    have ha' := hf a (mem_insert_self _ _)
    obtain ⟨hs',ht⟩ := mem_avoid.mp hg
    have hv := (mem_filter.mp hs').2
    apply mem_bad.mpr
    constructor
    · apply mem_avoid.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,switch_valid hv ha hk⟩,?_⟩
      intro B hb hh
      have hr : row a ∉ places B := Finset.disjoint_left.mp (hn _ hb)
        (mem_biUnion.mpr ⟨a,mem_insert_self _ _,by simp⟩)
      have hc : col a ∉ places B := Finset.disjoint_left.mp (hn _ hb)
        (mem_biUnion.mpr ⟨a,mem_insert_self _ _,by simp⟩)
      exact ht B hb (switch_no_new ha' hr hc hh)
    · intro b hb
      simpa only [switch,ite_eq_right (hneq b hb)] using hf b (mem_insert_of_mem hb)
  · rintro ⟨σ,k⟩ hx ⟨τ,l⟩ hy he
    change switch a σ k = switch a τ l at he
    have hσ := (mem_bad.mp (mem_product.mp hx).1).2 a (mem_insert_self _ _)
    have hτ := (mem_bad.mp (mem_product.mp hy).1).2 a (mem_insert_self _ _)
    have h1 : switch a σ k a.1 k = a.2.2 := by simp [switch,hσ]
    have h2 : switch a τ l a.1 l = a.2.2 := by simp [switch,hτ]
    rw [he] at h1
    have heq := (switch a τ l a.1).injective (h1.trans h2.symm)
    subst l
    have ht := congrArg (fun ρ => switch a ρ k) he
    simp only [switch_self] at ht
    exact Prod.ext ht rfl

lemma conditional_switch (ha : ∀ a ∈ A, a.2.1 ∈ I a.1)
    (hi : Set.InjOn Prod.fst (A : Set (Entry ι κ)))
    (hn : ∀ B ∈ T, Disjoint (places A) (places B)) :
    ((bad (states I J) holds T A).card : ℝ) ≤
      prob I A * (avoid (states I J) holds T).card := by
  induction A using Finset.induction_on with
  | empty =>
    simp [prob,bad]
    exact card_filter_le _ _
  | @insert a A hnot ih =>
    have h1 := ha a (mem_insert_self _ _)
    have hneq : ∀ b ∈ A, b.1 ≠ a.1 := fun b hb he =>
      hnot (hi (mem_insert_of_mem hb) (mem_insert_self _ _) he ▸ hb)
    have ht := switching_count (J:=J) h1 hneq hn
    have hr : ((bad (states I J) holds T (insert a A)).card : ℝ) * (I a.1).card ≤
        (bad (states I J) holds T A).card := by exact_mod_cast ht
    have hsub : places A ⊆ places (insert a A) := by
      intro e he
      obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨b,mem_insert_of_mem hb,hb'⟩
    have hh := ih (fun b hb => ha b (mem_insert_of_mem hb))
      (hi.mono (coe_subset.mpr (subset_insert _ _)))
      (fun B hb => (hn B hb).mono_left hsub)
    have hpos : (0:ℝ) < (I a.1).card := by exact_mod_cast card_pos.mpr ⟨_,h1⟩
    rw [prob, prod_insert hnot, mul_assoc, le_inv_mul_iff₀ hpos, mul_comm]
    exact hr.trans hh

/-- The permutation local lemma needed for Paper 02. Every event uses
one or two assignments on distinct permutations. The incidence bound
is required separately for each domain or range position. -/
theorem permutation_avoidance (T : Finset (Event ι κ))
    (hc : ∀ e, (I e).card = (J e).card)
    (hn : ∀ A ∈ T, A.Nonempty)
    (hs : ∀ A ∈ T, A.card ≤ 2)
    (ha : ∀ A ∈ T, ∀ a ∈ A, a.2.1 ∈ I a.1)
    (hi : ∀ A ∈ T, Set.InjOn Prod.fst (A : Set (Entry ι κ)))
    (hg : ∀ i, ∑ A ∈ T.filter (fun A => i ∈ places A), prob I A ≤ 0.0555) :
    ∃ σ : State ι κ, valid I J σ ∧ ∀ A ∈ T, ¬ holds A σ := by
  have hp : ∀ A ∈ T, 0 ≤ prob I A := by
    intro A _
    apply prod_nonneg
    intros
    positivity
  have hp' : ∀ A ∈ T, 0 ≤ prob I A ∧ 2 * prob I A < 1 := by
    intro A hA
    obtain ⟨a,h⟩ := hn A hA
    have hm : A ∈ T.filter (fun A => row a ∈ places A) := mem_filter.mpr ⟨hA,
      mem_biUnion.mpr ⟨a,h,by simp⟩⟩
    have hle := (single_le_sum (f:=prob I) (fun B hB => hp B (mem_filter.mp hB).1) hm).trans
      (hg (row a))
    exact ⟨hp _ hA,by linarith⟩
  have hl : ∀ A ∈ T, (places A).card ≤ 4 := by
    intro A hA
    apply card_biUnion_le.trans
    apply (sum_le_sum (g:=fun _ => 2) (fun a _ => by
      exact (card_insert_le _ _).trans (by simp))).trans
    simp only [sum_const,smul_eq_mul]
    have := hs A hA
    omega
  let N := fun A B : Event ι κ => ¬ Disjoint (places A) (places B)
  have hb : ∀ A ∈ T, ∑ B ∈ T.filter (N A), prob I B ≤ 0.222 := by
    intro A hA
    simpa only [N] using neighbours places hp (hl A hA) hg
  obtain ⟨σ,hσ,hgood⟩ :=
    finite_lopsided (H:=holds) (N:=N) (states_nonempty hc) hp' (by
      intro A hA
      have hl := hb A hA
      apply le_trans _ hl
      exact le_of_eq (sum_congr (by ext; simp) (fun _ _ => rfl))) (by
      intro A hA U _ hU
      exact conditional_switch (I:=I) (J:=J) (ha A hA) (hi A hA)
        (fun B hB => not_not.mp (hU B hB)))
  exact ⟨σ,(mem_filter.mp hσ).2,hgood⟩

end RotaSeries.P02.Permutations
