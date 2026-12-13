module
public import RotaSeries.P05
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting completions from the sampling experiment. Trial laws may depend
on the history and the rounding within a column may be arbitrarily correlated.
Only the original candidate lists must be independent across its free cells. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Counting
open Finset
open scoped Classical
set_option maxHeartbeats 900000

/-- Union bound for one cell, with no joint condition on its draws. -/
theorem draw_hit {X : Type*} [Fintype X] {s : ℕ} (p : X → ℝ)
    (h : ∀ x, 0 ≤ p x) (hit : Fin s → X → Prop)
    (b : ℝ) (hb : ∀ i, (∑ x, if hit i x then p x else 0) ≤ b) :
    (∑ x, if ∃ i, hit i x then p x else 0) ≤ s * b := by
  calc
    _ ≤ ∑ x, ∑ i, if hit i x then p x else 0 := by
      apply sum_le_sum
      intro x _
      have nn : ∀ i ∈ univ, 0 ≤ if hit i x then p x else 0 :=
        fun i _ => by split <;> simp [h]
      split
      · next h' =>
          obtain ⟨i,hi⟩ := h'
          simpa [hi] using single_le_sum nn (mem_univ i)
      · exact sum_nonneg nn
    _ ≤ s*b := by
      rw [sum_comm]
      simpa using sum_le_sum (s:=univ) (fun i _ => hb i)

/-- A fixed output requires a hit in every cell. W is the mass assigned to
the specified output on each list tuple, after tilting and rounding. -/
theorem column_hit {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, X i → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (hit : ∀ i, X i → Prop) (b : ℝ)
    (hb : ∀ i, (∑ x, if hit i x then p i x else 0) ≤ b)
    (W : (∀ i, X i) → ℝ)
    (hW : ∀ f, W f ≤ 2 * ∏ i, p i (f i))
    (hmiss : ∀ f i, ¬hit i (f i) → W f = 0) :
    ∑ f, W f ≤ 2 * b ^ Fintype.card I := by
  let a := fun i (x : X i) => if hit i x then p i x else 0
  have nn : ∀ i x, 0 ≤ a i x := fun i x => by unfold a; split <;> simp [hp]
  calc
    _ ≤ ∑ f : ∀ i, X i, 2 * ∏ i, a i (f i) := by
      apply sum_le_sum
      intro f _
      by_cases h : ∀ i, hit i (f i)
      · simpa [a,h] using hW f
      push Not at h
      obtain ⟨i,hi⟩ := h
      rw [hmiss f i hi]
      exact mul_nonneg (by norm_num) (prod_nonneg fun _ _ => nn _ _)
    _ ≤ 2 * b ^ Fintype.card I := by
      rw [← mul_sum,← Fintype.prod_sum a]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa using (prod_le_prod₀ (s:=univ) (f:=fun i => ∑ x, a i x)
        (g:=fun _ => b) (fun i _ => sum_nonneg fun x _ => nn i x) (fun i _ => hb i))

/-- A prefix probability may be a subprobability, since stopped runs
are discarded. The cell counts are fixed after the schedule is fixed. -/
theorem transcript (mass : ℕ → ℝ) (cells : ℕ → ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h0 : mass 0 ≤ 1) (m : ℕ)
    (hstep : ∀ i < m, mass (i+1) ≤ mass i * (2 * b ^ cells i)) :
    mass m ≤ 2^m * b ^ (∑ i ∈ range m, cells i) := by
  induction m with
  | zero => simpa using h0
  | succ k ih =>
    have ht := (hstep k (by omega)).trans (mul_le_mul_of_nonneg_right
      (ih (fun i hi => hstep i (by omega))) (by positivity))
    rw [sum_range_succ, pow_add, pow_succ]
    exact ht.trans_eq (by ring)

/-- Finite lower bound for the number of complete arrays in the support.
The inequality avoids division, including when no success mass remains. -/
theorem many_arrays {A : Type*} (outputs : Finset A) (mass : A → ℕ → ℝ)
    (cells : ℕ → ℕ) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (h0 : ∀ a ∈ outputs, mass a 0 ≤ 1)
    (hstep : ∀ a ∈ outputs, ∀ i < m, mass a (i+1) ≤ mass a i * (2 * b ^ cells i))
    (success : ℝ) (ht : success ≤ ∑ a ∈ outputs, mass a m) :
    success ≤ outputs.card * (2^m * b ^ (∑ i ∈ range m, cells i)) := by
  apply ht.trans
  simpa using sum_le_sum (s:=outputs)
    (fun a ha => transcript (mass a) cells hb (h0 a ha) m (hstep a ha))

end RotaSeries.P05.Counting
