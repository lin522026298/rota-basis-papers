module
public import RotaSeries.P05.PerturbationControl

/-! Comparison for the trajectory of a single colour.
An additive telescoping estimate gives a linear bound in the number of
exposures. The law on histories may include arbitrary hidden information,
and no product assumption across colours appears. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Matching
open Finset
open scoped Classical

variable {I : Type*} [DecidableEq I]
variable {S : Finset (Equiv.Perm I)} {i a : I}
variable {μ : Equiv.Perm I → ℝ} {ε : ℝ}

def mass (μ : Equiv.Perm I → ℝ) (S : Finset (Equiv.Perm I)) := ∑ p ∈ S, μ p
def density (μ : Equiv.Perm I → ℝ) (S : Finset (Equiv.Perm I)) := mass μ S / size S
def discrepancy (μ : Equiv.Perm I → ℝ) (S : Finset (Equiv.Perm I)) :=
  ∑ p ∈ S, |μ p - density μ S|

/-- A local conditional estimate multiplied by the mass of the prefix.
This formulation treats zero-probability and infeasible prefixes uniformly. -/
def Predicts (μ : Equiv.Perm I → ℝ) (ε : ℝ) (S : Finset (Equiv.Perm I)) (i : I) : Prop :=
  ∀ a, |mass μ (edgeSlice S i a) - marginal S i a * mass μ S| ≤
      ε * (marginal S i a * mass μ S)

def Tracks (μ : Equiv.Perm I → ℝ) (ε : ℝ) (S : Finset (Equiv.Perm I)) :
    List I → Prop
  | [] => True
  | i :: l => Predicts μ ε S i ∧ ∀ a, Tracks μ ε (edgeSlice S i a) l

/-- Averaging over additional histories preserves the same pointwise
relative error. The histories can include the independent completion
after a stopping time, with zero error there. -/
lemma predicts_of_mixture {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {q : Ω → I → ℝ}
    (hw : ∀ h, 0 ≤ w h) (hm : ∑ h, w h = mass μ S)
    (hm' : ∀ a, ∑ h, w h * q h a = mass μ (edgeSlice S i a))
    (hq : ∀ h a, |q h a - marginal S i a| ≤ ε * marginal S i a) :
    Predicts μ ε S i := by
  intro a
  rw [← hm' a,← hm,mul_comm (marginal S i a),sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ h, w h * (ε * marginal S i a) := by
      refine sum_le_sum fun h _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw h)]
      exact mul_le_mul_of_nonneg_left (hq h a) (hw h)
    _ = _ := by rw [← sum_mul,← sum_mul]; ring

omit [DecidableEq I] in
lemma density_mass (μ : Equiv.Perm I → ℝ) (T : Finset (Equiv.Perm I)) :
    size T * density μ T = mass μ T := by
  by_cases ht : T.Nonempty
  · exact mul_div_cancel₀ _ (size_pos ht).ne'
  · rw [not_nonempty_iff_eq_empty.mp ht];simp [size,mass]

lemma density_slice (μ : Equiv.Perm I → ℝ) (S : Finset (Equiv.Perm I)) (i a : I) :
    size (edgeSlice S i a) * density μ S = marginal S i a * mass μ S := by
  rw [edgeSlice_mass,mul_comm (size S),mul_assoc,density_mass]

lemma discrepancy_slice (h : Predicts μ ε S i) (a : I) :
    ∑ p ∈ edgeSlice S i a, |μ p - density μ S| ≤
      discrepancy μ (edgeSlice S i a) + ε * (marginal S i a * mass μ S) := by
  let T := edgeSlice S i a
  have hx : size T * |density μ T - density μ S| ≤ ε * (marginal S i a * mass μ S) := by
    rw [← abs_of_nonneg (size_nonneg T), ← abs_mul, mul_sub,density_mass]
    dsimp [T];rw [density_slice]
    exact h a
  calc
    _ ≤ ∑ p ∈ T, (|μ p - density μ T| + |density μ T - density μ S|) :=
      sum_le_sum fun p _ => abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl hx

variable [Fintype I]

lemma mass_fibres (μ : Equiv.Perm I → ℝ) (S : Finset (Equiv.Perm I)) (i : I) :
    ∑ a, mass μ (edgeSlice S i a) = mass μ S :=
  sum_fiberwise S (fun p => p i) μ

lemma predicted_mass (μ : Equiv.Perm I → ℝ) (S : Finset (Equiv.Perm I)) (i : I) :
    ∑ a, marginal S i a * mass μ S = mass μ S := by
  simp_rw [← density_slice μ S i]
  rw [← sum_mul]
  have h := partition_size S (fun p => p i) univ
  have z : S.filter (fun p => p i ∉ univ) = ∅ := by simp
  have zz : size (∅ : Finset (Equiv.Perm I)) = 0 := by simp [size]
  rw [z,zz,zero_add] at h
  change (∑ a, size (edgeSlice S i a)) = size S at h
  rw [h,density_mass]

/-- The tested positions need only distinguish the remaining possible
matchings. This allows a final partner determined by the earlier ones. -/
theorem tracks_discrepancy (l : List I) (h : Tracks μ ε S l)
    (sep : ∀ p ∈ S, ∀ q ∈ S, (∀ k ∈ l, p k = q k) → p = q) :
    discrepancy μ S ≤ l.length * ε * mass μ S := by
  induction l generalizing S with
  | nil =>
    by_cases hs : S.Nonempty
    · obtain ⟨p,hp⟩ := hs
      have hx : S = {p} := eq_singleton_iff_unique_mem.mpr
        ⟨hp,fun q hq => sep q hq p hp (by simp)⟩
      rw [hx];simp [discrepancy,density,mass,size]
    · rw [not_nonempty_iff_eq_empty.mp hs];simp [discrepancy,mass]
  | cons i l ih =>
    rw [Tracks] at h
    have hc (a : I) : discrepancy μ (edgeSlice S i a) ≤
        l.length * ε * mass μ (edgeSlice S i a) := by
      apply ih (h.2 a)
      intro p hp q hq hs
      obtain ⟨hp',ep⟩ := mem_filter.mp hp
      obtain ⟨hq',eq⟩ := mem_filter.mp hq
      apply sep p hp' q hq'
      intro k hk
      rcases List.mem_cons.mp hk with (rfl | hk)
      · exact ep.trans eq.symm
      exact hs k hk
    rw [discrepancy,← sum_fiberwise S (fun p => p i)]
    calc
      _ ≤ ∑ a, (l.length * ε * mass μ (edgeSlice S i a) + ε * (marginal S i a * mass μ S)) :=
        sum_le_sum fun a _ => (discrepancy_slice h.1 a).trans (add_le_add (hc a) le_rfl)
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum,mass_fibres,predicted_mass,List.length_cons,
          Nat.cast_add,Nat.cast_one]
        ring

/-- Uniform comparison for every event E in the completed matching. -/
theorem trajectory_error (l : List I) (hl : ∀ k, k ∈ l)
    (h : Tracks μ ε S l) (hm : mass μ S = 1) (E : Finset (Equiv.Perm I)) (he : E ⊆ S) :
    |mass μ E - size E / size S| ≤ l.length * ε := by
  have hx := tracks_discrepancy l h (fun p _ q _ h' => Equiv.ext fun k => h' k (hl k))
  rw [hm,mul_one] at hx
  apply le_trans _ hx
  have hv : size E / size S = ∑ _p ∈ E, density μ S := by
    rw [sum_const,nsmul_eq_mul,density,hm,mul_one_div]; rfl
  rw [hv,mass,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum_of_subset_of_nonneg he fun _ _ _ => abs_nonneg _

end RotaSeries.P05.Matching
