module
public import RotaSeries.P05.Perturbation

/-! Finite one-step bounds for the middle columns.
Each test has nonnegative energy w on the possible partners. Unit-vector
quadratic forms of graph Laplacians and individual incidence tests both
have this form. No independence between colours is required. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Matching
open Finset
open scoped Classical
variable {I : Type*} [DecidableEq I]
variable {G : I → I → Prop} {S : Finset (Equiv.Perm I)} {i j a b y : I}

lemma impossible [Fintype I] (hg : ¬ G j y) (hs : S ⊆ All G) : marginal S j y = 0 := by
  have hem : edgeSlice S j y = ∅ := by
    ext p
    simp only [edgeSlice, mem_filter,notMem_empty,iff_false]
    intro hp
    exact hg (hp.2 ▸ (mem_filter.mp (hs hp.1)).2 j)
  rw [marginal,hem]
  simp [size]

variable [Fintype I] {d : ℕ}

/-- A weighted occupancy, with arbitrary nonnegative edge weights. -/
def test (S : Finset (Equiv.Perm I)) (j : I) (w : I → ℝ) : ℝ :=
  ∑ y, marginal S j y * w y

lemma test_nonneg (S : Finset (Equiv.Perm I)) (j : I) {w : I → ℝ} (hw : ∀ y, 0 ≤ w y) :
    0 ≤ test S j w :=
  sum_nonneg fun y _ => mul_nonneg (marginal_mem _ _ _).1 (hw y)

/-- Disintegration over the exposed partner, including empty fibres. -/
lemma marginal_tower (S : Finset (Equiv.Perm I)) (i j y : I) :
    ∑ a, marginal S i a * marginal (edgeSlice S i a) j y = marginal S j y := by
  have ht := partition_target S (fun p => p i) univ j y
  have z : S.filter (fun p => p i ∉ univ) = ∅ := by simp
  have zz : size (edgeSlice (∅ : Finset (Equiv.Perm I)) j y) = 0 := by simp [size,edgeSlice]
  rw [z,zz,zero_add] at ht
  change (∑ a, size (edgeSlice (edgeSlice S i a) j y)) = size (edgeSlice S j y) at ht
  calc
    _ = ∑ a, size (edgeSlice (edgeSlice S i a) j y) / size S := by
      apply sum_congr rfl
      intro a _
      rw [edgeSlice_mass _ j y,marginal,div_mul_eq_mul_div]
    _ = _ := by simp_rw [div_eq_mul_inv];rw [← sum_mul,ht,marginal,div_eq_mul_inv]

theorem test_tower (S : Finset (Equiv.Perm I)) (i j : I) (w : I → ℝ) :
    ∑ a, marginal S i a * test (edgeSlice S i a) j w = test S j w := by
  simp only [test, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul,marginal_tower]

/-- A change of law with pointwise relative error ε introduces at most
ε times the present test value as one-step absolute drift. -/
theorem test_drift (S : Finset (Equiv.Perm I)) (i j : I) {w q : I → ℝ} {ε : ℝ}
    (hw : ∀ y, 0 ≤ w y) (hq : ∀ a, |q a - marginal S i a| ≤ ε * marginal S i a) :
    |(∑ a, q a * test (edgeSlice S i a) j w) - test S j w| ≤ ε * test S j w := by
  conv_lhs => rhs; rw [← test_tower S i j w]
  conv_rhs => rhs; rw [← test_tower S i j w]
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a _ => ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (test_nonneg _ _ hw),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hq a) (test_nonneg _ _ hw)

theorem marginal_band (hd : Dense G d) (ht : 24*d ≤ Fintype.card I)
    (hn : 4 ≤ Fintype.card I) (hg : G j y) :
    1 ≤ 2 * (Fintype.card I : ℝ) * marginal (All G) j y ∧
      marginal (All G) j y ≤ 2 / (Fintype.card I : ℝ) := by
  have he := relative_error hd (by omega) hg
  have hp : (4:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hn' : (0:ℝ) < Fintype.card I := by linarith
  have hx : (4 * (d:ℝ) + 1) / (Fintype.card I : ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ hn' (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show (4*d+1)*2 ≤ 1*Fintype.card I by omega)
  obtain ⟨hl,hu⟩ := abs_le.mp (he.trans hx)
  constructor
  · linarith
  · rw [le_div_iff₀ hn']; linarith

/-- Surviving coefficients have small *relative* changes, while the one
removed coefficient has an absolute change at most 2/t. -/
lemma coefficient_change (hd : Dense G d) (ht : 24*d ≤ Fintype.card I)
    (hn : 4 ≤ Fintype.card I) (hi : i ≠ j) (hg : G i a) (y : I) :
    |marginal (Through G i a) j y - marginal (All G) j y| ≤
      512 / (Fintype.card I : ℝ) * marginal (All G) j y +
        if y = a then 2 / (Fintype.card I : ℝ) else 0 := by
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast (show 0 < Fintype.card I by omega)
  by_cases h : G j y
  · obtain ⟨u,v⟩ := marginal_band hd ht hn h
    by_cases hy : y = a
    · subst y
      have he : edgeSlice (Through G i a) j a = ∅ := by
        ext p
        simp only [edgeSlice,Through,mem_filter,notMem_empty,iff_false]
        exact fun ⟨⟨_,hi'⟩,hj'⟩ => hi (p.injective (hi'.trans hj'.symm))
      have hm : marginal (Through G i a) j a = 0 := by rw [marginal,he];simp [size]
      rw [hm,zero_sub,abs_neg,abs_of_nonneg (marginal_mem _ _ _).1,ite_eq_left rfl]
      exact v.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (marginal_mem _ _ _).1))
    rw [ite_eq_right hy,add_zero]
    apply (perturbation_of_allowed hd ht hi (Ne.symm hy) hg).trans
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_le_mul_of_nonneg_right u hp.le]
  · rw [impossible h (show Through G i a ⊆ All G from filter_subset _ _),
      impossible h (Subset.refl _),sub_zero,abs_zero,mul_zero,zero_add]
    split <;> positivity

theorem test_change (hd : Dense G d) (ht : 24*d ≤ Fintype.card I)
    (hn : 4 ≤ Fintype.card I) (hi : i ≠ j) (hg : G i a) {w : I → ℝ}
    (hw : ∀ y, 0 ≤ w y) :
    |test (Through G i a) j w - test (All G) j w| ≤
      512 / (Fintype.card I : ℝ) * test (All G) j w +
      2 / (Fintype.card I : ℝ) * w a := by
  rw [test,test,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, (512 / (Fintype.card I : ℝ) * (marginal (All G) j y * w y) +
        if y = a then 2 / (Fintype.card I : ℝ) * w a else 0) := by
      refine sum_le_sum fun y _ => ?_
      rw [← sub_mul,abs_mul,abs_of_nonneg (hw y)]
      apply (mul_le_mul_of_nonneg_right (coefficient_change hd ht hn hi hg y) (hw y)).trans
      by_cases h : y = a <;> simp [h,add_mul,mul_assoc]
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


/-- The accepted conditional mean of a quantity taking values in [0,1].
The accepted and rejected contributions are their original mass-weighted
sums, so this bound does not depend on the number of attempted resamples. -/
lemma rejection_bound {p r x : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Icc (0:ℝ) r) :
    |(p - x) / (1-r) - p| ≤ 2*r := by
  have h : 0 < 1-r := by linarith [hr.2]
  rw [div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h,abs_le]
  constructor
  · nlinarith [hx.2,mul_nonneg hp.1 hr.1, mul_le_mul_of_nonneg_left hr.2 hr.1]
  · nlinarith [hx.1,mul_le_mul_of_nonneg_left hp.2 hr.1, mul_le_mul_of_nonneg_left hr.2 hr.1]

/-- The vector x records the rejected contribution to every edge marginal.
Here x vanishes at forbidden partners because every draw uses an allowed edge. -/
theorem drift_after_rejection (hd : Dense G d) (ht : 24*d ≤ Fintype.card I)
    (hn : 4 ≤ Fintype.card I) (i j : I) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/2))
    {w x : I → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hx : ∀ a, x a ∈ Set.Icc (0:ℝ) r) (hz : ∀ a, ¬ G i a → x a = 0) :
    |(∑ a, ((marginal (All G) i a - x a) / (1-r)) * test (Through G i a) j w)
      - test (All G) j w| ≤ 4 * (Fintype.card I : ℝ) * r * test (All G) j w := by
  refine test_drift (All G) i j
    (q := fun a => (marginal (All G) i a - x a) / (1-r)) hw ?_
  intro a
  by_cases hg : G i a
  · apply (rejection_bound (marginal_mem _ _ _) hr (hx a)).trans
    have hv := mul_le_mul_of_nonneg_right (marginal_band hd ht hn hg).1 hr.1
    linarith
  · rw [impossible hg (Subset.refl _),hz a hg]
    simp

section Mixture
variable {C : Type*} [Fintype C]

/-- Add a family of bounds while keeping the same common lower bound m on
the residual sizes. Different colours may have different cardinalities. -/
lemma sum_changes {m : ℝ} (hm : 0 < m) {t v w q : C → ℝ}
    (ht : ∀ l, m ≤ t l) (hv : ∀ l, 0 ≤ v l) (hw : ∀ l, 0 ≤ w l)
    (hc : ∀ l, |q l - v l| ≤ 512 / t l * v l + 2 / t l * w l) :
    |(∑ l, q l) - ∑ l, v l| ≤ 512 / m * ∑ l, v l + 2 / m * ∑ l, w l := by
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun l _ => (hc l).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) hm (ht l)) (hv l))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hm (ht l)) (hw l))

theorem combined_test_change {J : C → Type*} [∀ l, DecidableEq (J l)] [∀ l, Fintype (J l)]
    {F : ∀ l, J l → J l → Prop} {i j a : ∀ l, J l} {w : ∀ l, J l → ℝ}
    {d : C → ℕ} {m : ℝ} (hm : 0 < m)
    (hsize : ∀ l, m ≤ (Fintype.card (J l) : ℝ)) (hd : ∀ l, Dense (F l) (d l))
    (ht : ∀ l, 24*d l ≤ Fintype.card (J l)) (hn : ∀ l, 4 ≤ Fintype.card (J l))
    (hi : ∀ l, i l ≠ j l) (hg : ∀ l, F l (i l) (a l)) (hw : ∀ l y, 0 ≤ w l y) :
    |(∑ l, test (Through (F l) (i l) (a l)) (j l) (w l)) -
       ∑ l, test (All (F l)) (j l) (w l)| ≤
      512 / m * ∑ l, test (All (F l)) (j l) (w l) + 2 / m * ∑ l, w l (a l) :=
  sum_changes hm hsize (fun l => test_nonneg _ _ (hw l)) (fun l => hw l (a l)) fun l =>
    test_change (hd l) (ht l) (hn l) (hi l) (hg l) (hw l)

end Mixture


end RotaSeries.P05.Matching
