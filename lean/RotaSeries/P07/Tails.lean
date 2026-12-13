module
public import RotaSeries.P07.Moments

/-! Two-sided concentration with a finite variance proxy for rounded samples. -/
@[expose] public section
namespace RotaSeries.P07.Rounding
open Finset RotaSeries.P02
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {β : Type*} [DecidableEq β]
variable {F : Finset (Finset β)} {p : Finset β → ℝ} {x : β → ℝ}

def deviation (D : Finset β) (x w : β → ℝ) (A : Finset β) :=
  (∑ i ∈ D, w i * inc A i) - ∑ i ∈ D, w i * x i

theorem exp_factor {b r C w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hc : w ≤ C)
    (hr : |r| * C ≤ 1) :
    1 + (Real.exp (r*w) - 1)*b ≤ Real.exp (r*(w*b) + (r*C)^2*b) := by
  have hm : |r*w| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg r)).trans hr
  have he := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le hm)
  have hsq : (r*w)^2 ≤ (r*C)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hc 2) (sq_nonneg _)
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_right (he.trans hsq) hb]

theorem centered_mgf (h : Tests F p x) (hx : Cube x) (D : Finset β) (w : β → ℝ)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hc : ∀ i ∈ D, w i ≤ C)
    {r : ℝ} (hr : |r| * C ≤ 1) :
    (∑ A ∈ F, p A * Real.exp (r * deviation D x w A)) ≤
      Real.exp ((r*C)^2 * ∑ i ∈ D, x i) := by
  let m := ∑ i ∈ D, w i * x i
  have ht := mgf h D w hw r
  have hp : (∏ i ∈ D, (1 + (Real.exp (r*w i) - 1) * x i)) ≤
      ∏ i ∈ D, Real.exp (r*(w i*x i)+(r*C)^2*x i) := by
    apply prod_le_prod₀
    · intro i _
      have he := Real.exp_pos (r*w i)
      nlinarith only [(hx i).2, mul_nonneg he.le (hx i).1]
    · exact fun i hi => exp_factor (hx i).1 (hw i) (hc i hi) hr
  rw [← Real.exp_sum,sum_add_distrib,← mul_sum,← mul_sum] at hp
  apply le_of_eq_of_le _ ((mul_le_mul_of_nonneg_right (ht.trans hp) (Real.exp_pos (-(r*m))).le).trans_eq ?_)
  · rw [sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_assoc,← Real.exp_add]
    unfold deviation m
    rw [mul_sub,mul_sum]
    simp only [mul_assoc,sub_eq_add_neg]
  · rw [← Real.exp_add]
    unfold m
    congr 1
    ring

theorem tails (h : Tests F p x) (hx : Cube x) (hn : ∀ A ∈ F, 0 ≤ p A)
    (D : Finset β) (w : β → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : ∀ i ∈ D, w i ≤ C) {r : ℝ} (hr : 0 ≤ r) (hsmall : r * C ≤ 1)
    (u : ℝ) :
    (∑ A ∈ F, if u ≤ |deviation D x w A| then p A else 0) ≤
      2 * Real.exp ((r*C)^2 * (∑ i ∈ D, x i) - r*u) := by
  have ha := centered_mgf h hx D w hw hc (r:=r) (by rwa [abs_of_nonneg hr])
  have hb := centered_mgf h hx D w hw hc (r:=-r) (by rwa [abs_neg,abs_of_nonneg hr])
  rw [neg_mul,neg_sq] at hb
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),two_mul,sum_mul]
  refine le_trans ?_ (add_le_add ha hb)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro A hA
  have hp := hn A hA
  split
  · next hu =>
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hp
      rcases le_total 0 (deviation D x w A) with hu'|hu'
      · rw [abs_of_nonneg hu'] at hu
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hr)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_nonpos hu'] at hu
        rw [neg_mul,← mul_neg]
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hr)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
  · rw [zero_mul]
    exact add_nonneg (mul_nonneg hp (Real.exp_pos _).le) (mul_nonneg hp (Real.exp_pos _).le)

end
end RotaSeries.P07.Rounding
