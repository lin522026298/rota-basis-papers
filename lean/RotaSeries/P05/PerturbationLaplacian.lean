module
public import RotaSeries.P05.PerturbationControl

/-! Quadratic-form version of the stopped increment estimate.
The colours in C are precisely those changing at the step under study.
Other colours cancel in the difference and have nonnegative old energy.
Both endpoints are counted in degrees, even for a loop. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Matching
open Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

def degree (u v : C → V) (z : V) : ℕ :=
  (univ.filter (fun l => u l = z)).card + (univ.filter (fun l => v l = z)).card

omit [DecidableEq V] in
lemma normSum_nonneg (x : V → ℝ) : 0 ≤ ∑ z, x z ^ 2 :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma endpoint_sum (u : C → V) (x : V → ℝ) :
    ∑ l, x (u l)^2 = ∑ z, ((univ.filter (fun l => u l = z)).card : ℝ) * x z ^ 2 := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_fiberwise' univ u (fun z => x z^2)).symm

/-- A multigraph of degree at most D has Laplacian quadratic form ≤2D‖x‖². -/
theorem removed_energy (u v : C → V) {D : ℝ} (hD : ∀ z, (degree u v z : ℝ) ≤ D)
    (x : V → ℝ) : ∑ l, (x (u l) - x (v l))^2 ≤ 2*D * ∑ z, x z^2 := by
  calc
    _ ≤ ∑ l, 2 * (x (u l)^2 + x (v l)^2) := by
      refine sum_le_sum fun l _ => ?_
      nlinarith [sq_nonneg (x (u l) + x (v l))]
    _ = 2 * ∑ z, (degree u v z : ℝ) * (x z)^2 := by
      rw [← mul_sum,sum_add_distrib,endpoint_sum u,endpoint_sum v,← sum_add_distrib]
      simp [degree,add_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hD z) (sq_nonneg _)

variable {J : C → Type*} [∀ l, DecidableEq (J l)] [∀ l, Fintype (J l)]

/-- Sum of the expected single-edge Laplacians evaluated on x. -/
def lap (S : ∀ l, Finset (Equiv.Perm (J l))) (j : ∀ l, J l)
    (u v : ∀ l, J l → V) (x : V → ℝ) : ℝ :=
  ∑ l, test (S l) (j l) fun y => (x (u l y) - x (v l y))^2

/-- Bound for a single step, uniform over all x. Thus if the old operator
norm is at most K and the removed degree at most D, the quadratic form of
the increment is between ±(512K+4D)‖x‖²/m. -/
theorem laplacian_change {F : ∀ l, J l → J l → Prop} {i j a : ∀ l, J l}
    {d : C → ℕ} {m K D : ℝ} (hm : 0 < m)
    (hsize : ∀ l, m ≤ (Fintype.card (J l) : ℝ)) (hd : ∀ l, Dense (F l) (d l))
    (ht : ∀ l, 24*d l ≤ Fintype.card (J l)) (hn : ∀ l, 4 ≤ Fintype.card (J l))
    (hi : ∀ l, i l ≠ j l) (hg : ∀ l, F l (i l) (a l))
    (u v : ∀ l, J l → V)
    (hD : ∀ z, (degree (fun l => u l (a l)) (fun l => v l (a l)) z : ℝ) ≤ D)
    (hK : ∀ x, lap (fun l => All (F l)) j u v x ≤ K * ∑ z, x z^2)
    (x : V → ℝ) :
    |lap (fun l => Through (F l) (i l) (a l)) j u v x - lap (fun l => All (F l)) j u v x|
      ≤ (512*K+4*D)/m * ∑ z, x z^2 := by
  have h := combined_test_change hm hsize hd ht hn hi hg
    (w := fun l y => (x (u l y) - x (v l y))^2) (fun l y => sq_nonneg _)
  apply h.trans
  have b₁ := mul_le_mul_of_nonneg_left (hK x) (show 0 ≤ 512/m by positivity)
  have b₂ := mul_le_mul_of_nonneg_left (removed_energy _ _ hD x) (show 0 ≤ 2/m by positivity)
  apply (add_le_add b₁ b₂).trans
  exact le_of_eq (by ring)

/-- The same calculation for an incidence test, or any bounded nonnegative
test whose contribution on the removed edges has total at most D. -/
theorem incidence_change {F : ∀ l, J l → J l → Prop} {i j a : ∀ l, J l}
    {d : C → ℕ} {m K D : ℝ} (hm : 0 < m)
    (hsize : ∀ l, m ≤ (Fintype.card (J l) : ℝ)) (hd : ∀ l, Dense (F l) (d l))
    (ht : ∀ l, 24*d l ≤ Fintype.card (J l)) (hn : ∀ l, 4 ≤ Fintype.card (J l))
    (hi : ∀ l, i l ≠ j l) (hg : ∀ l, F l (i l) (a l))
    {w : ∀ l, J l → ℝ} (hw : ∀ l y, 0 ≤ w l y)
    (hD : ∑ l, w l (a l) ≤ D)
    (hK : ∑ l, test (All (F l)) (j l) (w l) ≤ K) :
    |(∑ l, test (Through (F l) (i l) (a l)) (j l) (w l)) -
       ∑ l, test (All (F l)) (j l) (w l)| ≤ (512*K+2*D)/m := by
  apply (combined_test_change hm hsize hd ht hn hi hg hw).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hK (show 0 ≤ 512/m by positivity))
    (mul_le_mul_of_nonneg_left hD (show 0 ≤ 2/m by positivity))).trans
  exact le_of_eq (by ring)

/-- Centering doubles a bound on an increment, pointwise in each test. -/
lemma center_change {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) {b : ℝ}
    (hx : ∀ a, |x a| ≤ b) (a : Ω) :
    |x a - ∑ z, p z * x z| ≤ 2*b := by
  have h : |∑ z, p z * x z| ≤ b := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ z, p z * b := by
        refine sum_le_sum fun z _ => ?_
        rw [abs_mul,abs_of_nonneg (hp z)]
        exact mul_le_mul_of_nonneg_left (hx z) (hp z)
      _ = b := by rw [← sum_mul, ht, one_mul]
  exact (abs_sub _ _).trans ((add_le_add (hx a) h).trans (by linarith))

private lemma square_step {a : ℝ} (ha : 0 < a) (B : ℝ) :
    (B / (a+1))^2 ≤ B^2/a - B^2/(a+1) := by
  have hp : 0 < a + 1 := by positivity
  rw [div_pow,div_le_iff₀ (by positivity),sub_mul,div_mul_eq_mul_div,
    show B^2/(a+1) * (a+1)^2 = B^2*(a+1) by
      rw [sq (a+1), ← mul_assoc, div_mul_cancel₀ _ hp.ne'],
    le_sub_iff_add_le, le_div_iff₀ ha]
  nlinarith [sq_nonneg B]

/-- The remaining size t runs from L+N down to L+1. Telescoping the
reciprocal sequence gives a bound independent of the number N of steps. -/
theorem square_budget {L B : ℝ} (hL : 0 < L) (N : ℕ) (b : ℕ → ℝ)
    (hb : ∀ k < N, |b k| ≤ B / (L + k + 1)) :
    ∑ k ∈ range N, (b k)^2 ≤ B^2/L := by
  calc
    _ ≤ ∑ k ∈ range N, (B^2/(L+k) - B^2/(L+↑(k+1 : ℕ))) := by
      refine sum_le_sum fun k hk => ?_
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      apply le_trans _ (square_step (by positivity) B)
      rw [← sq_abs (b k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb k (mem_range.mp hk)) _
    _ ≤ _ := by
      rw [sum_range_sub' (fun k => B^2/(L+k)), Nat.cast_zero, add_zero]
      exact sub_le_self _ (by positivity)

end RotaSeries.P05.Matching
