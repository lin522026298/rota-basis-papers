module
public import RotaSeries.P07.Rounding

/-! A pairwise bound on the loss of higher joint inclusion probabilities. -/
@[expose] public section
namespace RotaSeries.P07.Rounding
open Finset RotaSeries.P02 RotaSeries.Common RotaSeries.Common.FinMatroid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {β : Type*} [DecidableEq β]
variable {x y z : β → ℝ} {t : ℝ} {u v : β}

def gap (x y z : β → ℝ) (t : ℝ) (f : (β → ℝ) → ℝ) :=
  f x - (t*f y + (1-t)*f z)

def pair (i j : β) (w : β → ℝ) : ℝ := w i * w j
def joint (S : Finset β) (w : β → ℝ) : ℝ := ∏ i ∈ S, w i

lemma Step.rest (h : Step x y z t u v) (S : Finset β) (hu : u ∉ S) (hv : v ∉ S) :
    joint S y = joint S x ∧ joint S z = joint S x := by
  have he : ∀ i ∈ S, y i = x i ∧ z i = x i := by
    intro i hi
    have a : i ≠ u := by grind
    have b : i ≠ v := by grind
    rw [h.mean,h.same i a b]; constructor <;> ring
  exact ⟨prod_congr rfl fun i hi => (he i hi).1,prod_congr rfl fun i hi => (he i hi).2⟩

lemma Step.one (h : Step x y z t u v) (S : Finset β) (hu : u ∈ S) (hv : v ∉ S) :
    gap x y z t (joint S) = 0 := by
  have hr := h.rest (S.erase u) (notMem_erase _ _) (fun h' => hv (mem_of_mem_erase h'))
  have fact (w : β → ℝ) : joint S w = w u * joint (S.erase u) w :=
    (mul_prod_erase S w hu).symm
  unfold gap
  rw [fact,fact y,fact z,hr.1,hr.2,h.mean u]
  ring

lemma Step.flip (h : Step x y z t u v) : Step x y z t v u :=
  ⟨h.ty,h.tz,h.ne.symm,h.cy,h.cz,h.mean,fun i a b => h.same i b a,by linarith [h.total]⟩

lemma Step.gain (h : Step x y z t u v) :
    0 ≤ gap x y z t (pair u v) := by
  have e : y v = z u + z v - y u := by linarith [h.total]
  unfold gap pair
  rw [h.mean u,h.mean v,e]
  exact le_of_le_of_eq (mul_nonneg (mul_nonneg h.ty h.tz) (sq_nonneg (y u-z u))) (by ring)

lemma Step.bound (h : Step x y z t u v) (S : Finset β) :
    0 ≤ gap x y z t (joint S) ∧
    (gap x y z t (joint S) = 0 ∨
      (u ∈ S ∧ v ∈ S ∧ gap x y z t (joint S) ≤ gap x y z t (pair u v))) := by
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · let T := (S.erase u).erase v
      have hv' : v ∈ S.erase u := mem_erase.mpr ⟨h.ne.symm,hv⟩
      have hr := h.rest T (fun a => notMem_erase _ _ (mem_of_mem_erase a)) (notMem_erase _ _)
      have fact (w : β → ℝ) : joint S w = pair u v w * joint T w := by
        unfold joint pair T
        rw [← mul_prod_erase S w hu,← mul_prod_erase (S.erase u) w hv',mul_assoc]
      have he : gap x y z t (joint S) = gap x y z t (pair u v) * joint T x := by
        unfold gap
        rw [fact,fact y,fact z,hr.1,hr.2]
        ring
      have h0 : 0 ≤ joint T x := prod_nonneg (fun i _ => (h.cube i).1)
      have h1 : joint T x ≤ 1 := prod_le_one₀ (fun i _ => (h.cube i).1)
        (fun i _ => (h.cube i).2)
      rw [he]
      exact ⟨mul_nonneg h.gain h0,Or.inr ⟨hu,hv,mul_le_of_le_one_right h.gain h1⟩⟩
    · simp [h.one S hu hv]
  · by_cases hv : v ∈ S
    · simp [h.flip.one S hv hu]
    · have e : gap x y z t (joint S) = 0 := by
        unfold gap
        rw [(h.rest S hu hv).1,(h.rest S hu hv).2]
        ring
      simp [e]

theorem joint_test (S : Finset β) : ConcaveTest (joint S) :=
  fun _ _ _ _ _ _ h => sub_nonneg.mp (h.bound S).1

theorem pair_test {i j : β} (h : i ≠ j) : ConcaveTest (pair i j) := by
  have he : pair i j = joint {i,j} := by funext w; simp [joint,pair,h]
  rw [he]; exact joint_test _

def energy (S : Finset β) (w : β → ℝ) := ∑ a ∈ S.offDiag, pair a.1 a.2 w

theorem deficit_test (S : Finset β) : ConcaveTest (fun w => energy S w - joint S w) := by
  intro x y z t u v h
  have hnn : ∀ a ∈ S.offDiag, 0 ≤ gap x y z t (pair a.1 a.2) :=
    fun _ ha => sub_nonneg.mpr (pair_test (mem_offDiag.mp ha).2.2 _ _ _ _ _ _ h)
  have he : gap x y z t (energy S) = ∑ a ∈ S.offDiag, gap x y z t (pair a.1 a.2) := by
    unfold gap energy
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  have hl : gap x y z t (joint S) ≤ gap x y z t (energy S) := by
    rw [he]
    rcases (h.bound S).2 with hh|⟨hu,hv,hg⟩
    · rw [hh]; exact sum_nonneg hnn
    · exact hg.trans (single_le_sum hnn (show (u,v) ∈ S.offDiag from
        mem_offDiag.mpr ⟨hu,hv,h.ne⟩))
  unfold gap at hl
  linarith only [hl]

def loss (F : Finset (Finset β)) (p : Finset β → ℝ) (x : β → ℝ)
    (i j : β) := x i * x j - ∑ A ∈ F, p A * (inc A i * inc A j)

def Incl (F : Finset (Finset β)) (p : Finset β → ℝ) (S : Finset β) :=
  ∑ A ∈ F, p A * (if S ⊆ A then (1 : ℝ) else 0)

lemma joint_inc (S A : Finset β) : joint S (inc A) = if S ⊆ A then 1 else 0 := by
  by_cases h : S ⊆ A
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi => by simp [inc,h hi]
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero hi (by simp [inc,hi'])

variable {F : Finset (Finset β)} {p : Finset β → ℝ}
def Tests (F : Finset (Finset β)) (p : Finset β → ℝ) (x : β → ℝ) :=
  ∀ f, ConcaveTest f → ∑ A ∈ F, p A * f (inc A) ≤ f x

theorem loss_nn (h : Tests F p x) {i j : β} (he : i ≠ j) : 0 ≤ loss F p x i j :=
  sub_nonneg.mpr (h _ (pair_test he))

theorem joint_loss (h : Tests F p x) (S : Finset β) :
    0 ≤ (∏ i ∈ S, x i) - Incl F p S ∧
    (∏ i ∈ S, x i) - Incl F p S ≤ ∑ a ∈ S.offDiag, loss F p x a.1 a.2 := by
  have hn := h _ (joint_test S)
  have ht := h _ (deficit_test S)
  simp only [joint_inc, mul_sub, sum_sub_distrib] at hn ht
  have he : (∑ a ∈ S.offDiag, loss F p x a.1 a.2) =
      energy S x - ∑ A ∈ F, p A * energy S (inc A) := by
    unfold loss energy pair
    rw [sum_sub_distrib]
    simp only [mul_sum]
    rw [sum_comm (s:=S.offDiag) (t:=F)]
  rw [he]
  unfold joint at hn ht
  unfold Incl
  exact ⟨sub_nonneg.mpr hn, by linarith only [ht]⟩

theorem local_lower (h : Tests F p x) (S : Finset β) {a b : ℝ}
    (ha : 0 ≤ a) (hl : ∀ i ∈ S, a ≤ x i)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → loss F p x i j ≤ b) :
    a ^ S.card - S.offDiag.card * b ≤ Incl F p S := by
  have hp : a ^ S.card ≤ ∏ i ∈ S, x i := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun i _ => ha) hl
  have hq : (∑ ij ∈ S.offDiag, loss F p x ij.1 ij.2) ≤ S.offDiag.card * b := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun ij hm =>
      let h' := mem_offDiag.mp hm
      hb _ h'.1 _ h'.2.1 h'.2.2)
  linarith only [hp,hq,(joint_loss h S).2]

lemma inc_sum (A D : Finset β) (h : A ⊆ D) :
    (∑ i ∈ D, inc A i) = A.card := by
  simp [inc,inter_eq_right.mpr h]

theorem loss_sum (D : Finset β) (r : ℝ) (hc : ∀ A ∈ F, A ⊆ D ∧ (A.card : ℝ) = r)
    (hx : ∑ i ∈ D, x i = r) (hm : ∀ i, ∑ A ∈ F, p A * inc A i = x i)
    {i : β} (hi : i ∈ D) :
    (∑ j ∈ D.erase i, loss F p x i j) = x i * (1-x i) := by
  have hz : (∑ j ∈ D, loss F p x i j) = 0 := by
    unfold loss
    rw [sum_sub_distrib,← mul_sum,hx,sum_comm (s:=D) (t:=F)]
    have hsum : (∑ A ∈ F, ∑ j ∈ D, p A * (inc A i * inc A j)) =
        (∑ A ∈ F, p A * inc A i) * r := by
      rw [sum_mul]
      refine sum_congr rfl fun A hA => ?_
      rw [← mul_sum,← mul_sum,inc_sum A D (hc A hA).1,(hc A hA).2,mul_assoc]
    rw [hsum,hm,sub_self]
  have hd : loss F p x i i = x i * x i - x i := by
    have he : ∀ A, inc A i * inc A i = inc A i := fun A => by
      unfold inc
      split <;> simp
    simp only [loss,he,hm]
  rw [← add_sum_erase D _ hi,hd] at hz
  linarith only [hz]

/-- There are at most 1/(4b) incompatible partners of any element. -/
theorem few_bad (D : Finset β) (r : ℝ) (hc : ∀ A ∈ F, A ⊆ D ∧ (A.card : ℝ) = r)
    (hx : ∑ i ∈ D, x i = r) (hm : ∀ i, ∑ A ∈ F, p A * inc A i = x i)
    (h : Tests F p x) {i : β} (hi : i ∈ D) (b : ℝ) :
    (((D.erase i).filter (fun j => b < loss F p x i j)).card : ℝ) * b ≤ 1/4 := by
  let T := (D.erase i).filter (fun j => b < loss F p x i j)
  have he : (∑ j ∈ T, b) ≤ ∑ j ∈ T, loss F p x i j :=
    sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
  have hl := sum_le_sum_of_subset_of_nonneg (show T ⊆ D.erase i from filter_subset _ _)
    (fun j hj _ => loss_nn h (mem_erase.mp hj).1.symm)
  rw [loss_sum D r hc hx hm hi] at hl
  rw [sum_const,nsmul_eq_mul] at he
  exact (he.trans hl).trans (by nlinarith [sq_nonneg (x i - 1/2)])

end
end RotaSeries.P07.Rounding
