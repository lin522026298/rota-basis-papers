module
public import RotaSeries.P05.PerturbationCorrection

/-! Exact marginal preservation under a small exceptional event.
Pairwise independence suffices. Each coordinate keeps its entire law
after the correction, so averages over repetitions also keep their means. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Correction
open Finset
open scoped Classical
variable {Ω J : Type*} {V : J → Type*} [∀ i, DecidableEq (V i)]

/-- The indicator of one outcome of one draw. -/
def indicator (X : ∀ i, Ω → V i) (z : Ω) (e : Σ i, V i) : ℝ :=
  if X e.1 z = e.2 then 1 else 0

def centred (X : ∀ i, Ω → V i) (p : (Σ i, V i) → ℝ) (z : Ω) (e : Σ i, V i) : ℝ :=
  indicator X z e - p e

def component (X : ∀ i, Ω → V i) (p : (Σ i, V i) → ℝ) (i : J) (z : Ω)
    (e : Σ i, V i) : ℝ := if i = e.1 then centred X p z e else 0

variable [Fintype Ω] {X : ∀ i, Ω → V i} {p : (Σ i, V i) → ℝ} {μ : Ω → ℝ}

/-- First and mixed second moments of the indicator variables. -/
structure PairwiseLaw (μ : Ω → ℝ) (X : ∀ i, Ω → V i) (p : (Σ i, V i) → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ μ z
  total : ∑ z, μ z = 1
  law : ∀ e, ∑ z, μ z * indicator X z e = p e
  indep : ∀ e e' : Σ i, V i, e.1 ≠ e'.1 →
    ∑ z, μ z * indicator X z e * indicator X z e' = p e * p e'

lemma PairwiseLaw.centred_mean (h : PairwiseLaw μ X p) :
    ∑ z, μ z • centred X p z = 0 := by
  ext e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,centred,Pi.zero_apply]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,h.law,h.total,one_mul,sub_self]

lemma PairwiseLaw.project (h : PairwiseLaw μ X p) (i : J) (z : Ω) :
    ∑ x, (μ x * indicator X x ⟨i,X i z⟩) • centred X p x =
      p ⟨i,X i z⟩ • component X p i z := by
  ext ⟨j,b⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,component,centred]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,h.law]
  by_cases he : i = j
  · subst j
    have ht (x : Ω) : μ x * indicator X x ⟨i,X i z⟩ * indicator X x ⟨i,b⟩ =
        μ x * indicator X x ⟨i,X i z⟩ * indicator X z ⟨i,b⟩ := by
      by_cases hx : X i x = X i z <;> simp [indicator,hx]
    simp_rw [ht]
    rw [← sum_mul,h.law,ite_true,mul_sub]
  rw [h.indep _ _ he,ite_eq_right he,sub_self,mul_zero]

lemma PairwiseLaw.projection_bound (h : PairwiseLaw μ X p) (i : J) (z : Ω)
    (f : StrongDual ℝ ((Σ i, V i) → ℝ)) :
    p ⟨i,X i z⟩ * |f (component X p i z)| ≤ ∑ x, μ x * |f (centred X p x)| := by
  let e : Σ i, V i := ⟨i,X i z⟩
  have hp : 0 ≤ p e := by
    rw [← h.law]
    apply sum_nonneg
    intro x _
    apply mul_nonneg (h.nonneg x)
    unfold indicator;split <;> norm_num
  have hc := congrArg f (h.project i z)
  simp only [map_sum,map_smul,smul_eq_mul] at hc
  change p e * _ ≤ _
  rw [← abs_of_nonneg hp,← abs_mul]
  dsimp [e]
  rw [← hc]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (h.nonneg x)]
  by_cases hx : X i x = X i z
  · simp [indicator,hx]
  simp only [indicator,ite_eq_right hx,abs_zero,mul_zero,zero_mul]
  exact mul_nonneg (h.nonneg _) (abs_nonneg _)

variable [Fintype J]

lemma PairwiseLaw.domination (h : PairwiseLaw μ X p) {q : ℝ} (hq : 0 < q)
    (ha : ∀ i z, q ≤ p ⟨i,X i z⟩) (f : StrongDual ℝ ((Σ i, V i) → ℝ)) (z : Ω) :
    |f (centred X p z)| ≤ (Fintype.card J : ℝ)/q * ∑ x, μ x * |f (centred X p x)| := by
  have hx : centred X p z = ∑ i, component X p i z := by
    ext e
    simp [Finset.sum_apply,component]
  conv_lhs => rw [hx,map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hq,sum_mul]
  calc
    _ ≤ ∑ _i : J, ∑ x, μ x * |f (centred X p x)| := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right (ha i z) (abs_nonneg _)) (h.projection_bound i z f)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]

/-- Remove all bad outcomes. Keep the law of every draw *exactly*, and
increase no joint event probability by more than a factor of two.
If a row is sampled s times, the coordinate set J indexes the separate
draws, so its size is the number of rows times s. -/
theorem restore [∀ i, Fintype (V i)] (h : PairwiseLaw μ X p) {q : ℝ} (hq : 0 < q)
    (ha : ∀ i z, q ≤ p ⟨i,X i z⟩) (bad : Ω → Prop)
    (hb : loss μ bad ≤ 1/6) (hsmall : 5 * (Fintype.card J : ℝ) * loss μ bad ≤ q) :
    ∃ ν : Ω → ℝ, (∀ z, 0 ≤ ν z) ∧ (∑ z, ν z = 1) ∧
      (∀ z, bad z → ν z = 0) ∧ (∀ z, ν z ≤ 2 * μ z) ∧
      (∀ e, ∑ z, ν z * indicator X z e = p e) := by
  have hk : 5 * ((Fintype.card J : ℝ)/q) * loss μ bad ≤ 1 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hq,one_mul]
    exact hsmall
  obtain ⟨ν,hn,hm,hb',hd,hz⟩ := correct_moments h.nonneg h.total hb hk
    (centred X p) h.centred_mean (h.domination hq ha)
  refine ⟨ν,hn,hm,hb',hd,fun e => ?_⟩
  have he := congrFun hz e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,centred,Pi.zero_apply,mul_sub] at he
  rw [sum_sub_distrib,← sum_mul,hm,one_mul] at he
  exact sub_eq_zero.mp he

/-- Any event can be estimated under the original law at a cost of two. -/
lemma event_bound {ν : Ω → ℝ} (hd : ∀ z, ν z ≤ 2 * μ z) (event : Ω → Prop) :
    loss ν event ≤ 2 * loss μ event := by
  rw [loss,loss,mul_sum]
  apply sum_le_sum
  intro z _
  by_cases he : event z
  · simpa [he] using hd z
  simp [he]

end RotaSeries.P05.Correction
