module
public import RotaSeries.P07.Joint
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Product moment comparison and simultaneous co-occurrence estimates.
The two exponential tails use the same law on bases. -/
@[expose] public section
namespace RotaSeries.P07.Rounding
open Finset RotaSeries.P02 RotaSeries.Common RotaSeries.Common.FinMatroid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {β : Type*} [DecidableEq β]
variable {x y z : β → ℝ} {t : ℝ} {u v : β}

def factor (a x : β → ℝ) (i : β) := 1 + a i * x i
def polynomial (S : Finset β) (a x : β → ℝ) := ∏ i ∈ S, factor a x i

lemma factor_nn (a : β → ℝ) (ha : ∀ i, -1 ≤ a i) (hx : Cube x) (i : β) :
    0 ≤ factor a x i := by
  unfold factor
  nlinarith only [mul_le_mul_of_nonneg_right (ha i) (hx i).1, (hx i).2]

lemma Step.factor_mean (h : Step x y z t u v) (a : β → ℝ) (i : β) :
    factor a x i = t * factor a y i + (1-t) * factor a z i := by
  unfold factor
  rw [h.mean]
  ring

lemma Step.factor_same (h : Step x y z t u v) (a : β → ℝ)
    (i : β) (hu : i ≠ u) (hv : i ≠ v) :
    factor a y i = factor a x i ∧ factor a z i = factor a x i := by
  unfold factor
  rw [h.mean,h.same i hu hv]
  constructor <;> ring

lemma Step.peel (h : Step x y z t u v) (a : β → ℝ)
    (S : Finset β) (hu : u ∈ S) (hv : v ∉ S) :
    gap x y z t (polynomial S a) = 0 := by
  have hr : ∀ i ∈ S.erase u, factor a y i = factor a x i ∧ factor a z i = factor a x i :=
    fun i hi => h.factor_same a i (mem_erase.mp hi).1 (by grind)
  have fy := prod_congr rfl (fun i hi => (hr i hi).1)
  have fz := prod_congr rfl (fun i hi => (hr i hi).2)
  unfold gap polynomial
  rw [← mul_prod_erase _ (factor a x) hu,← mul_prod_erase _ (factor a y) hu,
    ← mul_prod_erase _ (factor a z) hu,fy,fz,h.factor_mean a u]
  ring

theorem product_test (S : Finset β) (a : β → ℝ) (ha : ∀ i, -1 ≤ a i)
    (hs : ∀ i j, 0 ≤ a i * a j) : ConcaveTest (polynomial S a) := by
  intro x y z t u v h
  apply sub_nonneg.mp
  change 0 ≤ gap x y z t (polynomial S a)
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · have hv' : v ∈ S.erase u := mem_erase.mpr ⟨h.ne.symm,hv⟩
      let T := (S.erase u).erase v
      have hr : ∀ i ∈ T, factor a y i = factor a x i ∧ factor a z i = factor a x i :=
        fun i hi => h.factor_same a i (mem_erase.mp (mem_of_mem_erase hi)).1 (mem_erase.mp hi).1
      have fy := prod_congr rfl (fun i hi => (hr i hi).1)
      have fz := prod_congr rfl (fun i hi => (hr i hi).2)
      have hp : 0 ≤ ∏ i ∈ T, factor a x i := prod_nonneg fun i _ => factor_nn a ha h.cube i
      have fact (w : β → ℝ) : polynomial S a w =
          factor a w u * factor a w v * ∏ i ∈ T, factor a w i := by
        unfold polynomial T
        rw [← mul_prod_erase _ (factor a w) hu, ← mul_prod_erase _ (factor a w) hv',mul_assoc]
      apply le_of_le_of_eq (mul_nonneg (mul_nonneg (hs u v) h.gain) hp)
      unfold gap pair
      rw [fact,fact y,fact z,fy,fz]
      unfold factor
      rw [h.mean u,h.mean v]
      ring
    · exact (h.peel a S hu hv).symm.le
  · by_cases hv : v ∈ S
    · exact (h.flip.peel a S hv hu).symm.le
    · have hr : ∀ i ∈ S, factor a y i = factor a x i ∧ factor a z i = factor a x i :=
        fun i hi => h.factor_same a i (by grind) (by grind)
      unfold gap polynomial
      rw [prod_congr rfl (fun i hi => (hr i hi).1),prod_congr rfl (fun i hi => (hr i hi).2)]
      exact le_of_eq (by ring)

variable {F : Finset (Finset β)} {p : Finset β → ℝ}

theorem mgf (h : Tests F p x) (S : Finset β) (w : β → ℝ)
    (hw : ∀ i, 0 ≤ w i) (r : ℝ) :
    (∑ A ∈ F, p A * Real.exp (∑ i ∈ S, r * w i * inc A i)) ≤
    ∏ i ∈ S, (1 + (Real.exp (r*w i) - 1) * x i) := by
  let a := fun i => Real.exp (r*w i) - 1
  have ha : ∀ i, -1 ≤ a i := fun i => by unfold a; linarith [Real.exp_pos (r*w i)]
  have hs : ∀ i j, 0 ≤ a i * a j := by
    intro i j
    rcases le_total 0 r with hr|hr
    · have nn : ∀ i, 0 ≤ a i := fun i =>
        sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hr (hw i)))
      exact mul_nonneg (nn i) (nn j)
    · have np : ∀ i, a i ≤ 0 := fun i =>
        sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr (hw i)))
      exact mul_nonneg_of_nonpos_of_nonpos (np i) (np j)
  refine le_of_eq_of_le ?_ (h _ (product_test S a ha hs))
  apply sum_congr rfl
  intro A _
  congr 1
  rw [Real.exp_sum]
  unfold polynomial
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [factor,a,inc,hi]

/-- One distribution has the prescribed marginals, both moment bounds
and a bounded-degree graph controlling all finite joint inclusions. -/
theorem sampler (M : Matroid β) [M.Finite] (D : Finset β) (hD : M.E = (D : Set β))
    (x : β → ℝ) (hout : ∀ e ∉ D, x e = 0)
    (hx : ∀ A ⊆ D, ∑ e ∈ A, x e ≤ (rk M (A : Set β) : ℝ))
    (ht : ∑ e ∈ D, x e = (rank M : ℝ)) :
    let G := basisFamily M D
    ∃ q : Finset β → ℝ, (∀ A ∈ G, 0 ≤ q A) ∧ (∑ A ∈ G, q A) = 1 ∧
      (∀ i, ∑ A ∈ G, q A * inc A i = x i) ∧
      (∀ w : β → ℝ, (∀ i, 0 ≤ w i) → ∀ r : ℝ,
        (∑ A ∈ G, q A * Real.exp (∑ i ∈ D, r * w i * inc A i)) ≤
        ∏ i ∈ D, (1 + (Real.exp (r*w i) - 1) * x i)) ∧
      (∀ i ∈ D, ∀ b : ℝ,
        (((D.erase i).filter (fun j => b < loss G q x i j)).card : ℝ) * b ≤ 1/4) ∧
      (∀ S : Finset β, ∀ a b : ℝ, 0 ≤ a → (∀ i ∈ S, a ≤ x i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → loss G q x i j ≤ b) →
        a ^ S.card - S.offDiag.card * b ≤ Incl G q S) := by
  obtain ⟨_,q,hn,hu,hm,hq⟩ := base_law M D hD x hout hx ht
  intro G
  refine ⟨q,hn,hu,hm,fun w hw r => mgf hq D w hw r,?_,
    fun S _ _ h1 h2 h3 => local_lower hq S h1 h2 h3⟩
  refine fun _ hi b => few_bad D _ ?_ ht hm hq hi b
  intro A hA
  obtain ⟨hs,hb⟩ := mem_basisFamily.mp hA
  exact ⟨hs,congrArg Nat.cast (card_eq_rank_of_isBase hb)⟩

end
end RotaSeries.P07.Rounding
