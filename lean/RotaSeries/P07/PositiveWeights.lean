module
public import RotaSeries.P07.PositiveSpread
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Quantitative load estimates on one class

The off-diagonal weight w(e) is independent of the line pair. In the
volume application it is the reciprocal of n ρ p(e). Diagonal entries
require a different weight. Here all bounds are finite, with constants.
-/
@[expose] public section
namespace RotaSeries.P07.Positive
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E A : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] [DecidableEq A]

/-- A fractional decomposition up to error η on each present edge. -/
structure Loads (U : I → I → Prop) (V : I → Finset E) (lo hi η : ℝ)
    (W : I → I → E → ℝ) : Prop where
  range : ∀ i j e, U i j → e ∈ V i → e ∈ V j → lo ≤ W i j e ∧ W i j e ≤ hi
  cell : ∀ i j, U i j → |(∑ e ∈ V i ∩ V j, W i j e) - 1| ≤ η
  row : ∀ i e, e ∈ V i → |(∑ j ∈ line (U i) V e, W i j e) - 1| ≤ η
  col : ∀ j e, e ∈ V j → |(∑ i ∈ line (fun i => U i j) V e, W i j e) - 1| ≤ η

def weight (V : I → Finset E) (w : E → ℝ) (i j : I) (e : E) :=
  if i = j then ((V i).card : ℝ)⁻¹ else w e

/-- Statistics of the original sets, independently of how cells are
assigned. Matching row and column indices share a diagonal cell. -/
structure Weights (V : I → Finset E) (w : E → ℝ) (lo hi δ : ℝ) : Prop where
  pos : 0 ≤ lo
  posHi : 0 ≤ hi
  posErr : 0 ≤ δ
  size : ∀ i, (V i).Nonempty
  diag : ∀ i, lo ≤ ((V i).card : ℝ)⁻¹ ∧ ((V i).card : ℝ)⁻¹ ≤ hi
  inv : ∀ i e, e ∈ V i → lo ≤ w e ∧ w e ≤ hi
  pairs : ∀ i j, i ≠ j → |(∑ e ∈ V i ∩ V j, w e) - 1| ≤ δ

/-- Before correction, test only how often an opposite index contains e. -/
def Frequencies (U : I → I → Prop) (V : I → Finset E) (w : E → ℝ) (δ : ℝ) :=
  ∀ i e, e ∈ V i → |((line (U i) V e).card : ℝ) * w e - 1| ≤ δ

lemma weight_symm (V : I → Finset E) (w : E → ℝ) (i j : I) (e : E) :
    weight V w i j e = weight V w j i e := by
  by_cases h : i = j
  · rw [h]
  · simp [weight,h,Ne.symm h]

lemma weight_sum (V : I → Finset E) (w : E → ℝ) (i : I) (S : Finset I) (e : E) :
    ∑ j ∈ S, weight V w i j e =
      (S.card : ℝ) * w e + (if i ∈ S then ((V i).card : ℝ)⁻¹ - w e else 0) := by
  classical
  have h : ∀ j ∈ S, weight V w i j e =
      w e + (if i = j then ((V i).card : ℝ)⁻¹ - w e else 0) := by
    intro j _
    by_cases h : i = j <;> simp [weight,h]
  rw [sum_congr rfl h,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]

variable {V : I → Finset E} {w : E → ℝ} {lo hi δ : ℝ}

lemma Weights.row_estimate {f g : I → I → A} {D : ℕ} {a : A}
    (hw : Weights V w lo hi δ)
    (hf : Frequencies (mask f a) V w δ)
    (h : ∀ i, dist (f i) (g i) ≤ D)
    (i : I) (e : E) (he : e ∈ V i) :
    |(∑ j ∈ line (mask g a i) V e, weight V w i j e) - 1| ≤ δ + (D + 1 : ℝ) * hi := by
  let S := line (mask g a i) V e
  let T := line (mask f a i) V e
  have h1 : T.card ≤ S.card + D := line_loss V e a (h i)
  have h2 : S.card ≤ T.card + D := line_loss V e a ((dist_comm _ _).trans_le (h i))
  have h3 : (T.card:ℝ) ≤ S.card + (D:ℝ) := by exact_mod_cast h1
  have h4 : (S.card:ℝ) ≤ T.card + (D:ℝ) := by exact_mod_cast h2
  obtain ⟨hlo,hhi⟩ := hw.inv i e he
  have hp := hw.pos.trans hlo
  have ha := mul_le_mul_of_nonneg_right h3 hp
  have hb := mul_le_mul_of_nonneg_right h4 hp
  have hc := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α:=ℝ) D)
  have hd : |(T.card : ℝ) * w e - 1| ≤ δ := hf i e he
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  obtain ⟨hh1,hh2⟩ := hw.diag i
  have heq : -hi ≤ (if i ∈ S then ((V i).card : ℝ)⁻¹ - w e else 0) ∧
      (if i ∈ S then ((V i).card : ℝ)⁻¹ - w e else 0) ≤ hi := by
    split <;> constructor <;> linarith [hw.pos,hw.posHi]
  rw [weight_sum]
  change |(S.card:ℝ) * w e + (if i ∈ S then ((V i).card : ℝ)⁻¹ - w e else 0) - 1| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,hc,hd1,hd2,heq.1,heq.2]

/-- An arbitrary correction of at most D cells on each line preserves
all three edge loads within δ + (D+1)hi. -/
theorem Weights.loads {f g : I → I → A} {D : ℕ} {a : A}
    (hw : Weights V w lo hi δ)
    (hf : Frequencies (mask f a) V w δ)
    (hf' : Frequencies (flip (mask f a)) V w δ)
    (hr : ∀ i, dist (f i) (g i) ≤ D)
    (hc : ∀ j, dist (col f j) (col g j) ≤ D) :
    Loads (mask g a) V lo hi (δ + (D + 1 : ℝ) * hi) (weight V w) := by
  have hn : 0 ≤ (D + 1 : ℝ) * hi :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hw.posHi
  constructor
  · intro i j e _ he _
    unfold weight
    split
    · exact hw.diag i
    · exact hw.inv i e he
  · intro i j _
    by_cases he : i = j
    · subst j
      have hpos : ((V i).card:ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (hw.size i)).ne'
      simpa [weight,mul_inv_cancel₀ hpos] using add_nonneg hw.posErr hn
    · simpa [weight,he] using (hw.pairs i j he).trans (le_add_of_nonneg_right hn)
  · exact hw.row_estimate hf hr
  · intro j e he
    have hh := hw.row_estimate (f:=col f) (g:=col g) (a:=a) hf' hc j e he
    rw [sum_congr rfl (fun i _ => weight_symm V w i j e)]
    exact hh

end
end RotaSeries.P07.Positive
