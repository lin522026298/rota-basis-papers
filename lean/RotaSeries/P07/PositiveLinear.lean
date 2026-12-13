module
public import RotaSeries.P07.PositiveForce

/-!
# Linear load budgets for simultaneous completion
-/
@[expose] public section
namespace RotaSeries.P07.Positive.Holes
open Finset
open scoped Classical
open RotaSeries.P07.Design
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E A : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Nonempty I]
variable {B : I → Finset E} {χ : E → A} {F : I → I → E → Prop}
    {f g : I → I → A} {w : A → E → ℝ} {a : A} {K L M T P : ℕ}
    {lo hi δ : ℝ}


lemma multiply_budget {n r m C Z : ℕ} (h : 2 * r * C < n)
    (hm : n ≤ r * m) (hz : 0 < Z) :
    n * Z < (m - C) * (2 * r * Z) := by
  have hh : C ≤ m := by
    by_contra! hn
    have h1 := Nat.mul_le_mul_left r hn.le
    rw [mul_assoc] at h
    omega
  have he : n < (m - C) * (2 * r) := by
    rw [mul_comm (m - C),Nat.mul_sub,mul_assoc 2 r m]
    omega
  rw [← mul_assoc (m-C)]
  exact Nat.mul_lt_mul_of_pos_right he hz

/-- Inverse density r, number of colours d. If t bounds both the
initial discrepancy and the partial filling load, each stage costs at
most a constant times t. -/
def aux (r t : ℕ) := 4 * r * t
def discrepancy (r d t : ℕ) := t + d * (aux r t + t)
def loss (r d t : ℕ) := 2 * (aux r t + t + t) + discrepancy r d t + discrepancy r d t
def budget (r d t : ℕ) :=
  2 * t + (2 * r * discrepancy r d t + t) + (aux r t + t + discrepancy r d t)

lemma linear_budget (r d t : ℕ) : budget r d t = budget r d 1 * t ∧
    loss r d t = loss r d 1 * t := by
  unfold budget loss discrepancy aux
  constructor <;> ring

/-- With a fixed positive density 1/r of each class on each row and
of each ordered buffer pair, the sparse completion test has linear
slack requirements. Here P controls *both* the load and the original
non-buffer column discrepancy. -/
theorem linear_completion (r : ℕ) (b : A) (hp : 0 < P)
    (hn : 2 * r * loss r (Fintype.card A) P < Fintype.card I)
    (hd : ∀ j, err b (col f j) (f j) ≤ P)
    (habund : ∀ i a, Fintype.card I ≤ r * count (f i) a)
    (hroom : ∀ j k, j ≠ k → ∀ a, a ≠ b →
      Fintype.card I ≤ r * (pairs f j k a b).card)
    (ht : budget r (Fintype.card A) P ≤ T)
    (h : ∀ a, Initial B χ f a (w a) K (L + K * P) M T lo hi δ)
    (input : DesignInput3 I E K L M lo hi (δ + (T + 1 : ℝ) * hi + 2 * P * hi)) :
    ∀ F : I → I → E → Prop, Valid (fun _ _ => True) B F → Sparse F P →
    ∃ x, Prescribed B x ∧ (∀ i, Function.Injective (x i)) ∧
      (∀ j, Function.Injective (fun i => x i j)) ∧ (∀ i j e, F i j e → x i j = e) := by
  let D := discrepancy r (Fintype.card A) P
  let Q := aux r P
  apply prescribe_all (Q:=Q) (D:=D) (R:=2*r*D) b _ _ _ _ h input
  · intro i a
    have hc : P ≤ loss r (Fintype.card A) P := by unfold loss; omega
    have hz := multiply_budget ((Nat.mul_le_mul_left _ hc).trans_lt hn)
      (habund i a) (show 0 < 2 * P from by omega)
    have hq : Q = 2 * r * (2 * P) := by unfold Q aux; ring
    rwa [hq]
  · exact fun j => Nat.add_le_add_right (hd j) _
  · intro j k hjk a ha
    have hD : 0 < D := by unfold D discrepancy; omega
    have hx := multiply_budget hn (hroom j k hjk a ha) hD
    unfold loss at hx
    rw [Nat.sub_add_eq,Nat.sub_add_eq] at hx
    exact hx
  · apply le_trans _ ht
    change max (2 * P + (2 * r * D + 1)) (Q + P + D) ≤
      2 * P + (2 * r * D + P) + (Q + P + D)
    omega

end
end RotaSeries.P07.Positive.Holes
