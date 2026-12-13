module

public import RotaSeries.P07
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

@[expose] public section

namespace RotaSeries.P07.Singleton

open Finset
open scoped Classical

/-! Finite product laws. The variance estimate uses induction on the number
of coordinates and the law of total variance. -/

variable {X : Type*} [Fintype X]

structure Law (w : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def avg (w : X → ℝ) (f : X → ℝ) : ℝ := ∑ x, w x * f x

def variance (w : X → ℝ) (f : X → ℝ) : ℝ :=
  avg w (fun x => f x ^ 2) - (avg w f)^2

def iid (w : X → ℝ) (n : ℕ) (xs : Fin n → X) : ℝ := ∏ i, w (xs i)

def head {n : ℕ} (x : X) (xs : Fin n → X) : Fin (n+1) → X :=
  Fin.cons (α := fun _ => X) x xs

omit [Fintype X] in
@[simp] theorem head_zero {n : ℕ} (x : X) (xs : Fin n → X) :
    head x xs 0 = x := Fin.cons_zero _ _

omit [Fintype X] in
@[simp] theorem head_succ {n : ℕ} (x : X) (xs : Fin n → X) (i : Fin n) :
    head x xs i.succ = xs i := Fin.cons_succ _ _ _

variable {w : X → ℝ} {n : ℕ}

theorem avg_const (hw : Law w) (c : ℝ) :
    avg w (fun _ => c) = c := by
  simp only [avg, ← sum_mul, hw.total, one_mul]

theorem avg_mono (hw : Law w) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg w f ≤ avg w g := by
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.nonneg x))

theorem avg_add (w f g : X → ℝ) :
    avg w (fun x => f x + g x) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (w f g : X → ℝ) :
    avg w (fun x => f x - g x) = avg w f - avg w g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (w f : X → ℝ) (c : ℝ) :
    avg w (fun x => f x * c) = avg w f * c := by
  simp only [avg, mul_assoc, sum_mul]

theorem avg_shift_le (hw : Law w) {f g : X → ℝ} {L : ℝ}
    (h : ∀ x, f x ≤ g x + L) :
    avg w f ≤ avg w g + L := by
  exact (avg_mono hw (g := fun x => g x + L) h).trans_eq
    ((avg_add w g (fun _ => L)).trans (by rw [avg_const hw]))

theorem avg_head (w : X → ℝ) (f : (Fin (n+1) → X) → ℝ) :
    avg (iid w (n+1)) f =
    avg w (fun x => avg (iid w n) (fun xs => f (head x xs))) := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp (fun v => iid w (n+1) v * f v),
      Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro xs _
  change iid w (n+1) (head x xs) * f (head x xs) = _
  rw [iid, Fin.prod_univ_succ]
  simp only [head_zero, head_succ, iid, mul_assoc]

theorem Law.iid (hw : Law w) (n : ℕ) : Law (Singleton.iid w n) where
  nonneg xs := prod_nonneg (fun _ _ => hw.nonneg _)
  total := by
    suffices avg (Singleton.iid w n) (fun _ => 1) = 1 by simpa [avg] using this
    induction n with
    | zero => simp [avg, Singleton.iid]
    | succ n ih =>
      rw [avg_head]
      simp only [ih, avg_const hw]

theorem variance_center (hw : Law w) (f : X → ℝ) :
    variance w f = avg w (fun x => (f x - avg w f)^2) := by
  have he : (fun x => (f x - avg w f)^2) =
      fun x => (f x)^2 - f x * (2 * avg w f) + (avg w f)^2 := by
    funext x
    ring
  rw [variance, he, avg_add, avg_sub, avg_mul, avg_const hw]
  ring

theorem variance_range (hw : Law w) {f : X → ℝ} {L : ℝ}
    (h : ∀ x y, f x ≤ f y + L) :
    variance w f ≤ L^2 := by
  have hsq : ∀ x, (f x - avg w f)^2 ≤ L^2 := by
    intro x
    have hu := avg_shift_le hw (f := fun _ => f x) (g := f) (h x)
    have hl := avg_shift_le hw (f := f) (g := fun _ => f x) (fun y => h y x)
    rw [avg_const hw] at hu hl
    exact sq_le_sq' (by linarith) (by linarith)
  rw [variance_center hw]
  exact (avg_mono hw (g := fun _ => L^2) hsq).trans_eq (avg_const hw _)

theorem variance_head (w : X → ℝ) (f : (Fin (n+1) → X) → ℝ) :
    variance (iid w (n+1)) f =
      avg w (fun x => variance (iid w n) (fun xs => f (head x xs))) +
      variance w (fun x => avg (iid w n) (fun xs => f (head x xs))) := by
  unfold variance
  rw [avg_head, avg_head, avg_sub]
  ring

/-- A finite bounded-differences estimate. The entries within a single
outcome can have arbitrary dependence. -/
theorem variance_iid (hw : Law w) (L : ℝ) (f : (Fin n → X) → ℝ)
    (h : ∀ (i : Fin n) (u v : Fin n → X), (∀ j, j ≠ i → u j = v j) → f u ≤ f v + L) :
    variance (iid w n) f ≤ n * L^2 := by
  induction n with
  | zero => simp [variance, avg, iid]
  | succ n ih =>
    rw [variance_head]
    have htail (x : X) :
        variance (iid w n) (fun xs => f (head x xs)) ≤ n * L^2 := by
      apply ih
      intro i u v huv
      apply h i.succ
      intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa using huv j
    have h₁ := (avg_mono hw (g := fun _ => n * L^2) htail).trans_eq (avg_const hw _)
    have h₂ : variance w (fun x => avg (iid w n) (fun xs => f (head x xs))) ≤ L^2 := by
      apply variance_range hw
      intro x y
      apply avg_shift_le (hw.iid n)
      intro xs
      apply h 0
      intro j
      cases j using Fin.cases <;> simp
    push_cast
    linarith

/-- Chebyshev's inequality for any event forcing a specified shortfall. -/
theorem lower_tail (hw : Law w) (f : X → ℝ) (S : Finset X) {d : ℝ}
    (hd : 0 ≤ d) (hf : ∀ x ∈ S, f x + d ≤ avg w f) :
    (∑ x ∈ S, w x) * d^2 ≤ variance w f := by
  rw [variance_center hw, sum_mul]
  calc
    _ ≤ ∑ x ∈ S, w x * (f x - avg w f)^2 := by
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hw.nonneg x)
      have hh := hf x hx
      rw [← neg_sq (f x - avg w f)]
      exact sq_le_sq' (by linarith) (by linarith)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      mul_nonneg (hw.nonneg x) (sq_nonneg _))

end RotaSeries.P07.Singleton
