module

public import RotaSeries.P07.SingletonVariance

/-! Quantitative obstruction for independently sampled sets. -/

@[expose] public section
noncomputable section

namespace RotaSeries.P07.Singleton

open Finset
open scoped Classical

variable {X E : Type*} [Fintype X] [Fintype E] [DecidableEq E]
variable {w : X → ℝ} {n k : ℕ}

def inclusion (w : X → ℝ) (s : X → Finset E) (e : E) : ℝ :=
  avg w (fun x => if e ∈ s x then 1 else 0)

def singles (s : X → Finset E) (u : Fin n → X) : Finset E :=
  univ.filter (fun e => ∃! i, e ∈ s (u i))

def Z (s : X → Finset E) (u : Fin n → X) : ℝ := (singles s u).card

def miss (s : X → Finset E) (e : E) (u : Fin n → X) : ℝ :=
  if ∀ i, e ∉ s (u i) then 1 else 0

def once (s : X → Finset E) (e : E) (u : Fin n → X) : ℝ :=
  if ∃! i, e ∈ s (u i) then 1 else 0

omit [Fintype X] [Fintype E] in
theorem miss_head (s : X → Finset E) (e : E) (x : X) (u : Fin n → X) :
    miss s e (head x u) = if e ∈ s x then 0 else miss s e u := by
  by_cases hx : e ∈ s x <;> simp [miss, Fin.forall_fin_succ, hx]

omit [Fintype X] [Fintype E] in
theorem once_head (s : X → Finset E) (e : E) (x : X) (u : Fin n → X) :
    once s e (head x u) = if e ∈ s x then miss s e u else once s e u := by
  by_cases hx : e ∈ s x
  · rw [ite_eq_left hx, once, miss]
    have iff' : (∃! i, e ∈ s (head x u i)) ↔ ∀ i, e ∉ s (u i) := by
      constructor
      · rintro ⟨i,_,hi⟩ j hj
        have hj' := hi j.succ (by simpa using hj)
        have h0 := hi 0 (by simpa using hx)
        exact j.succ_ne_zero (hj'.trans h0.symm)
      · intro hu
        refine ⟨0, by simpa using hx, ?_⟩
        intro i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp [hu j]
    simp only [iff']
  · rw [ite_eq_right hx, once, once]
    have iff' : (∃! i, e ∈ s (head x u i)) ↔ ∃! i, e ∈ s (u i) := by
      constructor
      · rintro ⟨i,hi,hu⟩
        cases i using Fin.cases with
        | zero => simp [hx] at hi
        | succ i => exact ⟨i, by simpa using hi, fun j hj =>
            Fin.succ_inj.mp (hu j.succ (by simpa using hj))⟩
      · rintro ⟨i,hi,hu⟩
        refine ⟨i.succ, by simpa using hi, ?_⟩
        intro j
        cases j using Fin.cases with
        | zero => simp [hx]
        | succ j =>
          intro hj
          exact Fin.succ_inj.mpr (hu j (by simpa using hj))
    simp only [iff']

omit [Fintype E] in
theorem avg_cases (hw : Law w) (s : X → Finset E) (e : E) (a b : ℝ) :
    avg w (fun x => if e ∈ s x then a else b) =
    inclusion w s e * a + (1 - inclusion w s e) * b := by
  let f : X → ℝ := fun x => if e ∈ s x then 1 else 0
  have he : (fun x => if e ∈ s x then a else b) =
      fun x => f x * a + (1 - f x) * b := by
    funext x
    by_cases hx : e ∈ s x <;> simp [hx, f]
  rw [he, avg_add, avg_mul, avg_mul, avg_sub, avg_const hw]
  rfl

omit [Fintype E] in
theorem avg_miss (hw : Law w) (s : X → Finset E) (e : E) (n : ℕ) :
    avg (iid w n) (miss s e) = (1 - inclusion w s e)^n := by
  induction n with
  | zero => simp [avg, iid, miss]
  | succ n ih =>
    rw [avg_head]
    have he : (fun x => avg (iid w n) (fun xs => miss s e (head x xs))) =
        fun x => if e ∈ s x then 0 else (1 - inclusion w s e)^n := by
      funext x
      by_cases hx : e ∈ s x
      · simp only [miss_head, hx, ite_true, avg_const (hw.iid n)]
      · simp only [miss_head, hx, ite_false, ih]
    rw [he, avg_cases hw, pow_succ]
    ring

omit [Fintype E] in
theorem avg_once (hw : Law w) (s : X → Finset E) (e : E) (n : ℕ) :
    avg (iid w n) (once s e) =
    n * inclusion w s e * (1 - inclusion w s e)^(n-1) := by
  induction n with
  | zero => simp [avg, iid, once, ExistsUnique]
  | succ n ih =>
    rw [avg_head]
    have he : (fun x => avg (iid w n) (fun xs => once s e (head x xs))) =
        fun x => if e ∈ s x then (1 - inclusion w s e)^n
          else n * inclusion w s e * (1 - inclusion w s e)^(n-1) := by
      funext x
      by_cases hx : e ∈ s x
      · simp only [once_head, hx, ite_true, avg_miss hw]
      · simp only [once_head, hx, ite_false, ih]
    rw [he, avg_cases hw, Nat.succ_sub_one, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

theorem avg_Z (hw : Law w) (s : X → Finset E) (n : ℕ) :
    avg (iid w n) (Z s) =
    ∑ e, n * inclusion w s e * (1 - inclusion w s e)^(n-1) := by
  have he : Z s = fun u : Fin n → X => ∑ e, once s e u := by
    funext u
    rw [Z, singles, ← sum_boole]
    rfl
  rw [he, avg]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun e _ => avg_once hw s e n)

theorem total_inclusion (hw : Law w) (s : X → Finset E)
    (hk : ∀ x, (s x).card = k) :
    ∑ e, inclusion w s e = k := by
  have he : ∀ x, ∑ e : E, (if e ∈ s x then (1:ℝ) else 0) = k := by
    intro x
    rw [sum_boole, filter_mem_eq_inter, univ_inter, hk]
  simp only [inclusion, avg]
  rw [sum_comm]
  simp only [← mul_sum, he, ← sum_mul, hw.total, one_mul]

omit [Fintype X] in
theorem Z_change (s : X → Finset E) (hk : ∀ x, (s x).card = k)
    (i : Fin n) (u v : Fin n → X) (huv : ∀ j, j ≠ i → u j = v j) :
    Z s u ≤ Z s v + 2 * k := by
  have hs : singles s u ⊆ singles s v ∪ (s (u i) ∪ s (v i)) := by
    intro e he
    by_cases h : e ∈ s (u i) ∪ s (v i)
    · exact mem_union_right _ h
    have hi : ∀ j, e ∈ s (u j) ↔ e ∈ s (v j) := by
      intro j
      by_cases hji : j = i
      · simp only [mem_union, not_or] at h
        simp [hji,h.1,h.2]
      · rw [huv j hji]
    apply mem_union_left
    simpa only [singles, mem_filter, hi] using he
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [hk,hk, ← two_mul] at hcard
  unfold Z
  exact_mod_cast hcard

theorem variance_Z (hw : Law w) (s : X → Finset E)
    (hk : ∀ x, (s x).card = k) (n : ℕ) :
    variance (iid w n) (Z s) ≤ 4 * n * (k:ℝ)^2 := by
  exact (variance_iid hw (2*k) (Z s) (n := n) (Z_change s hk)).trans_eq (by ring)

end RotaSeries.P07.Singleton
