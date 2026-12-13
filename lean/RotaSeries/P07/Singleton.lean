module

public import RotaSeries.P07.SingletonCount
public import Mathlib.Analysis.Complex.Exponential

/-! A finite, simultaneous lower bound on the number of incorrectly
prescribed cells, with a tail bound uniform over sampling laws. -/

@[expose] public section
noncomputable section

namespace RotaSeries.P07.Singleton

open Finset
open scoped Classical

variable {X E : Type*} [Fintype X] [Fintype E] [DecidableEq E]
variable {w : X → ℝ} {n k : ℕ}


theorem miss_exp {a p : ℝ} (ha : 0 ≤ a) (m : ℕ)
    (hp : p ≤ a / ((m : ℝ) + a)) :
    Real.exp (-a) ≤ (1 - p)^m := by
  by_cases hm : m = 0
  · rw [hm,pow_zero]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hb : 0 < a / (m:ℝ) + 1 := by positivity
  have hpow : (a / (m:ℝ) + 1)^m ≤ Real.exp a := by
    calc
      _ ≤ (Real.exp (a / m))^m := pow_le_pow_left₀ hb.le (Real.add_one_le_exp _) _
      _ = _ := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm'.ne']
  have hdiv : (a / (m:ℝ) + 1)⁻¹ ≤ 1 - p := by
    calc
      _ = 1 - a / ((m:ℝ) + a) := by
        have hs : (0:ℝ) < m + a := by positivity
        field_simp
        ring
      _ ≤ _ := sub_le_sub_left hp _
  rw [Real.exp_neg]
  apply le_trans _ (pow_le_pow_left₀ (inv_nonneg.mpr hb.le) hdiv m)
  rw [inv_pow]
  exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos hb m)).mpr hpow

/-- The finite estimate uses only an upper bound on single-element
inclusion probabilities. No negative dependence is needed. -/
theorem avg_Z_ge (hw : Law w) (s : X → Finset E) (hk : ∀ x, (s x).card = k)
    {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ e, inclusion w s e ≤ a / (((n - 1 : ℕ) : ℝ) + a)) :
    n * k * Real.exp (-a) ≤ avg (iid w n) (Z s) := by
  rw [avg_Z hw]
  calc
    _ = ∑ e, n * inclusion w s e * Real.exp (-a) := by
      rw [← sum_mul, ← mul_sum, total_inclusion hw s hk]
    _ ≤ _ := by
      apply sum_le_sum
      intro e _
      have hnn : 0 ≤ inclusion w s e := by
        apply sum_nonneg
        intro x _
        apply mul_nonneg (hw.nonneg x)
        dsimp only
        split <;> norm_num
      exact mul_le_mul_of_nonneg_left (miss_exp ha _ (hp e)) (by positivity)

def errors (s : X → Finset E) (u : Fin n → X) (cell : Fin n → Fin n → E)
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter
    (fun p => cell p.1 p.2 ∉ s (u (σ p.2)))).card

/-- A single event quantifying over all arrangements and prescriptions. -/
def shortfall (s : X → Finset E) (n : ℕ) (b : ℝ) : Finset (Fin n → X) :=
  univ.filter (fun u => ∃ (cell : Fin n → Fin n → E) (σ : Equiv.Perm (Fin n)),
    (∀ i, univ.image (cell i) = s (u i)) ∧ (errors s u cell σ : ℝ) < b)

theorem shortfall_Z (s : X → Finset E) {u : Fin n → X} {b : ℝ}
    (hu : u ∈ shortfall s n b) : Z s u < b + n := by
  obtain ⟨_,cell,σ,hrow,hb⟩ := mem_filter.mp hu
  have hcard : (singles s u).card ≤ errors s u cell σ + n :=
    singleton_obstruction (fun i => s (u i)) cell hrow σ (singles s u)
      (fun _ he => (mem_filter.mp he).2)
  have hcast : Z s u ≤ (errors s u cell σ : ℝ) + n := by
    unfold Z
    exact_mod_cast hcard
  exact hcast.trans_lt (add_lt_add_left hb _)

/-- Every row is an independent sample of an n-set. If the marginals are
at most a/(n−1+a), the probability that any row ordering and permutation
of the prescribed columns has fewer than (exp(−a)−ε)n²−n errors is at
most 4/(ε² n). -/
theorem sparse_obstruction (hw : Law w) (s : X → Finset E)
    (hn : 0 < n) (hk : ∀ x, (s x).card = n)
    {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ e, inclusion w s e ≤ a / (((n-1 : ℕ) : ℝ) + a))
    {ε : ℝ} (hε : 0 < ε) :
    ∑ u ∈ shortfall s n ((Real.exp (-a) - ε) * n^2 - n), iid w n u ≤
    4 / (ε^2 * n) := by
  let S := shortfall s n ((Real.exp (-a) - ε) * n^2 - n)
  have hn' : 0 < (n:ℝ) := by positivity
  have hμ := avg_Z_ge (n := n) hw s hk ha hp
  have hs : ∀ u ∈ S, Z s u + ε * (n:ℝ)^2 ≤ avg (iid w n) (Z s) := by
    intro u hu
    have h := shortfall_Z s hu
    apply le_trans _ hμ
    linarith
  have ht := (lower_tail (hw.iid n) (Z s) S (by positivity) hs).trans
    (variance_Z hw s hk n)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  change (∑ u ∈ S, iid w n u) * (ε^2 * n) * _ ≤ _
  linarith

/-- The complete graph specialization uses only the marginal 2/(n+1),
which follows for a uniform tree on n+1 vertices by edge symmetry. -/
theorem complete_obstruction (hw : Law w) (s : X → Finset E)
    (hn : 0 < n) (hk : ∀ x, (s x).card = n)
    (hp : ∀ e, inclusion w s e ≤ 2 / ((n:ℝ) + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∑ u ∈ shortfall s n ((Real.exp (-2) - ε) * n^2 - n), iid w n u ≤
    4 / (ε^2 * n) := by
  apply sparse_obstruction hw s hn hk (a := 2) (by norm_num) _ hε
  intro e
  rw [Nat.cast_sub hn, Nat.cast_one, show (n:ℝ)-1+2 = n+1 by ring]
  exact hp e

end RotaSeries.P07.Singleton
