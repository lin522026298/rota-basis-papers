module
public import RotaSeries.P05.Matching

/-! A bounded change of density that removes a small exceptional set
and exactly restores specified linear statistics. We separate the origin
from the image of a box and test the separator against its own sign. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Correction
open Finset
open scoped Classical
variable {Ω E : Type*} [Fintype Ω] [Fintype E]
variable {μ : Ω → ℝ} {bad : Ω → Prop} {K : ℝ}

def loss (μ : Ω → ℝ) (bad : Ω → Prop) : ℝ := ∑ z, if bad z then μ z else 0
def low (μ : Ω → ℝ) (bad : Ω → Prop) (z : Ω) : ℝ :=
  if bad z then 0 else 3/4 * μ z
def high (μ : Ω → ℝ) (bad : Ω → Prop) (z : Ω) : ℝ :=
  if bad z then 0 else 5/4 * μ z

lemma weight_sum (hm : ∑ z, μ z = 1) (hb : loss μ bad ≤ 1/6)
    {v : Ω → ℝ} (hv : low μ bad ≤ v) : 5/8 ≤ ∑ z, v z := by
  have h : (∑ z, low μ bad z) = 3/4 * (1-loss μ bad) := by
    rw [← hm, loss,← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases e : bad z <;> simp [low,e]
  apply le_trans _ (sum_le_sum (s:=univ) (fun z _ => hv z))
  rw [h]
  linarith

omit [Fintype E] in
lemma scalar_choice (hp : ∀ z, 0 ≤ μ z) (hK : 5*K * loss μ bad ≤ 1) (f : Ω → ℝ)
    (h0 : ∑ z, μ z * f z = 0)
    (hh : ∀ z, |f z| ≤ K * ∑ x, μ x * |f x|) :
    ∃ w ∈ Set.Icc (low μ bad) (high μ bad), 0 ≤ ∑ z, w z * f z := by
  let w := fun z => if 0 ≤ f z then high μ bad z else low μ bad z
  have hle (z : Ω) : low μ bad z ≤ high μ bad z := by
    unfold low high; split
    · exact le_rfl
    · linarith [hp z]
  refine ⟨w,⟨fun z => ?_,fun z => ?_⟩,?_⟩
  · dsimp [w];split <;> first | exact hle z | exact le_rfl
  · dsimp [w];split <;> first | exact hle z | exact le_rfl
  let B := ∑ z, μ z * |f z|
  have hB : 0 ≤ B := sum_nonneg fun z _ => mul_nonneg (hp z) (abs_nonneg _)
  have h₁ (z : Ω) : μ z * f z + 1/4 * (μ z * |f z|) -
      (if bad z then μ z else 0) * (5/4 * (K * B)) ≤ w z * f z := by
    by_cases e : bad z
    · have hf : |f z| ≤ K * B := hh z
      have hf' : f z ≤ K * B := (le_abs_self _).trans hf
      have hw : w z = 0 := by simp [w,low,high,e]
      rw [ite_eq_left e,hw]
      linarith [mul_le_mul_of_nonneg_left hf (hp z),mul_le_mul_of_nonneg_left hf' (hp z)]
    rw [ite_eq_right e]
    by_cases u : 0 ≤ f z
    · rw [abs_of_nonneg u,show w z = 5/4 * μ z by simp [w,high,e,u]]; linarith
    rw [abs_of_neg (not_le.mp u),show w z = 3/4 * μ z by simp [w,low,e,u]];linarith
  apply le_trans _ (sum_le_sum (s:=univ) (fun z _ => h₁ z))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,h0]
  change 0 ≤ 0 + 1/4 * B - loss μ bad * (5/4 * (K * B))
  linarith [mul_le_mul_of_nonneg_right hK hB]

def moment (Y : Ω → E → ℝ) : (Ω → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun w := ∑ z, w z • Y z
  map_add' u v := by simp [add_smul,sum_add_distrib]
  map_smul' c w := by simp [smul_sum,mul_smul]

omit [Fintype E] in
lemma moment_continuous (Y : Ω → E → ℝ) : Continuous (moment Y) := by
  change Continuous (fun w : Ω → ℝ => ∑ z, w z • Y z)
  exact continuous_finsetSum _ fun z _ => (continuous_apply z).smul continuous_const

theorem correct_moments (hp : ∀ z, 0 ≤ μ z) (hm : ∑ z, μ z = 1)
    (hb : loss μ bad ≤ 1/6) (hK : 5*K * loss μ bad ≤ 1)
    (Y : Ω → E → ℝ) (hz : ∑ z, μ z • Y z = 0)
    (hh : ∀ f : StrongDual ℝ (E → ℝ), ∀ z, |f (Y z)| ≤ K * ∑ x, μ x * |f (Y x)|) :
    ∃ ν : Ω → ℝ, (∀ z, 0 ≤ ν z) ∧ (∑ z, ν z = 1) ∧
      (∀ z, bad z → ν z = 0) ∧ (∀ z, ν z ≤ 2 * μ z) ∧ (∑ z, ν z • Y z = 0) := by
  let D := Set.Icc (low μ bad) (high μ bad)
  have hC : Convex ℝ (moment Y '' D) := (convex_Icc _ _).linear_image _
  have hF : IsClosed (moment Y '' D) := (isCompact_Icc.image (moment_continuous Y)).isClosed
  have hZ : 0 ∈ moment Y '' D := by
    by_contra hn
    obtain ⟨f,c,hsep,hc⟩ := geometric_hahn_banach_closed_point hC hF hn
    have h0 : ∑ z, μ z * f (Y z) = 0 := by
      have h := congrArg f hz
      simpa [map_sum] using h
    obtain ⟨w,hw,hs⟩ := scalar_choice hp hK (fun z => f (Y z)) h0 (hh f)
    have h := (hsep _ ⟨w,hw,rfl⟩).trans hc
    change f (∑ z, w z • Y z) < f 0 at h
    simp [map_sum] at h
    exact (not_lt.mpr hs) h
  obtain ⟨w,hw,hz'⟩ := hZ
  let M := ∑ z, w z
  have hM : 5/8 ≤ M := weight_sum hm hb hw.1
  have hMp : 0 < M := by linarith
  have hn (z : Ω) : 0 ≤ w z := by
    apply le_trans _ (hw.1 z)
    unfold low;split
    · exact le_rfl
    exact mul_nonneg (by norm_num) (hp z)
  refine ⟨fun z => M⁻¹ * w z,fun z => mul_nonneg (by positivity) (hn z),?_,?_,?_,?_⟩
  · rw [← mul_sum];exact inv_mul_cancel₀ hMp.ne'
  · intro z he
    have h : w z ≤ 0 := by simpa [high,he] using hw.2 z
    change M⁻¹ * w z = 0
    rw [le_antisymm h (hn z),mul_zero]
  · intro z
    rw [inv_mul_le_iff₀ hMp]
    have h₁ : w z ≤ 5/4 * μ z := by
      apply (hw.2 z).trans
      unfold high;split
      · exact mul_nonneg (by norm_num) (hp z)
      exact le_rfl
    linarith [mul_le_mul_of_nonneg_right hM (hp z)]
  · simp_rw [mul_smul]
    rw [← smul_sum]
    change M⁻¹ • moment Y w = 0
    rw [hz',smul_zero]

end RotaSeries.P05.Correction
