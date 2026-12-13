module
public import RotaSeries.P05.PerturbationProduct

/-! Conditional deletion with exact coordinate laws. Even if the atom
probabilities of an entire basis are exponentially small, a uniform bound
on the bad fraction in each one-coordinate fibre suffices. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P07.Coupling
open Finset RotaSeries.P05.Correction
open scoped Classical
variable {Ω J : Type*} {V : J → Type*} [∀ i, DecidableEq (V i)] [Fintype Ω]
variable {μ : Ω → ℝ} {X : ∀ i, Ω → V i} {p : (Σ i, V i) → ℝ}
variable {bad : Ω → Prop} {δ ε : ℝ}

def lost (μ : Ω → ℝ) (bad : Ω → Prop) (z : Ω) := if bad z then μ z else 0

/-- Conditional bad probability at most δ. No divisions or lower atom
bounds are required. -/
def FibreBound (μ : Ω → ℝ) (X : ∀ i, Ω → V i) (bad : Ω → Prop) (δ : ℝ) : Prop :=
  ∀ i a, ∑ z ∈ univ.filter (fun z => X i z = a), lost μ bad z ≤
    δ * ∑ z ∈ univ.filter (fun z => X i z = a), μ z

omit [Fintype Ω] in
lemma component_equal (i : J) {x z : Ω} (h : X i x = X i z) :
    component X p i x = component X p i z := by
  ext ⟨j,b⟩
  by_cases he : i = j
  · subst j; simp [component,centred,indicator,h]
  simp [component,he]

lemma on_fibre (h : PairwiseLaw μ X p) (hb : FibreBound μ X bad δ)
    (hδ : 0 ≤ δ) (f : StrongDual ℝ ((Σ i, V i) → ℝ)) (i : J) (a : V i) :
    ∑ z ∈ univ.filter (fun z => X i z = a), lost μ bad z * |f (component X p i z)|
      ≤ δ * ∑ z ∈ univ.filter (fun z => X i z = a), μ z * |f (centred X p z)| := by
  let T := univ.filter (fun z => X i z = a)
  by_cases ht : T.Nonempty
  · obtain ⟨x,hx⟩ := ht
    have he : X i x = a := (mem_filter.mp hx).2
    subst a
    have hc := congrArg f (h.project i x)
    simp only [map_sum,map_smul,smul_eq_mul] at hc
    rw [← h.law] at hc
    simp only [indicator,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← sum_filter] at hc
    have hl : ∑ z ∈ T, lost μ bad z * |f (component X p i z)| =
        (∑ z ∈ T, lost μ bad z) * |f (component X p i x)| := by
      rw [sum_mul]
      exact sum_congr rfl fun z hz => by rw [component_equal i (mem_filter.mp hz).2]
    rw [hl]
    apply (mul_le_mul_of_nonneg_right (hb i (X i x)) (abs_nonneg _)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hδ
    have hp : 0 ≤ ∑ z ∈ T, μ z := sum_nonneg fun z _ => h.nonneg z
    rw [← abs_of_nonneg hp,← abs_mul,← hc]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun z _ => by rw [abs_mul,abs_of_nonneg (h.nonneg z)]
  · change ∑ z ∈ T, _ ≤ δ * ∑ z ∈ T, _
    rw [not_nonempty_iff_eq_empty.mp ht];simp

variable [Fintype J] [∀ i, Fintype (V i)]

omit [Fintype J] in
lemma total_bad (h : PairwiseLaw μ X p) (hb : FibreBound μ X bad δ) (i : J) :
    ∑ z, lost μ bad z ≤ δ := by
  have he := sum_le_sum (s:=univ) fun a _ => hb i a
  rw [← mul_sum,sum_fiberwise,sum_fiberwise,h.total,mul_one] at he
  exact he

lemma relative_bound (h : PairwiseLaw μ X p) (hb : FibreBound μ X bad δ)
    (hδ : 0 ≤ δ) (f : StrongDual ℝ ((Σ i, V i) → ℝ)) :
    ∑ z, lost μ bad z * |f (centred X p z)| ≤
      (Fintype.card J:ℝ) * δ * ∑ z, μ z * |f (centred X p z)| := by
  have ho (i : J) : ∑ z, lost μ bad z * |f (component X p i z)| ≤
      δ * ∑ z, μ z * |f (centred X p z)| := by
    have ht := sum_le_sum (s:=univ) fun a _ => on_fibre h hb hδ f i a
    rw [← mul_sum,sum_fiberwise,sum_fiberwise] at ht
    exact ht
  calc
    _ ≤ ∑ z, ∑ i, lost μ bad z * |f (component X p i z)| := by
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum]
      have hz : centred X p z = ∑ i, component X p i z := by
        ext e; simp [Finset.sum_apply,component]
      rw [hz,map_sum]
      apply mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
      unfold lost;split <;> simp [h.nonneg]
    _ ≤ _ := by
      rw [sum_comm]
      simpa [nsmul_eq_mul,mul_assoc] using sum_le_sum (s:=univ) fun i _ => ho i

def lower (μ : Ω → ℝ) (bad : Ω → Prop) (ε : ℝ) (z : Ω) : ℝ :=
  if bad z then 0 else (1-2*ε)*μ z
def upper (μ : Ω → ℝ) (bad : Ω → Prop) (ε : ℝ) (z : Ω) : ℝ :=
  if bad z then 0 else (1+2*ε)*μ z

lemma choose (hp : ∀ z, 0 ≤ μ z) (he : ε ∈ Set.Icc (0:ℝ) (1/10)) (f : Ω → ℝ)
    (h0 : ∑ z, μ z * f z = 0)
    (hf : ∑ z, lost μ bad z * |f z| ≤ ε * ∑ z, μ z * |f z|) :
    ∃ w ∈ Set.Icc (lower μ bad ε) (upper μ bad ε), 0 ≤ ∑ z, w z * f z := by
  let w := fun z => if 0 ≤ f z then upper μ bad ε z else lower μ bad ε z
  have hle (z : Ω) : lower μ bad ε z ≤ upper μ bad ε z := by
    unfold lower upper;split
    · exact le_rfl
    exact mul_le_mul_of_nonneg_right (by linarith [he.1]) (hp z)
  refine ⟨w,⟨fun z => ?_,fun z => ?_⟩,?_⟩
  · dsimp [w];split <;> first | exact hle z | exact le_rfl
  · dsimp [w];split <;> first | exact hle z | exact le_rfl
  have h₁ (z : Ω) : μ z * f z + 2*ε * (μ z * |f z|) -
      2 * (lost μ bad z * |f z|) ≤ w z * f z := by
    by_cases e : bad z
    · have hw : w z = 0 := by simp [w,lower,upper,e]
      rw [lost,ite_eq_left e,hw]
      linarith [mul_nonneg (hp z) (abs_nonneg (f z)), mul_le_mul_of_nonneg_left (le_abs_self (f z)) (hp z),
        mul_le_mul_of_nonneg_right he.2 (mul_nonneg (hp z) (abs_nonneg (f z)))]
    rw [lost,ite_eq_right e]
    by_cases u : 0 ≤ f z
    · rw [abs_of_nonneg u,show w z = (1+2*ε)*μ z by simp [w,upper,e,u]]; linarith
    rw [abs_of_neg (not_le.mp u),show w z = (1-2*ε)*μ z by simp [w,lower,e,u]];linarith
  apply le_trans _ (sum_le_sum (s:=univ) (fun z _ => h₁ z))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,h0]
  linarith


lemma normalise (hp : ∀ z, 0 ≤ μ z) (hm : ∑ z, μ z = 1)
    (he : ε ∈ Set.Icc (0:ℝ) (1/10)) (hb : ∑ z, lost μ bad z ≤ ε)
    {w : Ω → ℝ} (hw : w ∈ Set.Icc (lower μ bad ε) (upper μ bad ε)) :
    let M := ∑ z, w z
    0 < M ∧ (∀ z, 0 ≤ M⁻¹ * w z) ∧ (∀ z, bad z → M⁻¹ * w z = 0) ∧
      (∀ z, M⁻¹ * w z ≤ (1+8*ε)*μ z) ∧
      (∀ z, ¬bad z → (1-4*ε)*μ z ≤ M⁻¹ * w z) := by
  let M := ∑ z, w z
  have hs : ∑ z, lower μ bad ε z = (1-2*ε)*(1-∑ z, lost μ bad z) := by
    rw [← hm,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases e : bad z <;> simp [lower,lost,e,hm]
  have hs' : 1-3*ε ≤ M := by
    apply le_trans _ (sum_le_sum (s:=univ) (fun z _ => hw.1 z))
    rw [hs]
    have hl := mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) (show 0 ≤ 1-2*ε by linarith [he.2])
    exact le_trans (by nlinarith [sq_nonneg ε] : 1-3*ε ≤ (1-2*ε)*(1-ε)) hl
  have hm' : 0 < M := by linarith [he.2]
  have hnn (z : Ω) : 0 ≤ w z := by
    apply le_trans _ (hw.1 z)
    unfold lower;split
    · exact le_rfl
    exact mul_nonneg (by linarith [he.2]) (hp z)
  have hhi (z : Ω) : w z ≤ (1+2*ε)*μ z := by
    apply (hw.2 z).trans
    unfold upper;split
    · exact mul_nonneg (by linarith [he.1]) (hp z)
    exact le_rfl
  have htop : M ≤ 1+2*ε := by
    apply le_trans (sum_le_sum (s:=univ) (fun z _ => hhi z))
    rw [← mul_sum,hm,mul_one]
  refine ⟨hm',fun z => mul_nonneg (inv_nonneg.mpr hm'.le) (hnn z),?_,?_,?_⟩
  · intro z hz
    have hz' : w z ≤ 0 := by simpa [upper,hz] using hw.2 z
    rw [le_antisymm hz' (hnn z),mul_zero]
  · intro z
    rw [inv_mul_le_iff₀ hm',← mul_assoc]
    apply (hhi z).trans
    apply mul_le_mul_of_nonneg_right _ (hp z)
    nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ 1+8*ε by linarith [he.1]),
      mul_le_mul_of_nonneg_right he.2 he.1,he.1]
  · intro z hz
    rw [le_inv_mul_iff₀ hm',← mul_assoc]
    apply le_trans _ (hw.1 z)
    rw [lower,ite_eq_right hz]
    apply mul_le_mul_of_nonneg_right _ (hp z)
    nlinarith [mul_le_mul_of_nonneg_right htop (show 0 ≤ 1-4*ε by linarith [he.2])]

/-- If each single-coordinate conditional bad probability is at most δ and
nδ ≤ 1/10, force the good event without changing any coordinate law.
On the good set the density ratio lies in [1−4nδ, 1+8nδ]. -/
theorem couple [Nonempty J] (h : PairwiseLaw μ X p) (hb : FibreBound μ X bad δ)
    (hδ : 0 ≤ δ) (hs : (Fintype.card J:ℝ)*δ ≤ 1/10) :
    ∃ ν : Ω → ℝ, (∀ z, 0 ≤ ν z) ∧ (∑ z, ν z = 1) ∧
      (∀ z, bad z → ν z = 0) ∧
      (∀ z, ν z ≤ (1+8*((Fintype.card J:ℝ)*δ))*μ z) ∧
      (∀ z, ¬bad z → (1-4*((Fintype.card J:ℝ)*δ))*μ z ≤ ν z) ∧
      (∀ e, ∑ z, ν z * indicator X z e = p e) := by
  let ε := (Fintype.card J:ℝ)*δ
  have he : ε ∈ Set.Icc (0:ℝ) (1/10) := ⟨mul_nonneg (by positivity) hδ,hs⟩
  have hu : ∑ z, lost μ bad z ≤ ε := by
    apply (total_bad h hb (Classical.arbitrary J)).trans
    exact le_mul_of_one_le_left hδ (by exact_mod_cast Fintype.card_pos)
  let Y := centred X p
  let D := Set.Icc (lower μ bad ε) (upper μ bad ε)
  have hC : Convex ℝ (moment Y '' D) := (convex_Icc _ _).linear_image _
  have hF : IsClosed (moment Y '' D) := (isCompact_Icc.image (moment_continuous Y)).isClosed
  have hZ : 0 ∈ moment Y '' D := by
    by_contra hn
    obtain ⟨f,c,hsep,hc⟩ := geometric_hahn_banach_closed_point hC hF hn
    have h0 : ∑ z, μ z * f (Y z) = 0 := by
      simpa [map_sum] using congrArg f h.centred_mean
    obtain ⟨w,hw,hw'⟩ := choose h.nonneg he (fun z => f (Y z)) h0 (relative_bound h hb hδ f)
    have hh := (hsep _ ⟨w,hw,rfl⟩).trans hc
    change f (∑ z, w z • Y z) < f 0 at hh
    simp [map_sum] at hh
    exact (not_lt.mpr hw') hh
  obtain ⟨w,hw,hz⟩ := hZ
  obtain ⟨hp,hn,hb',hd,hl⟩ := normalise h.nonneg h.total he hu hw
  let ν := fun z => (∑ x, w x)⁻¹ * w z
  have hm : ∑ z, ν z = 1 := by
    unfold ν
    rw [← mul_sum];exact inv_mul_cancel₀ hp.ne'
  have hz' : ∑ z, ν z • centred X p z = 0 := by
    simp only [ν,mul_smul,← smul_sum]
    change (∑ x, w x)⁻¹ • moment Y w = 0
    rw [hz,smul_zero]
  refine ⟨ν,hn,hm,hb',hd,hl,fun e => ?_⟩
  have hv := congrFun hz' e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,centred,Pi.zero_apply,mul_sub] at hv
  rw [sum_sub_distrib,← sum_mul,hm,one_mul] at hv
  exact sub_eq_zero.mp hv

end RotaSeries.P07.Coupling
