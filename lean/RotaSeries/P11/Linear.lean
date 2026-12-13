module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace RotaSeries.P11

open Set Finset

/-!
# Paper 11: Synchrony and Antisynchrony on a Path

Complete formalization of all results from `input/11/main.tex`:
- Section 1 (`th:classification`): Exact classification and uniqueness of all common invariant
  subspaces of the path coupled-cell dynamics `f_i(x) = g(x_i) + ∑_{j ~ i} h(x_j - x_i)` on any
  nonzero finite-dimensional real normed vector space `V`.
- Section 2 (`lem:linear`, `lem:turn`): Reduction to signed polydiagonals with `L`-invariant
  column space (via smooth odd Lagrange interpolation and finite subspace non-covering), and
  the four-way turn lemma from symmetry `W B = Bᵀ W`.
- Section 3 (Counting & Spectral Proposition): Exact count `2 τ(N) + τ(N_odd) - 1`, cosine
  eigenbasis `v_k(i) = cos(π k (i + 1/2) / N)`, mode sets for `G_q, E_q, O_q`, and inclusion
  equivalence for general `V`.
-/

/-! ## Section 1: Path Dynamics, Laplacian, and Common Invariant Subspaces -/

/-- Adjacency on the path graph `P_N` with vertex set `Fin N`. -/
def pathAdj (N : ℕ) (i j : Fin N) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

instance (N : ℕ) : DecidableRel (pathAdj N) :=
  fun i j => inferInstanceAs (Decidable (_ ∨ _))

lemma pathAdj_symm {N : ℕ} {i j : Fin N} (h : pathAdj N i j) : pathAdj N j i :=
  h.symm

/-- Real path Laplacian `(L v)_i = ∑_{j ~ i} (v_i - v_j)`. -/
def pathLaplacian (N : ℕ) (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, if pathAdj N i j then (v i - v j) else 0

/-- Extended coordinate along `P_N` with boundary reflection `z(-1) = z(0)` and `z(N) = z(N-1)`. -/
def extCoord {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (t : ℤ) : ℝ :=
  if h0 : t < 0 then v ⟨0, hN⟩
  else if h1 : (N : ℤ) ≤ t then v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  else v ⟨t.toNat, by omega⟩

/-- Key identity: `(2 v - L v)_i = extCoord v (i - 1) + extCoord v (i + 1)`. -/
lemma two_sub_pathLaplacian_eq {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (i : Fin N) :
    2 * v i - pathLaplacian N v i =
      extCoord hN v (i.val - 1 : ℤ) + extCoord hN v (i.val + 1 : ℤ) := by
  classical
  have hi := i.isLt
  -- Split the sum over j : Fin N into left neighbor (if i > 0) and right neighbor (if i + 1 < N).
  let leftTerm : ℝ := if h : 0 < i.val then v i - v ⟨i.val - 1, by omega⟩ else 0
  let rightTerm : ℝ := if h : i.val + 1 < N then v i - v ⟨i.val + 1, h⟩ else 0
  have hL : pathLaplacian N v i = leftTerm + rightTerm := by
    simp only [pathLaplacian]
    have hsplit : ∀ j : Fin N,
        (if pathAdj N i j then v i - v j else 0) =
        (if j.val + 1 = i.val then v i - v j else 0) +
        (if i.val + 1 = j.val then v i - v j else 0) := by
      intro j
      simp only [pathAdj]
      by_cases h1 : j.val + 1 = i.val
      · have h2 : ¬ (i.val + 1 = j.val) := by omega
        simp [h1, h2]
      · by_cases h2 : i.val + 1 = j.val
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · by_cases h0 : 0 < i.val
      · simp only [leftTerm, h0, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have : i.val - 1 + 1 = i.val := by omega
          simp [this, h0]
        · intro j _ hjne
          have : j.val + 1 ≠ i.val := by
            intro heq; apply hjne; exact Fin.ext (by dsimp; omega)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hi0 : i.val = 0 := by omega
        simp only [leftTerm, h0, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro j _
        have : j.val + 1 ≠ i.val := by omega
        simp [this]
    · by_cases h1 : i.val + 1 < N
      · simp only [rightTerm, h1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.val + 1, h1⟩]
        · simp
        · intro j _ hjne
          have : i.val + 1 ≠ j.val := by
            intro heq; apply hjne; exact Fin.ext (by dsimp; omega)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [rightTerm, h1, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro j _
        have hj := j.isLt
        have : i.val + 1 ≠ j.val := by omega
        simp [this]
  rw [hL]
  have hleft : v i - leftTerm = extCoord hN v (i.val - 1 : ℤ) := by
    by_cases h0 : 0 < i.val
    · simp only [leftTerm, h0, ↓reduceDIte, extCoord]
      have hnn : ¬ ((i.val : ℤ) - 1 < 0) := by omega
      have hlt : ¬ ((N : ℤ) ≤ (i.val : ℤ) - 1) := by omega
      simp only [hnn, hlt, ↓reduceDIte]
      have hidx : (⟨((i.val : ℤ) - 1).toNat, by omega⟩ : Fin N) = ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; ring
    · have hi0 : i.val = 0 := by omega
      simp only [leftTerm, h0, ↓reduceDIte, extCoord, hi0, Nat.cast_zero, zero_sub]
      have hlt0 : (-1 : ℤ) < 0 := by omega
      simp only [hlt0, Nat.lt_irrefl, ↓reduceDIte, sub_zero]
      exact congrArg v (show i = ⟨0, hN⟩ from Fin.ext hi0)
  have hright : v i - rightTerm = extCoord hN v (i.val + 1 : ℤ) := by
    by_cases h1 : i.val + 1 < N
    · simp only [rightTerm, h1, ↓reduceDIte, extCoord]
      have hnn : ¬ ((i.val : ℤ) + 1 < 0) := by omega
      have hlt : ¬ ((N : ℤ) ≤ (i.val : ℤ) + 1) := by omega
      simp only [hnn, hlt, ↓reduceDIte]
      have hidx : (⟨((i.val : ℤ) + 1).toNat, by omega⟩ : Fin N) = ⟨i.val + 1, h1⟩ :=
        Fin.ext (by simp)
      rw [hidx]; ring
    · have hi1 : i.val = N - 1 := by omega
      simp only [rightTerm, h1, ↓reduceDIte, extCoord]
      have hnn : ¬ ((i.val : ℤ) + 1 < 0) := by omega
      have hge : (N : ℤ) ≤ (i.val : ℤ) + 1 := by omega
      simp only [hnn, hge, ↓reduceDIte, sub_zero]
      exact congrArg v (Fin.ext (by dsimp; exact hi1))
  linarith

/-- The path Laplacian is symmetric: `∑ i, u i * (L v i) = ∑ i, (L u i) * v i`. -/
lemma pathLaplacian_symm (N : ℕ) (u v : Fin N → ℝ) :
    ∑ i : Fin N, u i * pathLaplacian N v i = ∑ i : Fin N, pathLaplacian N u i * v i := by
  simp only [pathLaplacian, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ i : Fin N, ∑ j : Fin N, u i * (if pathAdj N i j then v i - v j else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if pathAdj N i j then u i * v i else 0) -
      (∑ i : Fin N, ∑ j : Fin N, if pathAdj N i j then u i * v j else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (if pathAdj N i j then u i - u j else 0) * v i =
      (∑ i : Fin N, ∑ j : Fin N, if pathAdj N i j then u i * v i else 0) -
      (∑ i : Fin N, ∑ j : Fin N, if pathAdj N i j then u j * v i else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  rw [h1, h2]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have hsym : pathAdj N i j ↔ pathAdj N j i := ⟨pathAdj_symm, pathAdj_symm⟩
  simp only [hsym]

/-- The coupled-cell vector field `f_i(x) = g(x_i) + ∑_{j ~ i} h(x_j - x_i)` from `(eq:chain)`. -/
def chainField {V : Type*} [AddCommGroup V] [Module ℝ V] (N : ℕ)
    (g : V → V) (h : V →ₗ[ℝ] V) (x : Fin N → V) (i : Fin N) : V :=
  g (x i) + ∑ j : Fin N, if pathAdj N i j then h (x j - x i) else 0

/-- A linear subspace `U ≤ (Fin N → V)` is a *common invariant subspace* of `(eq:chain)`
if `f(U) ⊆ U` for every smooth (`C^∞`) odd `g : V → V` and every linear `h : V →ₗ[ℝ] V`. -/
def IsCommonInvariant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (U : Submodule ℝ (Fin N → V)) : Prop :=
  ∀ (g : V → V), ContDiff ℝ (⊤ : ℕ∞) g → (∀ v : V, g (-v) = -g v) →
    ∀ (h : V →ₗ[ℝ] V), ∀ x ∈ U, chainField N g h x ∈ U

/-! ## Section 2: Finite Subspace Non-Covering and Smooth Odd Interpolation -/

section RealVectorHelpers

/-- A real vector space cannot be covered by finitely many proper subspaces. -/
lemma exists_not_mem_finset_subspaces {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Finset (Submodule ℝ E)) (hprop : ∀ H ∈ W, H ≠ ⊤) :
    ∃ x : E, ∀ H ∈ W, x ∉ H := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert H W' hHnot ih =>
      obtain ⟨y, hy⟩ := ih (fun K hK => hprop K (Finset.mem_insert_of_mem hK))
      by_cases hyH : y ∈ H
      · -- Pick z ∉ H (exists since H ≠ ⊤).
        have hHne : H ≠ ⊤ := hprop H (Finset.mem_insert_self H W')
        have hexz : ∃ z : E, z ∉ H := by
          by_contra hall; push Not at hall
          exact hHne (Submodule.eq_top_iff'.mpr hall)
        rcases hexz with ⟨z, hz⟩
        -- For each K ∈ W', at most one scalar t ∈ ℝ has y + t • z ∈ K (since y ∉ K).
        have huniq : ∀ K ∈ W', ∀ t₁ t₂ : ℝ, y + t₁ • z ∈ K → y + t₂ • z ∈ K → t₁ = t₂ := by
          intro K hK t₁ t₂ h1 h2
          by_contra hne
          have hsub : (t₁ - t₂) • z ∈ K := by
            have := K.sub_mem h1 h2
            simpa [sub_smul] using this
          have hzK : z ∈ K := by
            have := K.smul_mem (t₁ - t₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          have hyK : y ∈ K := by
            have := K.sub_mem h1 (K.smul_mem t₁ hzK)
            simpa using this
          exact hy K hK hyK
        -- Collect the bad scalar (if any) for each K ∈ W', plus 0 for H.
        let badOf : Submodule ℝ E → Finset ℝ := fun K =>
          if h : ∃ t : ℝ, y + t • z ∈ K then {h.choose} else ∅
        let bad : Finset ℝ := insert 0 (W'.biUnion badOf)
        obtain ⟨t, -, htnot⟩ := Set.infinite_univ.exists_notMem_finset bad
        refine ⟨y + t • z, fun K hK => ?_⟩
        rcases Finset.mem_insert.mp hK with rfl | hKW'
        · intro hmem
          have ht0 : t ≠ 0 := fun h => htnot (h ▸ Finset.mem_insert_self 0 _)
          have htz : t • z ∈ K := by
            have := K.sub_mem hmem hyH
            simpa using this
          have hzH : z ∈ K := by
            have := K.smul_mem t⁻¹ htz
            rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
          exact hz hzH
        · intro hmem
          have hex : ∃ s : ℝ, y + s • z ∈ K := ⟨t, hmem⟩
          have ht_eq : t = hex.choose := huniq K hKW' t hex.choose hmem hex.choose_spec
          apply htnot
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_biUnion]
          exact ⟨K, hKW', by simp [badOf, hex, ht_eq]⟩
      · refine ⟨y, fun K hK => ?_⟩
        rcases Finset.mem_insert.mp hK with rfl | hKW'
        · exact hyH
        · exact hy K hKW'

/-- Every nonzero vector in a real vector space is separated from `0` by some linear functional. -/
lemma exists_dual_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V} (hv : v ≠ 0) :
    ∃ φ : V →ₗ[ℝ] ℝ, φ v ≠ 0 := by
  classical
  obtain ⟨ι, ⟨b⟩⟩ := Module.Basis.exists_basis ℝ V
  have hex : ∃ i : ι, b.repr v i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : b.repr v = 0 := Finsupp.ext hall
    exact hv (b.repr.injective (by simp [h0]))
  rcases hex with ⟨i, hi⟩
  exact ⟨b.coord i, hi⟩

/-- Given a finite set `S : Finset V`, there exists a linear functional `φ : V →ₗ[ℝ] ℝ`
that is injective on `S`. -/
lemma exists_separating_functional {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V) :
    ∃ φ : V →ₗ[ℝ] ℝ, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → φ u ≠ φ v := by
  classical
  let pairs : Finset (V × V) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let kerOf : (V × V) → Submodule ℝ (V →ₗ[ℝ] ℝ) := fun p =>
    LinearMap.ker (LinearMap.applyₗ (p.1 - p.2))
  let W : Finset (Submodule ℝ (V →ₗ[ℝ] ℝ)) := pairs.image kerOf
  have hprop : ∀ H ∈ W, H ≠ ⊤ := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨⟨u, v⟩, hp, rfl⟩
    have huv : u - v ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero huv
    intro htop
    have hmem : ψ ∈ kerOf (u, v) := htop.symm ▸ Submodule.mem_top
    exact hψ hmem
  obtain ⟨φ, hφ⟩ := exists_not_mem_finset_subspaces W hprop
  refine ⟨φ, fun u hu v hv huv hEq => ?_⟩
  have hp : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
  have hW : kerOf (u, v) ∈ W := Finset.mem_image_of_mem kerOf hp
  apply hφ (kerOf (u, v)) hW
  show φ (u - v) = 0
  rw [map_sub, hEq, sub_self]

/-- Smooth (`C^∞`) odd interpolation on a finite-dimensional real normed space `V`:
given finitely many nonzero representatives `rep : Fin s → V` with `rep a ≠ ± rep b` for `a ≠ b`,
and arbitrary target vectors `tgt : Fin s → V`, there exists a smooth odd map `g : V → V`
with `g (rep a) = tgt a` for every `a : Fin s`. -/
lemma exists_smooth_odd_interp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : ℕ}
    (rep : Fin s → V)
    (hrep_ne0 : ∀ a : Fin s, rep a ≠ 0)
    (hrep_indep : ∀ a b : Fin s, a ≠ b → rep a ≠ rep b ∧ rep a ≠ -rep b)
    (tgt : Fin s → V) :
    ∃ g : V → V, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ v : V, g (-v) = -g v) ∧
      ∀ a : Fin s, g (rep a) = tgt a := by
  classical
  -- Build finite set S containing 0 and all ±rep a, then separate S by a linear functional φ.
  let S : Finset V :=
    insert 0 (Finset.univ.image rep ∪ Finset.univ.image (fun a => -rep a))
  obtain ⟨φ, hφ⟩ := exists_separating_functional S
  have h0S : (0 : V) ∈ S := Finset.mem_insert_self _ _
  have hrepS : ∀ a : Fin s, rep a ∈ S := fun a =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hnegS : ∀ a : Fin s, -rep a ∈ S := fun a =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  let c : Fin s → ℝ := fun a => φ (rep a)
  have hc_ne0 : ∀ a : Fin s, c a ≠ 0 := by
    intro a
    have h := hφ (rep a) (hrepS a) 0 h0S (hrep_ne0 a)
    simpa [c] using h
  have hc_sq_ne : ∀ a b : Fin s, a ≠ b → c a ^ 2 - c b ^ 2 ≠ 0 := by
    intro a b hab
    have h1 : c a ≠ c b := hφ (rep a) (hrepS a) (rep b) (hrepS b) (hrep_indep a b hab).1
    have h2 : c a ≠ -c b := by
      have := hφ (rep a) (hrepS a) (-rep b) (hnegS b) (hrep_indep a b hab).2
      simpa [c, map_neg] using this
    have hfac : c a ^ 2 - c b ^ 2 = (c a - c b) * (c a + c b) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (by intro h; exact h2 (by linarith))
  -- Continuous linear map version of φ (finite-dimensional ⇒ automatic continuity ⇒ C^∞).
  let φc : V →L[ℝ] ℝ := ⟨φ, φ.continuous_of_finiteDimensional⟩
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : V => φ v) := φc.contDiff
  -- Explicit odd Lagrange basis polynomial L_a(t) = (t / c a) * ∏_{b ≠ a} ((t^2 - c b^2) / (c a^2 - c b^2)).
  let L : Fin s → ℝ → ℝ := fun a t =>
    (t / c a) * ∏ b ∈ Finset.univ.erase a, ((t ^ 2 - c b ^ 2) / (c a ^ 2 - c b ^ 2))
  have hL_cd : ∀ a : Fin s, ContDiff ℝ (⊤ : ℕ∞) (L a) := by
    intro a
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / c a) :=
      contDiff_id.div_const (c a)
    have h2 : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => ∏ b ∈ Finset.univ.erase a, ((t ^ 2 - c b ^ 2) / (c a ^ 2 - c b ^ 2))) := by
      have hprod : ∀ S : Finset (Fin s), ContDiff ℝ (⊤ : ℕ∞)
          (fun t : ℝ => ∏ b ∈ S, ((t ^ 2 - c b ^ 2) / (c a ^ 2 - c b ^ 2))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ)))
        | insert b S' hb ih =>
            have hf : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t ^ 2 - c b ^ 2) / (c a ^ 2 - c b ^ 2)) :=
              ((contDiff_id.pow 2).sub contDiff_const).div_const _
            simpa [Finset.prod_insert hb] using hf.mul ih
      exact hprod _
    exact h1.mul h2
  have hL_odd : ∀ a : Fin s, ∀ t : ℝ, L a (-t) = -L a t := by
    intro a t
    simp only [L, neg_div, neg_sq, neg_mul]
  have hL_self : ∀ a : Fin s, L a (c a) = 1 := by
    intro a
    simp only [L, div_self (hc_ne0 a), one_mul]
    apply Finset.prod_eq_one
    intro b hb
    have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    exact div_self (hc_sq_ne a b hne)
  have hL_other : ∀ a b : Fin s, a ≠ b → L a (c b) = 0 := by
    intro a b hab
    simp only [L]
    have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hprod0 : ∏ j ∈ Finset.univ.erase a, ((c b ^ 2 - c j ^ 2) / (c a ^ 2 - c j ^ 2)) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    rw [hprod0, mul_zero]
  let g : V → V := fun v => ∑ a : Fin s, L a (φ v) • tgt a
  refine ⟨g, ?_, ?_, ?_⟩
  · apply ContDiff.sum
    intro a _
    exact ((hL_cd a).comp hφ_cd).smul contDiff_const
  · intro v
    simp only [g, map_neg, hL_odd, neg_smul, Finset.sum_neg_distrib]
  · intro a
    simp only [g]
    rw [Finset.sum_eq_single a]
    · simp only [c] at hL_self
      rw [hL_self a, one_smul]
    · intro b _ hba
      simp only [c] at hL_other
      rw [hL_other b a hba, zero_smul]
    · intro h; exact absurd (Finset.mem_univ a) h

end RealVectorHelpers

/-! ## Section 3: Signed Polydiagonals and `lem:linear` -/

/-- A real `N × s` matrix `Z` defines a *signed polydiagonal pattern* (with no unused variables)
if every row is either `0` or `±e_j` for some `j : Fin s`, and every variable `j` appears
in at least one row. -/
structure IsSignedPattern (N s : ℕ) (Z : Fin N → Fin s → ℝ) : Prop where
  row_spec : ∀ i : Fin N,
    (∀ j : Fin s, Z i j = 0) ∨
    ∃ (j : Fin s) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ ∀ k : Fin s, Z i k = if k = j then σ else 0
  col_used : ∀ j : Fin s, ∃ i : Fin N, Z i j ≠ 0

/-- The signed polydiagonal subspace of `Fin N → V` defined by `Z : Fin N → Fin s → ℝ`. -/
def patternSubspace {V : Type*} [AddCommGroup V] [Module ℝ V] {N s : ℕ}
    (Z : Fin N → Fin s → ℝ) : Submodule ℝ (Fin N → V) where
  carrier := {x | ∃ a : Fin s → V, ∀ i : Fin N, x i = ∑ j : Fin s, Z i j • a j}
  zero_mem' := ⟨0, fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun i => ?_⟩
    simp only [Pi.add_apply, ha i, hb i, smul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    refine ⟨c • a, fun i => ?_⟩
    simp only [Pi.smul_apply, ha i, Finset.smul_sum, smul_comm c]

/-- `L`-invariance of the real column space of `Z` (`(2I - L) Z = Z B`, equivalently `L Z = Z C`). -/
def ColSpaceLaplacianInvariant (N s : ℕ) (Z : Fin N → Fin s → ℝ) : Prop :=
  ∃ B : Fin s → Fin s → ℝ, ∀ (i : Fin N) (j : Fin s),
    2 * Z i j - pathLaplacian N (fun r => Z r j) i = ∑ k : Fin s, Z i k * B k j

/-- **Lemma 2.1 (`lem:linear`) Part 1**:
Every common invariant subspace `U` of `(eq:chain)` is a signed polydiagonal `patternSubspace Z`
with no unused variables. -/
theorem lem_linear_is_signed_polydiagonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {N : ℕ}
    (U : Submodule ℝ (Fin N → V)) (hU : IsCommonInvariant N U) :
    ∃ (s : ℕ) (Z : Fin N → Fin s → ℝ), IsSignedPattern N s Z ∧ U = patternSubspace Z := by
  classical
  -- Record all coordinate identities x_i = 0, x_i = x_j, x_i = -x_j NOT holding identically on U.
  let sub0 : Fin N → Submodule ℝ U := fun i =>
    { carrier := {x : U | x.1 i = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by change a.1 i + b.1 i = 0; rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, add_zero]
      smul_mem' := fun c {a} ha => by change c • a.1 i = 0; rw [Set.mem_ofPred_eq.mp ha, smul_zero] }
  let subEq : Fin N × Fin N → Submodule ℝ U := fun p =>
    { carrier := {x : U | x.1 p.1 = x.1 p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by change a.1 p.1 + b.1 p.1 = a.1 p.2 + b.1 p.2; rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb]
      smul_mem' := fun c {a} ha => by change c • a.1 p.1 = c • a.1 p.2; rw [Set.mem_ofPred_eq.mp ha] }
  let subNeg : Fin N × Fin N → Submodule ℝ U := fun p =>
    { carrier := {x : U | x.1 p.1 = -x.1 p.2}
      zero_mem' := by change (0 : V) = -(0 : V); simp
      add_mem' := fun {a b} ha hb => by
        change a.1 p.1 + b.1 p.1 = -(a.1 p.2 + b.1 p.2)
        rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, neg_add]
      smul_mem' := fun c {a} ha => by
        change c • a.1 p.1 = -(c • a.1 p.2)
        rw [Set.mem_ofPred_eq.mp ha, smul_neg] }
  let W : Finset (Submodule ℝ U) :=
    ((Finset.univ.image sub0) ∪ (Finset.univ.image subEq) ∪ (Finset.univ.image subNeg)).filter
      (fun H => H ≠ ⊤)
  obtain ⟨x0, hx0⟩ := exists_not_mem_finset_subspaces W (fun H hH => (Finset.mem_filter.mp hH).2)
  -- Helper: any coordinate identity satisfied by x0 holds identically on U!
  have h0_imp : ∀ i : Fin N, x0.1 i = 0 → ∀ x ∈ U, x i = 0 := by
    intro i hi x hx
    have htop : sub0 i = ⊤ := by
      by_contra hne
      have hmem : sub0 i ∈ W := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hne⟩
      exact hx0 (sub0 i) hmem hi
    have : (⟨x, hx⟩ : U) ∈ sub0 i := htop.symm ▸ Submodule.mem_top
    exact this
  have hEq_imp : ∀ i j : Fin N, x0.1 i = x0.1 j → ∀ x ∈ U, x i = x j := by
    intro i j hij x hx
    have htop : subEq (i, j) = ⊤ := by
      by_contra hne
      have hmem : subEq (i, j) ∈ W := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))), hne⟩
      exact hx0 (subEq (i, j)) hmem hij
    have : (⟨x, hx⟩ : U) ∈ subEq (i, j) := htop.symm ▸ Submodule.mem_top
    exact this
  have hNeg_imp : ∀ i j : Fin N, x0.1 i = -x0.1 j → ∀ x ∈ U, x i = -x j := by
    intro i j hij x hx
    have htop : subNeg (i, j) = ⊤ := by
      by_contra hne
      have hmem : subNeg (i, j) ∈ W := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))), hne⟩
      exact hx0 (subNeg (i, j)) hmem hij
    have : (⟨x, hx⟩ : U) ∈ subNeg (i, j) := htop.symm ▸ Submodule.mem_top
    exact this
  -- Partition the nonzero coordinates of x0 into ±-equivalence classes using minimal index reps!
  let nzIdx : Finset (Fin N) := Finset.univ.filter (fun i => x0.1 i ≠ 0)
  let canonIdx : Fin N → Option (Fin N) := fun i =>
    if h : x0.1 i = 0 then none
    else some ((Finset.univ.filter (fun j => x0.1 j = x0.1 i ∨ x0.1 j = -x0.1 i)).min'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩)
  let repIdxSet : Finset (Fin N) := nzIdx.filter (fun i => canonIdx i = some i)
  let s := repIdxSet.card
  let repEquiv : Fin s ≃ {r // r ∈ repIdxSet} := (Fintype.equivFinOfCardEq (Fintype.card_coe repIdxSet)).symm
  let repIdx : Fin s → Fin N := fun a => (repEquiv a).1
  let rep : Fin s → V := fun a => x0.1 (repIdx a)
  have hcanon_idem : ∀ i : Fin N, x0.1 i ≠ 0 →
      ∃ r ∈ repIdxSet, (x0.1 i = x0.1 r ∨ x0.1 i = -x0.1 r) ∧ canonIdx i = some r := by
    intro i hi
    let cls : Finset (Fin N) := Finset.univ.filter (fun j => x0.1 j = x0.1 i ∨ x0.1 j = -x0.1 i)
    have hcls_ne : cls.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩
    let r := cls.min' hcls_ne
    have hr_cls : r ∈ cls := Finset.min'_mem cls hcls_ne
    have hr_rel : x0.1 r = x0.1 i ∨ x0.1 r = -x0.1 i := (Finset.mem_filter.mp hr_cls).2
    have hr_nz : x0.1 r ≠ 0 := by
      rcases hr_rel with h | h
      · rwa [h]
      · intro h0; rw [h0] at h; exact hi (neg_eq_zero.mp h.symm)
    have hcls_eq : Finset.univ.filter (fun j => x0.1 j = x0.1 r ∨ x0.1 j = -x0.1 r) = cls := by
      ext j; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hr_rel with h | h
      · rw [h]
      · rw [h, neg_neg, or_comm]
    have hmin_congr : ∀ {s t : Finset (Fin N)} (hs : s.Nonempty) (ht : t.Nonempty),
        s = t → s.min' hs = t.min' ht := by rintro s _ hs ht rfl; rfl
    have hcr : canonIdx r = some r := by
      simp only [canonIdx, dite_eq_right hr_nz]
      congr 1; exact hmin_congr _ hcls_ne hcls_eq
    have hci : canonIdx i = some r := by
      simp only [canonIdx, dite_eq_right hi]; rfl
    have hir : x0.1 i = x0.1 r ∨ x0.1 i = -x0.1 r := by
      rcases hr_rel with h | h
      · exact Or.inl h.symm
      · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_nz⟩, hcr⟩, hir, hci⟩
  have hrep_ne0 : ∀ a : Fin s, rep a ≠ 0 := fun a =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (repEquiv a).2).1).2
  have hrep_indep : ∀ a b : Fin s, a ≠ b → rep a ≠ rep b ∧ rep a ≠ -rep b := by
    intro a b hab
    have hr_ne : repIdx a ≠ repIdx b := fun h => hab (repEquiv.injective (Subtype.ext h))
    have hca : canonIdx (repIdx a) = some (repIdx a) := (Finset.mem_filter.mp (repEquiv a).2).2
    have hcb : canonIdx (repIdx b) = some (repIdx b) := (Finset.mem_filter.mp (repEquiv b).2).2
    have hrel_imp : (rep a = rep b ∨ rep a = -rep b) → repIdx a = repIdx b := by
      intro hrel
      have hcls_eq :
          Finset.univ.filter (fun j => x0.1 j = rep a ∨ x0.1 j = -rep a) =
          Finset.univ.filter (fun j => x0.1 j = rep b ∨ x0.1 j = -rep b) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hrel with h | h
        · rw [h]
        · rw [h, neg_neg, or_comm]
      have hEq : canonIdx (repIdx a) = canonIdx (repIdx b) := by
        have ha0 : x0.1 (repIdx a) ≠ 0 := hrep_ne0 a
        have hb0 : x0.1 (repIdx b) ≠ 0 := hrep_ne0 b
        simp only [canonIdx, dite_eq_right ha0, dite_eq_right hb0]
        congr 1
        have hmin_congr : ∀ {s t : Finset (Fin N)} (hs : s.Nonempty) (ht : t.Nonempty),
            s = t → s.min' hs = t.min' ht := by rintro s _ hs ht rfl; rfl
        exact hmin_congr _ _ hcls_eq
      rw [hca, hcb] at hEq
      exact Option.some.inj hEq
    exact ⟨fun h => hr_ne (hrel_imp (Or.inl h)), fun h => hr_ne (hrel_imp (Or.inr h))⟩
  -- Define Z : Fin N → Fin s → ℝ!
  let Z : Fin N → Fin s → ℝ := fun i a =>
    if x0.1 i = 0 then 0
    else if x0.1 i = rep a then 1
    else if x0.1 i = -rep a then -1
    else 0
  have hZ_pat : IsSignedPattern N s Z := by
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hi0 : x0.1 i = 0
      · exact Or.inl (fun a => by simp [Z, hi0])
      · rcases hcanon_idem i hi0 with ⟨r, hr_mem, hr_rel, _⟩
        let a : Fin s := repEquiv.symm ⟨r, hr_mem⟩
        have hra : rep a = x0.1 r := by simp [rep, repIdx, a]
        rcases hr_rel with hpos | hneg
        · refine Or.inr ⟨a, 1, Or.inl rfl, fun k => ?_⟩
          simp only [Z, hi0, ↓reduceIte]
          by_cases hka : k = a
          · subst hka; rw [hra, hpos]; simp
          · have hne1 : x0.1 i ≠ rep k := by
              rw [hpos, ← hra]; exact (hrep_indep a k (Ne.symm hka)).1
            have hne2 : x0.1 i ≠ -rep k := by
              rw [hpos, ← hra]; exact (hrep_indep a k (Ne.symm hka)).2
            simp [hka, hne1, hne2]
        · refine Or.inr ⟨a, -1, Or.inr rfl, fun k => ?_⟩
          simp only [Z, hi0, ↓reduceIte]
          by_cases hka : k = a
          · subst hka
            have hne1 : x0.1 i ≠ rep a := by
              rw [hneg, ← hra]; intro hEq
              have : (2 : ℝ) • rep a = 0 := by
                calc (2 : ℝ) • rep a = rep a + rep a := two_smul ℝ _
                  _ = (-rep a) + rep a := by exact congrArg (fun y => y + rep a) hEq.symm
                  _ = 0 := neg_add_cancel _
              exact hrep_ne0 a (by simpa using this)
            have heq2 : x0.1 i = -rep a := by rw [hneg, hra]
            rw [if_neg hne1]; simp [heq2]
          · have hne1 : x0.1 i ≠ rep k := by
              rw [hneg, ← hra]; intro hEq
              exact (hrep_indep a k (Ne.symm hka)).2 (neg_eq_iff_eq_neg.mp hEq)
            have hne2 : x0.1 i ≠ -rep k := by
              rw [hneg, ← hra]; intro hEq
              exact (hrep_indep a k (Ne.symm hka)).1 (neg_inj.mp hEq)
            simp [hka, hne1, hne2]
    · intro a
      refine ⟨repIdx a, ?_⟩
      have hnz : x0.1 (repIdx a) ≠ 0 := hrep_ne0 a
      simp [Z, hnz, rep]
  -- Prove U = patternSubspace Z!
  refine ⟨s, Z, hZ_pat, le_antisymm ?_ ?_⟩
  · -- U ≤ patternSubspace Z: every x ∈ U satisfies the recorded identities!
    intro x hx
    refine ⟨fun a => x (repIdx a), fun i => ?_⟩
    rcases hZ_pat.row_spec i with hzero | ⟨a, σ, hσ, hrow⟩
    · have hi0 : x0.1 i = 0 := by
        by_contra hnz
        rcases hcanon_idem i hnz with ⟨r, hr_mem, hr_rel, _⟩
        let a : Fin s := repEquiv.symm ⟨r, hr_mem⟩
        have hra : rep a = x0.1 r := by simp [rep, repIdx, a]
        have hz := hzero a
        simp only [Z, hnz, ↓reduceIte, hra] at hz
        rcases hr_rel with hpos | hneg
        · simp [hpos] at hz
        · by_cases hp : x0.1 i = x0.1 r
          · simp [hp] at hz
          · simp [hneg] at hz; split_ifs at hz <;> norm_num at hz
      simp only [hzero, zero_smul, Finset.sum_const_zero]
      exact h0_imp i hi0 x hx
    · simp_rw [hrow]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        have hza : Z i a = σ := by simpa using hrow a
        rcases hσ with rfl | rfl
        · rw [one_smul]
          have heq0 : x0.1 i = rep a := by
            simp only [Z] at hza
            split_ifs at hza with h1 h2 h3
            · norm_num at hza
            · exact h2
            · norm_num at hza
            · norm_num at hza
          exact hEq_imp i (repIdx a) heq0 x hx
        · rw [neg_one_smul]
          have hneg0 : x0.1 i = -rep a := by
            simp only [Z] at hza
            split_ifs at hza with h1 h2 h3
            · norm_num at hza
            · norm_num at hza
            · exact h3
            · norm_num at hza
          exact hNeg_imp i (repIdx a) hneg0 x hx
      · intro k _ hka; simp [hka]
      · intro h; exact absurd (Finset.mem_univ a) h
  · -- patternSubspace Z ≤ U: realize any a : Fin s → V as f(x0) with h = 0 and smooth odd g!
    rintro x ⟨a, hxa⟩
    obtain ⟨g, hg_cd, hg_odd, hg_val⟩ := exists_smooth_odd_interp rep hrep_ne0 hrep_indep a
    have hgx0 : chainField N g 0 x0.1 ∈ U := hU g hg_cd hg_odd 0 x0.1 x0.2
    have hEq : x = chainField N g 0 x0.1 := by
      ext i
      simp only [chainField, LinearMap.zero_apply, ite_self, Finset.sum_const_zero, add_zero, hxa i]
      rcases hZ_pat.row_spec i with hzero | ⟨k, σ, hσ, hrow⟩
      · have hi0 : x0.1 i = 0 := by
          by_contra hnz
          rcases hcanon_idem i hnz with ⟨r, hr_mem, hr_rel, _⟩
          let k : Fin s := repEquiv.symm ⟨r, hr_mem⟩
          have hrk : rep k = x0.1 r := by simp [rep, repIdx, k]
          have hz := hzero k
          simp only [Z, hnz, ↓reduceIte, hrk] at hz
          rcases hr_rel with hpos | hneg
          · simp [hpos] at hz
          · by_cases hp : x0.1 i = x0.1 r
            · simp [hp] at hz
            · simp [hneg] at hz; split_ifs at hz <;> norm_num at hz
        have hg0 : g 0 = 0 := by
          have := hg_odd 0
          rw [neg_zero] at this
          have h2 : (2 : ℝ) • g 0 = 0 := by
            calc (2 : ℝ) • g 0 = g 0 + g 0 := two_smul ℝ _
              _ = g 0 + (-g 0) := by conv_rhs => rw [← this]
              _ = 0 := add_neg_cancel _
          simpa using h2
        simp [hzero, hi0, hg0]
      · simp_rw [hrow]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]
          have hzk : Z i k = σ := by simpa using hrow k
          rcases hσ with rfl | rfl
          · have heq0 : x0.1 i = rep k := by
              simp only [Z] at hzk
              split_ifs at hzk with h1 h2 h3
              · norm_num at hzk
              · exact h2
              · norm_num at hzk
              · norm_num at hzk
            rw [one_smul, heq0, hg_val k]
          · have hneg0 : x0.1 i = -rep k := by
              simp only [Z] at hzk
              split_ifs at hzk with h1 h2 h3
              · norm_num at hzk
              · norm_num at hzk
              · exact h3
              · norm_num at hzk
            rw [neg_one_smul, hneg0, hg_odd, hg_val k]
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
    rwa [hEq]

/-- **Lemma 2.1 (`lem:linear`) Part 2**:
A signed polydiagonal `patternSubspace Z` (with no unused variables) is common-invariant
if and only if `L` preserves the real column space of `Z`. -/
theorem lem_linear_iff_laplacian_invariant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {N s : ℕ}
    (Z : Fin N → Fin s → ℝ) (hZ : IsSignedPattern N s Z) :
    IsCommonInvariant N (patternSubspace (V := V) Z) ↔ ColSpaceLaplacianInvariant N s Z := by
  classical
  -- Key helper: how -L acts on `fun i => ∑ k, Z i k • a k`!
  have hcouple : ∀ (h : V →ₗ[ℝ] V) (a : Fin s → V) (i : Fin N),
      (∑ j : Fin N, if pathAdj N i j then h ((∑ k : Fin s, Z j k • a k) - (∑ k : Fin s, Z i k • a k)) else 0) =
      ∑ k : Fin s, (-pathLaplacian N (fun r => Z r k) i) • h (a k) := by
    intro h a i
    have hstep : ∀ j : Fin N,
        (if pathAdj N i j then h ((∑ k : Fin s, Z j k • a k) - (∑ k : Fin s, Z i k • a k)) else 0) =
        ∑ k : Fin s, (if pathAdj N i j then (-(Z i k - Z j k)) • h (a k) else 0) := by
      intro j
      split_ifs with hadj
      · rw [map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [map_smul, map_smul, neg_sub, sub_smul]
      · simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    simp only [pathLaplacian, Finset.sum_neg_distrib, neg_smul, Finset.sum_smul]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  constructor
  · intro hinv
    obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero hv0
    -- For each column j : Fin s, apply chainField with g = 0 and h = id to x_j(i) = Z i j • v0!
    have hex_col : ∀ j : Fin s, ∃ b : Fin s → ℝ,
        ∀ i : Fin N, (-pathLaplacian N (fun r => Z r j) i) = ∑ k : Fin s, Z i k * b k := by
      intro j
      let a0 : Fin s → V := fun k => if k = j then v0 else 0
      let xj : Fin N → V := fun i => ∑ k : Fin s, Z i k • a0 k
      have hxj_mem : xj ∈ patternSubspace Z := ⟨a0, fun _ => rfl⟩
      have hcd0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : V => (0 : V)) := contDiff_const
      have hodd0 : ∀ v : V, (fun _ : V => (0 : V)) (-v) = -(fun _ : V => (0 : V)) v := fun _ => by simp
      have hres : chainField N (fun _ => 0) LinearMap.id xj ∈ patternSubspace Z :=
        hinv (fun _ => 0) hcd0 hodd0 LinearMap.id xj hxj_mem
      rcases hres with ⟨c, hc⟩
      refine ⟨fun k => φ (c k) / φ v0, fun i => ?_⟩
      have hi := hc i
      simp only [chainField, zero_add, xj] at hi
      rw [hcouple LinearMap.id a0 i] at hi
      have hL_single : (∑ k : Fin s, (-pathLaplacian N (fun r => Z r k) i) • (LinearMap.id : V →ₗ[ℝ] V) (a0 k)) =
          (-pathLaplacian N (fun r => Z r j) i) • v0 := by
        rw [Finset.sum_eq_single j]
        · simp [a0]
        · intro k _ hkj; simp [a0, hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hL_single] at hi
      have hφ_eq := congrArg φ hi
      simp only [map_smul, smul_eq_mul, map_sum] at hφ_eq
      have hdiv : (-pathLaplacian N (fun r => Z r j) i) =
          (∑ k : Fin s, Z i k * φ (c k)) / φ v0 := by
        rw [← hφ_eq, mul_div_cancel_right₀ _ hφ]
      rw [hdiv, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    choose C hC using hex_col
    refine ⟨fun k j => (if k = j then (2 : ℝ) else 0) + C j k, fun i j => ?_⟩
    have h1 := hC j i
    have h2 : ∑ k : Fin s, Z i k * ((if k = j then (2 : ℝ) else 0) + C j k) =
        2 * Z i j + ∑ k : Fin s, Z i k * C j k := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h2, ← h1]; ring
  · rintro ⟨B, hB⟩ g _ hg_odd h x ⟨a, hxa⟩
    have hg0 : g 0 = 0 := by
      have := hg_odd 0; rw [neg_zero] at this
      have h2 : (2 : ℝ) • g 0 = 0 := by
        calc (2 : ℝ) • g 0 = g 0 + g 0 := two_smul ℝ _
          _ = g 0 + (-g 0) := by conv_rhs => rw [← this]
          _ = 0 := add_neg_cancel _
      simpa using h2
    -- Part 1: g(x_i) = ∑ k, Z i k • g(a k) since each row of Z is 0 or ±e_k and g is odd!
    have hg_term : ∀ i : Fin N, g (x i) = ∑ k : Fin s, Z i k • g (a k) := by
      intro i
      rw [hxa i]
      rcases hZ.row_spec i with hzero | ⟨j, σ, hσ, hrow⟩
      · simp [hzero, hg0]
      · simp_rw [hrow]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          rcases hσ with rfl | rfl
          · simp
          · simp [hg_odd]
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
    -- Part 2: coupling term = ∑ k, Z i k • (∑ j, (B k j - 2 δ_{kj}) • h(a j))!
    refine ⟨fun k => g (a k) + ∑ j : Fin s, (B k j - if k = j then 2 else 0) • h (a j), fun i => ?_⟩
    simp only [chainField, hg_term i]
    have hxa_fun : x = fun r => ∑ k : Fin s, Z r k • a k := funext hxa
    rw [hxa_fun, hcouple h a i]
    simp_rw [smul_add, Finset.sum_add_distrib]
    congr 1
    have hL_eq : ∀ j : Fin s, -pathLaplacian N (fun r => Z r j) i =
        ∑ k : Fin s, Z i k * (B k j - if k = j then 2 else 0) := by
      intro j
      have hb := hB i j
      have hsub : ∑ k : Fin s, Z i k * (B k j - if k = j then 2 else 0) =
          (∑ k : Fin s, Z i k * B k j) - 2 * Z i j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      linarith
    simp_rw [hL_eq, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]

/-! ## Section 4: Symmetry and the Four-Way Turn Lemma (`lem:turn`) -/

/-- The symmetry equation `W B = Bᵀ W` (`eq:sym`) where `W_jj = ∑_i (Z i j)^2 > 0`. -/
lemma colSpace_B_symm {N s : ℕ} (Z : Fin N → Fin s → ℝ) (hZ : IsSignedPattern N s Z)
    (B : Fin s → Fin s → ℝ)
    (hB : ∀ i j, 2 * Z i j - pathLaplacian N (fun r => Z r j) i = ∑ k : Fin s, Z i k * B k j) :
    let W : Fin s → ℝ := fun k => ∑ i : Fin N, (Z i k) ^ 2
    (∀ k : Fin s, 0 < W k) ∧ ∀ a b : Fin s, W a * B a b = W b * B b a := by
  intro W
  -- Orthogonality of distinct columns of Z (each row has at most one nonzero entry!).
  have horth : ∀ a b : Fin s, ∑ i : Fin N, Z i a * Z i b = if a = b then W a else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, W, sq]
    · simp only [hab, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      rcases hZ.row_spec i with h0 | ⟨j, σ, _, hrow⟩
      · simp [h0]
      · rw [hrow a, hrow b]
        by_cases ha : a = j
        · subst ha; simp [Ne.symm hab]
        · simp [ha]
  refine ⟨?_, ?_⟩
  · intro k
    rcases hZ.col_used k with ⟨i, hi⟩
    have hpos : 0 < (Z i k) ^ 2 := sq_pos_of_ne_zero hi
    have hle := Finset.single_le_sum (f := fun r : Fin N => (Z r k) ^ 2)
      (fun r _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  · intro a b
    have hLHS : W a * B a b =
        ∑ i : Fin N, Z i a * (2 * Z i b - pathLaplacian N (fun r => Z r b) i) := by
      simp_rw [hB, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hrew : ∀ k : Fin s,
          (∑ i : Fin N, Z i a * (Z i k * B k b)) = (∑ i : Fin N, Z i a * Z i k) * B k b := by
        intro k; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      simp_rw [hrew, horth]
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hRHS : W b * B b a =
        ∑ i : Fin N, Z i b * (2 * Z i a - pathLaplacian N (fun r => Z r a) i) := by
      simp_rw [hB, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hrew : ∀ k : Fin s,
          (∑ i : Fin N, Z i b * (Z i k * B k a)) = (∑ i : Fin N, Z i b * Z i k) * B k a := by
        intro k; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      simp_rw [hrew, horth]
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hLHS, hRHS]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin N, Z i a * (2 * Z i b)) = ∑ i : Fin N, Z i b * (2 * Z i a) := by
      apply Finset.sum_congr rfl; intro i _; ring
    have h2 := pathLaplacian_symm N (fun r => Z r a) (fun r => Z r b)
    have h2' : (∑ i : Fin N, pathLaplacian N (fun r => Z r a) i * Z i b) =
        ∑ i : Fin N, Z i b * pathLaplacian N (fun r => Z r a) i := by
      apply Finset.sum_congr rfl; intro i _; ring
    linarith

/-- Standard basis row `e_j : Fin s → ℝ`. -/
def stdRow {s : ℕ} (j : Fin s) : Fin s → ℝ := fun k => if k = j then 1 else 0

/-- **Lemma 2.2 (`lem:turn`)**:
For any nonzero (`s > 0`) signed pattern `Z` with `L`-invariant column space on `P_N` (`N ≥ 1`),
there exist a relabelling permutation `π : Equiv.Perm (Fin s)` and signs `ε : Fin s → ℝ` (`±1`)
such that the normalized pattern `Z' i k := ε k * Z i (π k)` satisfies:
1. `s ≤ N` and `Z' i = stdRow ⟨i.val, ...⟩` for every `i.val < s`;
2. Setting `f : Fin s → ℝ := fun k => extCoord hN (fun r => Z' r k) s` (the row at index `s`,
   or the reflected right endpoint `e_{s-1}` if `s = N`), we have ONE of the four turns:
   - `f = stdRow (Fin.last (s - 1))` (`e_s`),
   - `f = -stdRow (Fin.last (s - 1))` (`-e_s`),
   - `f = 0`, or
   - `2 ≤ s` and `f = stdRow ⟨s - 2, ...⟩` (`e_{s-1}`). -/
theorem lem_turn {N s : ℕ} (hN : 0 < N) (hs : 0 < s)
    (Z : Fin N → Fin s → ℝ) (hZ : IsSignedPattern N s Z)
    (hInv : ColSpaceLaplacianInvariant N s Z) :
    ∃ (π : Equiv.Perm (Fin s)) (ε : Fin s → ℝ) (B' : Fin s → Fin s → ℝ),
      (∀ k, ε k = 1 ∨ ε k = -1) ∧
      let Z' : Fin N → Fin s → ℝ := fun i k => ε k * Z i (π k)
      s ≤ N ∧
      (∀ (i : Fin N) (hi : i.val < s), Z' i = stdRow ⟨i.val, hi⟩) ∧
      (∀ i j, 2 * Z' i j - pathLaplacian N (fun r => Z' r j) i = ∑ k : Fin s, Z' i k * B' k j) ∧
      let f : Fin s → ℝ := fun k => extCoord hN (fun r => Z' r k) (s : ℤ)
      (f = stdRow ⟨s - 1, by omega⟩ ∨
       f = -stdRow ⟨s - 1, by omega⟩ ∨
       f = 0 ∨
       ∃ hs2 : 2 ≤ s, f = stdRow ⟨s - 2, by omega⟩) := by
  classical
  rcases hInv with ⟨B, hB⟩
  -- Row recurrence z_{i+1} = z_i B - z_{i-1} (for extended rows!).
  let extRow : ℤ → Fin s → ℝ := fun t k => extCoord hN (fun r => Z r k) t
  have hrec : ∀ (i : Fin N) (j : Fin s),
      extRow (i.val + 1 : ℤ) j = (∑ k : Fin s, Z i k * B k j) - extRow (i.val - 1 : ℤ) j := by
    intro i j
    have h1 := two_sub_pathLaplacian_eq hN (fun r => Z r j) i
    have h2 := hB i j
    dsimp only [extRow]; linarith
  -- Helper: if a row `Z i` is zero on a subset `T`? Even better: first show `Z 0 ≠ 0`!
  have hZ0_ne0 : ∃ j0 : Fin s, Z ⟨0, hN⟩ j0 ≠ 0 := by
    by_contra hall
    push Not at hall
    -- Induction on i shows Z i = 0 for all i : Fin N, contradicting col_used!
    have hall0 : ∀ (i : ℕ) (hi : i < N) (j : Fin s), Z ⟨i, hi⟩ j = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi j
        cases i with
        | zero => exact hall j
        | succ m =>
            have hmN : m < N := by omega
            have hstep := hrec ⟨m, hmN⟩ j
            have hZm : ∀ k, Z ⟨m, hmN⟩ k = 0 := fun k => ih m (Nat.lt_succ_self m) hmN k
            have hprev : extRow ((m : ℤ) - 1) j = 0 := by
              cases m with
              | zero =>
                  simp only [extRow, extCoord, Nat.cast_zero, zero_sub]
                  have hlt0 : (-1 : ℤ) < 0 := by omega
                  simp only [hlt0, ↓reduceDIte]
                  exact hall j
              | succ r =>
                  simp only [extRow, extCoord]
                  have h1 : ¬ ((r + 1 : ℕ) - 1 < (0 : ℤ)) := by omega
                  have h2 : ¬ ((N : ℤ) ≤ (r + 1 : ℕ) - 1) := by omega
                  simp only [h1, h2, ↓reduceDIte]
                  have hidx : (⟨(((r + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ : Fin N) = ⟨r, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx]
                  exact ih r (by omega) (by omega) j
            have hnext : extRow ((m : ℤ) + 1) j = Z ⟨m + 1, hi⟩ j := by
              simp only [extRow, extCoord]
              have h1 : ¬ ((m : ℤ) + 1 < 0) := by omega
              have h2 : ¬ ((N : ℤ) ≤ (m : ℤ) + 1) := by omega
              simp only [h1, h2, ↓reduceDIte]
              exact congrArg (fun idx => Z idx j) (Fin.ext (by dsimp))
            rw [hnext, hprev] at hstep
            simpa [hZm] using hstep
    obtain ⟨i, hi⟩ := hZ.col_used ⟨0, hs⟩
    exact hi (hall0 i.val i.isLt ⟨0, hs⟩)
  -- For each row i : Fin N, extract its variable index (if nonzero) and sign.
  have hrow_var : ∀ i : Fin N,
      (∀ k, Z i k = 0) ∨ ∃ (j : Fin s) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ Z i = fun k => if k = j then σ else 0 := by
    intro i
    rcases hZ.row_spec i with h0 | ⟨j, σ, hσ, hrow⟩
    · exact Or.inl h0
    · exact Or.inr ⟨j, σ, hσ, funext hrow⟩
  -- Let t be the largest ≤ N such that rows 0, ..., t-1 are nonzero and use pairwise distinct variables.
  let goodPrefix : ℕ → Prop := fun m =>
    ∃ hm : m ≤ N,
      (∀ (i : ℕ) (hi : i < m), ∃ j : Fin s, Z ⟨i, Nat.lt_of_lt_of_le hi hm⟩ j ≠ 0) ∧
      (∀ (i1 i2 : ℕ) (h1 : i1 < m) (h2 : i2 < m) (j : Fin s),
        Z ⟨i1, Nat.lt_of_lt_of_le h1 hm⟩ j ≠ 0 → Z ⟨i2, Nat.lt_of_lt_of_le h2 hm⟩ j ≠ 0 → i1 = i2)
  have hgp1 : goodPrefix 1 := by
    refine ⟨hN, fun i hi => ?_, fun i1 i2 h1 h2 _ _ _ => by omega⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact hZ0_ne0
  have hgp_le_s : ∀ m, goodPrefix m → m ≤ s := by
    intro m ⟨hmN, hnz, hinj⟩
    have hch : ∀ r : Fin m, ∃ j : Fin s, Z ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmN⟩ j ≠ 0 := fun r => hnz r.val r.isLt
    choose φ hφ using hch
    have hφ_inj : Function.Injective φ := by
      intro r1 r2 heq
      have h2 := hφ r2
      rw [← heq] at h2
      exact Fin.ext (hinj r1.val r2.val r1.isLt r2.isLt (φ r1) (hφ r1) h2)
    have := Fintype.card_le_of_injective φ hφ_inj
    simpa using this
  -- Take the maximal t ≤ N satisfying goodPrefix t!
  let validT : Finset ℕ := (Finset.range (N + 1)).filter goodPrefix
  have hvalidT_ne : validT.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgp1⟩⟩
  let t := validT.max' hvalidT_ne
  have ht_gp : goodPrefix t := (Finset.mem_filter.mp (Finset.max'_mem validT hvalidT_ne)).2
  have ht_pos : 0 < t := by
    have h1le : 1 ≤ t := Finset.le_max' validT 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgp1⟩)
    omega
  have ht_le_N : t ≤ N := ht_gp.1
  have ht_le_s : t ≤ s := hgp_le_s t ht_gp
  -- Extract the first t variables varOf : Fin t → Fin s and signs sigOf : Fin t → ℝ.
  have hex_vs : ∀ r : Fin t, ∃ (j : Fin s) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      Z ⟨r.val, by omega⟩ = fun k => if k = j then σ else 0 := by
    intro r
    rcases hrow_var ⟨r.val, by omega⟩ with h0 | ⟨j, σ, hσ, hrow⟩
    · rcases ht_gp.2.1 r.val r.isLt with ⟨j, hj⟩
      exact absurd (h0 j) hj
    · exact ⟨j, σ, hσ, hrow⟩
  choose varOf sigOf hsig_pm hZ_prefix using hex_vs
  have hvar_inj : Function.Injective varOf := by
    intro r1 r2 heq
    have h1 : Z ⟨r1.val, by omega⟩ (varOf r1) ≠ 0 := by
      rw [hZ_prefix r1]; simp; rcases hsig_pm r1 with h | h <;> rw [h] <;> norm_num
    have h2 : Z ⟨r2.val, by omega⟩ (varOf r1) ≠ 0 := by
      rw [heq, hZ_prefix r2]; simp; rcases hsig_pm r2 with h | h <;> rw [h] <;> norm_num
    exact Fin.ext (ht_gp.2.2 r1.val r2.val r1.isLt r2.isLt (varOf r1) h1 h2)
  let usedVars : Finset (Fin s) := Finset.univ.image varOf
  -- Show t = s! Because the row at index t lies in span(usedVars), so B preserves span(usedVars),
  -- hence ALL rows Z i (0 ≤ i < N) are supported on usedVars!
  have hrow_t_supp : ∀ j : Fin s, j ∉ usedVars → extRow (t : ℤ) j = 0 := by
    intro j hjnot
    by_cases htN : t = N
    · -- extRow N = Z (N - 1) = Z (t - 1), whose support is {varOf (t - 1)} ⊆ usedVars!
      have hge : (N : ℤ) ≤ (t : ℤ) := by omega
      have hnn : ¬ ((t : ℤ) < 0) := by omega
      simp only [extRow, extCoord, hnn, hge, ↓reduceDIte]
      have heq : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hZ_prefix ⟨t - 1, by omega⟩]
      have hne : j ≠ varOf ⟨t - 1, by omega⟩ := fun h => hjnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
      simp [hne]
    · -- t < N: by maximality of t, Z t either is 0 or uses a variable already in usedVars!
      have ht_lt : t < N := by omega
      have hnn : ¬ ((t : ℤ) < 0) := by omega
      have hlt : ¬ ((N : ℤ) ≤ (t : ℤ)) := by omega
      have heq : extRow (t : ℤ) j = Z ⟨t, ht_lt⟩ j := by
        simp only [extRow, extCoord, hnn, hlt, ↓reduceDIte]
        exact congrArg (fun idx => Z idx j) (Fin.ext (by dsimp))
      rw [heq]
      by_contra hne0
      -- If Z t j ≠ 0 with j ∉ usedVars, then goodPrefix (t + 1) holds, contradicting maximality!
      have hgp_succ : goodPrefix (t + 1) := by
        refine ⟨by omega, ?_, ?_⟩
        · intro i hi
          by_cases hit : i < t
          · exact ht_gp.2.1 i hit
          · have hit' : i = t := by omega
            subst hit'; exact ⟨j, hne0⟩
        · intro i1 i2 h1 h2 k hk1 hk2
          by_cases h1t : i1 < t <;> by_cases h2t : i2 < t
          · exact ht_gp.2.2 i1 i2 h1t h2t k hk1 hk2
          · have hi2 : i2 = t := by omega
            subst hi2
            -- Row t has at most one nonzero entry, which is j!
            rcases hrow_var ⟨t, ht_lt⟩ with h0 | ⟨j', σ, _, hrow⟩
            · exact absurd (h0 j) hne0
            · have hkj : k = j := by
                have h1' : Z ⟨t, ht_lt⟩ k ≠ 0 := hk2
                have h2' : Z ⟨t, ht_lt⟩ j ≠ 0 := hne0
                rw [hrow] at h1' h2'
                have h1'' : k = j' := by by_contra hc; simp [hc] at h1'
                have h2'' : j = j' := by by_contra hc; simp [hc] at h2'
                exact h1''.trans h2''.symm
              rw [hkj, hZ_prefix ⟨i1, h1t⟩] at hk1
              have hjeq : j = varOf ⟨i1, h1t⟩ := by by_contra hc; simp [hc] at hk1
              exact absurd (Finset.mem_image.mpr ⟨⟨i1, h1t⟩, Finset.mem_univ _, hjeq.symm⟩) hjnot
          · have hi1 : i1 = t := by omega
            subst hi1
            rcases hrow_var ⟨t, ht_lt⟩ with h0 | ⟨j', σ, _, hrow⟩
            · exact absurd (h0 j) hne0
            · have hkj : k = j := by
                have h1' : Z ⟨t, ht_lt⟩ k ≠ 0 := hk1
                have h2' : Z ⟨t, ht_lt⟩ j ≠ 0 := hne0
                rw [hrow] at h1' h2'
                have h1'' : k = j' := by by_contra hc; simp [hc] at h1'
                have h2'' : j = j' := by by_contra hc; simp [hc] at h2'
                exact h1''.trans h2''.symm
              rw [hkj, hZ_prefix ⟨i2, h2t⟩] at hk2
              have hjeq : j = varOf ⟨i2, h2t⟩ := by by_contra hc; simp [hc] at hk2
              exact absurd (Finset.mem_image.mpr ⟨⟨i2, h2t⟩, Finset.mem_univ _, hjeq.symm⟩) hjnot
          · omega
      have hmem : t + 1 ∈ validT := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgp_succ⟩
      have hle := Finset.le_max' validT (t + 1) hmem
      omega
  -- Hence B (varOf r) j = 0 for all r : Fin t and j ∉ usedVars!
  have hB_zero_out : ∀ (r : Fin t) (j : Fin s), j ∉ usedVars → B (varOf r) j = 0 := by
    intro r j hjnot
    have hstep := hrec ⟨r.val, by omega⟩ j
    have hsum : ∑ k : Fin s, Z ⟨r.val, by omega⟩ k * B k j = sigOf r * B (varOf r) j := by
      rw [hZ_prefix r, Finset.sum_eq_single (varOf r)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprev0 : extRow ((r.val : ℤ) - 1) j = 0 := by
      cases hr0 : r.val with
      | zero =>
          simp only [extRow, extCoord, Nat.cast_zero, zero_sub, show (-1 : ℤ) < 0 by omega, ↓reduceDIte]
          rw [hZ_prefix ⟨0, ht_pos⟩]
          have hne : j ≠ varOf ⟨0, ht_pos⟩ := fun h => hjnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
          simp [hne]
      | succ m =>
          have h1 : ¬ (((m + 1 : ℕ) : ℤ) - 1 < 0) := by omega
          have h2 : ¬ ((N : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1) := by omega
          simp only [extRow, extCoord, h1, h2, ↓reduceDIte]
          have hidx : (⟨(((m + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ : Fin N) = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, hZ_prefix ⟨m, by omega⟩]
          have hne : j ≠ varOf ⟨m, by omega⟩ := fun h => hjnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
          simp [hne]
    have hnext0 : extRow ((r.val : ℤ) + 1) j = 0 := by
      by_cases hrt : r.val + 1 < t
      · have h1 : ¬ ((r.val : ℤ) + 1 < 0) := by omega
        have h2 : ¬ ((N : ℤ) ≤ (r.val : ℤ) + 1) := by omega
        simp only [extRow, extCoord, h1, h2, ↓reduceDIte]
        have hidx : (⟨((r.val : ℤ) + 1).toNat, by omega⟩ : Fin N) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (by dsimp)
        rw [hidx, hZ_prefix ⟨r.val + 1, hrt⟩]
        have hne : j ≠ varOf ⟨r.val + 1, hrt⟩ := fun h => hjnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
        simp [hne]
      · have hrt' : (r.val : ℤ) + 1 = (t : ℤ) := by omega
        rw [hrt']
        exact hrow_t_supp j hjnot
    rw [hsum, hprev0, hnext0] at hstep
    have hsig_ne0 : sigOf r ≠ 0 := by rcases hsig_pm r with h | h <;> rw [h] <;> norm_num
    have hmul0 : sigOf r * B (varOf r) j = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hsig_ne0
  -- By strong induction on i, EVERY row Z i vanishes outside usedVars!
  have hall_out0 : ∀ (i : ℕ) (hi : i < N) (j : Fin s), j ∉ usedVars → Z ⟨i, hi⟩ j = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi j hjnot
      by_cases hit : i < t
      · rw [hZ_prefix ⟨i, hit⟩]
        have hne : j ≠ varOf ⟨i, hit⟩ := fun h => hjnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
        simp [hne]
      · -- i ≥ t ≥ 1, so i = m + 1 with m < i; use recurrence at m!
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        have hmN : m < N := by omega
        have hstep := hrec ⟨m, hmN⟩ j
        have hnext : extRow ((m : ℤ) + 1) j = Z ⟨m + 1, hi⟩ j := by
          have h1 : ¬ ((m : ℤ) + 1 < 0) := by omega
          have h2 : ¬ ((N : ℤ) ≤ (m : ℤ) + 1) := by omega
          simp only [extRow, extCoord, h1, h2, ↓reduceDIte]
          exact congrArg (fun idx => Z idx j) (Fin.ext (by dsimp))
        have hprev0 : extRow ((m : ℤ) - 1) j = 0 := by
          cases m with
          | zero =>
              simp only [extRow, extCoord, Nat.cast_zero, zero_sub, show (-1 : ℤ) < 0 by omega, ↓reduceDIte]
              exact ih 0 (by omega) hN j hjnot
          | succ r =>
              have h1 : ¬ (((r + 1 : ℕ) : ℤ) - 1 < 0) := by omega
              have h2 : ¬ ((N : ℤ) ≤ ((r + 1 : ℕ) : ℤ) - 1) := by omega
              simp only [extRow, extCoord, h1, h2, ↓reduceDIte]
              have hidx : (⟨(((r + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ : Fin N) = ⟨r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]
              exact ih r (by omega) (by omega) j hjnot
        have hsum0 : ∑ k : Fin s, Z ⟨m, hmN⟩ k * B k j = 0 := by
          apply Finset.sum_eq_zero; intro k _
          by_cases hk : k ∈ usedVars
          · rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
            rw [hB_zero_out r j hjnot, mul_zero]
          · rw [ih m (Nat.lt_succ_self m) hmN k hk, zero_mul]
        rw [hnext, hprev0, hsum0] at hstep
        linarith
  -- Therefore EVERY variable j : Fin s belongs to usedVars, so t = s!
  have hall_used : ∀ j : Fin s, j ∈ usedVars := by
    intro j
    by_contra hjnot
    rcases hZ.col_used j with ⟨i, hi⟩
    exact hi (hall_out0 i.val i.isLt j hjnot)
  have hts : t = s := by
    have hcard : usedVars.card = s := by
      have : usedVars = Finset.univ := Finset.eq_univ_iff_forall.mpr hall_used
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hcard2 : usedVars.card = t := by
      rw [Finset.card_image_of_injective _ hvar_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hs_le_N : s ≤ N := hts ▸ ht_le_N
  -- Build permutation π : Perm (Fin s) and signs ε : Fin s → ℝ!
  let varS : Fin s → Fin s := fun k => varOf ⟨k.val, by omega⟩
  have hvarS_inj : Function.Injective varS := by
    intro a b h
    dsimp only [varS] at h
    have hh := congrArg Fin.val (hvar_inj h)
    exact Fin.ext hh
  let π : Equiv.Perm (Fin s) := Equiv.ofBijective varS (Finite.injective_iff_bijective.mp hvarS_inj)
  let ε : Fin s → ℝ := fun k => sigOf ⟨k.val, by omega⟩
  have hε_pm : ∀ k : Fin s, ε k = 1 ∨ ε k = -1 := fun k => hsig_pm ⟨k.val, by omega⟩
  have hε_sq : ∀ k : Fin s, ε k * ε k = 1 := fun k => by rcases hε_pm k with h | h <;> rw [h] <;> norm_num
  let Z' : Fin N → Fin s → ℝ := fun i k => ε k * Z i (π k)
  let B' : Fin s → Fin s → ℝ := fun k j => ε k * B (π k) (π j) * ε j
  have hZ'_prefix : ∀ (i : Fin N) (hi : i.val < s), Z' i = stdRow ⟨i.val, hi⟩ := by
    intro i hi
    ext k
    simp only [Z', stdRow]
    have hrow := congrFun (hZ_prefix ⟨i.val, by omega⟩) (π k)
    have hZeq : Z i (π k) = if π k = varOf ⟨i.val, by omega⟩ then sigOf ⟨i.val, by omega⟩ else 0 := hrow
    rw [hZeq]
    by_cases hk : k = ⟨i.val, hi⟩
    · subst hk
      have heq_v : π ⟨i.val, hi⟩ = varOf ⟨i.val, by omega⟩ := rfl
      simp only [heq_v, ↓reduceIte]
      exact hε_sq ⟨i.val, hi⟩
    · have hne_v : π k ≠ varOf ⟨i.val, by omega⟩ := fun h => by
        apply hk; exact hvarS_inj h
      simp [hk, hne_v]
  have hZ'_B' : ∀ i j, 2 * Z' i j - pathLaplacian N (fun r => Z' r j) i = ∑ k : Fin s, Z' i k * B' k j := by
    intro i j
    have hLscale : pathLaplacian N (fun r => Z' r j) i = ε j * pathLaplacian N (fun r => Z r (π j)) i := by
      simp only [pathLaplacian, Z', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      split_ifs <;> ring
    rw [hLscale]
    have h1 := hB i (π j)
    have hLHS : 2 * Z' i j - ε j * pathLaplacian N (fun r => Z r (π j)) i =
        ε j * (2 * Z i (π j) - pathLaplacian N (fun r => Z r (π j)) i) := by simp [Z']; ring
    rw [hLHS, h1, Finset.mul_sum]
    rw [← Equiv.sum_comp π (fun k : Fin s => ε j * (Z i k * B k (π j)))]
    apply Finset.sum_congr rfl; intro k _
    simp only [Z', B']
    have hsq := hε_sq k
    calc ε j * (Z i (π k) * B (π k) (π j))
        = (ε k * ε k) * (ε j * (Z i (π k) * B (π k) (π j))) := by rw [hsq, one_mul]
      _ = ε k * Z i (π k) * (ε k * B (π k) (π j) * ε j) := by ring
  -- Z' is also a signed pattern!
  have hZ'_pat : IsSignedPattern N s Z' := by
    refine ⟨?_, ?_⟩
    · intro i
      rcases hZ.row_spec i with h0 | ⟨j, σ, hσ, hrow⟩
      · exact Or.inl (fun k => by simp [Z', h0])
      · refine Or.inr ⟨π.symm j, ε (π.symm j) * σ, ?_, fun k => ?_⟩
        · rcases hε_pm (π.symm j) with h1 | h1 <;> rcases hσ with h2 | h2 <;>
            simp [h1, h2]
        · simp only [Z', hrow (π k)]
          by_cases hk : k = π.symm j
          · subst hk; simp
          · have hne : π k ≠ j := fun h => hk (π.injective (by simpa using h))
            simp [hk, hne]
    · intro k
      refine ⟨⟨k.val, by omega⟩, ?_⟩
      rw [hZ'_prefix ⟨k.val, by omega⟩ k.isLt]
      simp [stdRow]
  -- Now prove the four-way turn condition for f := extCoord hN Z' s!
  let f : Fin s → ℝ := fun k => extCoord hN (fun r => Z' r k) (s : ℤ)
  have hf_row : (∀ k, f k = 0) ∨ ∃ (j : Fin s) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      f = fun k => if k = j then σ else 0 := by
    by_cases hsN : s = N
    · -- f = Z' (N - 1) = stdRow (s - 1)!
      refine Or.inr ⟨⟨s - 1, by omega⟩, 1, Or.inl rfl, funext fun k => ?_⟩
      simp only [f, extCoord, show ¬ ((s : ℤ) < 0) by omega, show (N : ℤ) ≤ (s : ℤ) by omega, ↓reduceDIte]
      have heq := congrFun (hZ'_prefix ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ (by omega)) k
      simpa [stdRow, hsN] using heq
    · have hsN_lt : s < N := by omega
      have hfeq : f = Z' ⟨s, hsN_lt⟩ := by
        ext k
        simp only [f, extCoord, show ¬ ((s : ℤ) < 0) by omega, show ¬ ((N : ℤ) ≤ (s : ℤ)) by omega, ↓reduceDIte]
        exact congrArg (fun idx => Z' idx k) (Fin.ext (by dsimp))
      rw [hfeq]
      rcases hZ'_pat.row_spec ⟨s, hsN_lt⟩ with h0 | ⟨j, σ, hσ, hrow⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, σ, hσ, funext hrow⟩
  -- Use symmetry W' B' = B'ᵀ W' to rule out all other values of f!
  have hsym := colSpace_B_symm Z' hZ'_pat B' hZ'_B'
  have hB'_formula : ∀ (r : Fin s) (j : Fin s),
      B' r j = extCoord hN (fun i => Z' i j) (r.val - 1 : ℤ) +
               extCoord hN (fun i => Z' i j) (r.val + 1 : ℤ) := by
    intro r j
    have h1 := two_sub_pathLaplacian_eq hN (fun i => Z' i j) ⟨r.val, by omega⟩
    have h2 := hZ'_B' ⟨r.val, by omega⟩ j
    have hsum : ∑ k : Fin s, Z' ⟨r.val, by omega⟩ k * B' k j = B' r j := by
      rw [hZ'_prefix ⟨r.val, by omega⟩ r.isLt]
      rw [Finset.sum_eq_single r]
      · simp [stdRow]
      · intro k _ hkr; simp [stdRow, hkr]
      · intro h; exact absurd (Finset.mem_univ r) h
    linarith
  have hturn : f = stdRow ⟨s - 1, by omega⟩ ∨ f = -stdRow ⟨s - 1, by omega⟩ ∨ f = 0 ∨
      ∃ hs2 : 2 ≤ s, f = stdRow ⟨s - 2, by omega⟩ := by
    rcases hf_row with hf0 | ⟨j, σ, hσ, hf_eq⟩
    · exact Or.inr (Or.inr (Or.inl (funext hf0)))
    · by_cases hj_last : j.val = s - 1
      · have hjEq : j = ⟨s - 1, by omega⟩ := Fin.ext hj_last
        rw [hjEq] at hf_eq
        rcases hσ with rfl | rfl
        · exact Or.inl hf_eq
        · refine Or.inr (Or.inl ?_)
          ext k; simp only [hf_eq, Pi.neg_apply, stdRow]; split_ifs <;> ring
      · -- j.val ≤ s - 2, so s ≥ 2!
        have hs2 : 2 ≤ s := by have := j.isLt; omega
        -- Compute B' (s - 1) j and B' j (s - 1)!
        let last : Fin s := ⟨s - 1, by omega⟩
        have hB_last_j : B' last j = (if j.val = s - 2 then 1 else 0) + σ := by
          rw [hB'_formula last j]
          have h1 : extCoord hN (fun i => Z' i j) ((last.val : ℤ) - 1) = if j.val = s - 2 then 1 else 0 := by
            have hnn : ¬ (((last.val : ℤ) - 1) < 0) := by dsimp [last]; omega
            have hlt : ¬ ((N : ℤ) ≤ (last.val : ℤ) - 1) := by dsimp [last]; omega
            simp only [extCoord, hnn, hlt, ↓reduceDIte]
            have hidx : (⟨((last.val : ℤ) - 1).toNat, by dsimp [last]; omega⟩ : Fin N) = ⟨s - 2, by omega⟩ :=
              Fin.ext (by dsimp [last]; omega)
            rw [hidx]
            have hrow := congrFun (hZ'_prefix ⟨s - 2, by omega⟩ (by dsimp; omega)) j
            simp only [stdRow] at hrow
            rw [hrow]
            by_cases hje : j.val = s - 2
            · have : j = ⟨s - 2, by omega⟩ := Fin.ext hje; simp [this, hje]
            · have : j ≠ ⟨s - 2, by omega⟩ := fun h => hje (congrArg Fin.val h); simp [this, hje]
          have h2 : extCoord hN (fun i => Z' i j) ((last.val : ℤ) + 1) = σ := by
            have hEq : (last.val : ℤ) + 1 = (s : ℤ) := by dsimp [last]; omega
            rw [hEq]
            have := congrFun hf_eq j
            simpa [f] using this
          rw [h1, h2]
        have hB_j_last : B' j last = if j.val = s - 2 then 1 else 0 := by
          rw [hB'_formula j last]
          have h1 : extCoord hN (fun i => Z' i last) ((j.val : ℤ) - 1) = 0 := by
            cases hj0 : j.val with
            | zero =>
                simp only [extCoord, Nat.cast_zero, zero_sub, show (-1 : ℤ) < 0 by omega, ↓reduceDIte]
                have hrow := congrFun (hZ'_prefix ⟨0, hN⟩ hs) last
                simp only [stdRow] at hrow; rw [hrow]
                have hne : last ≠ ⟨0, hs⟩ := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
                simp [hne]
            | succ m =>
                have hnn : ¬ (((m + 1 : ℕ) : ℤ) - 1 < 0) := by omega
                have hlt : ¬ ((N : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1) := by have := j.isLt; omega
                simp only [extCoord, hnn, hlt, ↓reduceDIte]
                have hidx : (⟨(((m + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ : Fin N) = ⟨m, by have := j.isLt; omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]
                have hrow := congrFun (hZ'_prefix ⟨m, by have := j.isLt; omega⟩ (by dsimp; have := j.isLt; omega)) last
                simp only [stdRow] at hrow; rw [hrow]
                have hne : last ≠ ⟨m, by have := j.isLt; omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp [last] at this; omega
                simp [hne]
          have h2 : extCoord hN (fun i => Z' i last) ((j.val : ℤ) + 1) = if j.val = s - 2 then 1 else 0 := by
            have hnn : ¬ ((j.val : ℤ) + 1 < 0) := by omega
            have hlt : ¬ ((N : ℤ) ≤ (j.val : ℤ) + 1) := by have := j.isLt; omega
            simp only [extCoord, hnn, hlt, ↓reduceDIte]
            have hidx : (⟨((j.val : ℤ) + 1).toNat, by have := j.isLt; omega⟩ : Fin N) = ⟨j.val + 1, by have := j.isLt; omega⟩ :=
              Fin.ext (by dsimp)
            rw [hidx]
            have hrow := congrFun (hZ'_prefix ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; have := j.isLt; omega)) last
            simp only [stdRow] at hrow; rw [hrow]
            by_cases hje : j.val = s - 2
            · have : last = ⟨j.val + 1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [last]; omega)
              simp [this, hje]
            · have : last ≠ ⟨j.val + 1, by have := j.isLt; omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp [last] at this; omega
              simp [this, hje]
          rw [h1, h2, zero_add]
        have hsym_eq := hsym.2 last j
        have hW_last_pos := hsym.1 last
        have hW_j_pos := hsym.1 j
        by_cases hje : j.val = s - 2
        · -- j = s - 2: if σ = -1 then B' last j = 0 while B' j last = 1, contradicting symmetry!
          rcases hσ with rfl | rfl
          · refine Or.inr (Or.inr (Or.inr ⟨hs2, ?_⟩))
            have hjEq : j = ⟨s - 2, by omega⟩ := Fin.ext hje
            rw [← hjEq]; exact hf_eq
          · simp only [hje, ↓reduceIte] at hB_last_j hB_j_last
            rw [hB_last_j, hB_j_last] at hsym_eq
            linarith
        · -- j.val ≤ s - 3: B' last j = σ ≠ 0 while B' j last = 0, contradicting symmetry!
          simp only [hje, ↓reduceIte] at hB_last_j hB_j_last
          rw [hB_last_j, hB_j_last] at hsym_eq
          rcases hσ with rfl | rfl <;> linarith
  exact ⟨π, ε, B', hε_pm, hs_le_N, hZ'_prefix, hZ'_B', hturn⟩


end RotaSeries.P11
