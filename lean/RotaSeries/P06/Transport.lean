module
public import RotaSeries.Common.Bipartite
public import RotaSeries.P06.Complete

/-!
# Integral transportation tables (paper 06)

A regular bipartite graph factors the ticket assignment into rounds.
In each round each symbol receives one of three colours, representing
membership in an intersection, in the union only, or in neither.
-/

@[expose] public section
open RotaSeries.Common
namespace RotaSeries.P06
variable {U C : Type*} [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C]

/-- Decompose a nonnegative integer transportation table into unit-row
tables with prescribed column sums. -/
theorem tickets {d : ℕ} (hd : 0 < d) (m : U → C → ℕ) (q : C → ℕ)
    (hrow : ∀ u, ∑ i, m u i = d)
    (hcol : ∀ i, ∑ u, m u i = q i * d) :
    ∃ z : Fin d → U → C → ℕ,
      (∀ t u, ∑ i, z t u i = 1) ∧
      (∀ t i, ∑ u, z t u i = q i) ∧
      (∀ u i, ∑ t, z t u i = m u i) := by
  classical
  let R := Σ i : C, Fin (q i)
  let E := Σ i : C, Σ u : U, Fin (m u i)
  have hsize (i : C) :
      Fintype.card (Σ u : U, Fin (m u i)) = Fintype.card (Fin (q i) × Fin d) := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hcol]
  let e : ∀ i, (Σ u : U, Fin (m u i)) ≃ Fin (q i) × Fin d :=
    fun i => Fintype.equivOfCardEq (hsize i)
  let G : FinBipartite U R E :=
    ⟨fun x => x.2.1, fun x => ⟨x.1, (e x.1 x.2).1⟩⟩
  have degreeL (u : U) : G.degL Finset.univ u = d := by
    simp only [FinBipartite.degL, Finset.card_filter, G]
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (hrow u)
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_sigma, Finset.sum_eq_single u]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  have degreeR (v : R) : G.degR Finset.univ v = d := by
    obtain ⟨i, b⟩ := v
    unfold FinBipartite.degR
    trans (Finset.univ : Finset (Fin d)).card
    · refine Finset.card_bij (fun x _ => (e x.1 x.2).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨i₁,y₁⟩ h₁ ⟨i₂,y₂⟩ h₂ hv
        have h₁' := (Finset.mem_filter.mp h₁).2
        have h₂' := (Finset.mem_filter.mp h₂).2
        have h₁i : i₁ = i := congrArg Sigma.fst h₁'
        have h₂i : i₂ = i := congrArg Sigma.fst h₂'
        subst i₁; subst i₂
        have ha : (e i y₁).1 = b := eq_of_heq (Sigma.mk.inj h₁').2
        have hb : (e i y₂).1 = b := eq_of_heq (Sigma.mk.inj h₂').2
        have hy : y₁ = y₂ := (e i).injective (Prod.ext (ha.trans hb.symm) hv)
        exact congrArg (Sigma.mk i) hy
      · intro j _
        exact ⟨⟨i,(e i).symm (b,j)⟩,by simp [G],by simp⟩
    · simp
  obtain ⟨col, hL, hR⟩ := G.regular_bipartite_factorization hd Finset.univ degreeL degreeR
  let z := fun (t : Fin d) (u : U) (i : C) =>
    ∑ x : E, if x.2.1 = u ∧ x.1 = i ∧ col x = t then (1 : ℕ) else 0
  refine ⟨z, ?_, ?_, ?_⟩
  · intro t u
    dsimp only [z]
    refine Eq.trans ?_ (hL u t)
    rw [Finset.sum_comm, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x.1]
    · simp [G]
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · intro t i
    dsimp only [z]
    have heq : q i =
        ∑ v : R, if v.1 = i then (Finset.univ.filter
          (fun x : E => G.right x = v ∧ col x = t)).card else 0 := by
      simp only [hR]
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [heq, Finset.sum_comm]
    have hs : ∀ v : R, (if v.1 = i then (Finset.univ.filter
          (fun x : E => G.right x = v ∧ col x = t)).card else 0) =
          ∑ x : E, if v.1 = i ∧ G.right x = v ∧ col x = t then (1 : ℕ) else 0 := by
      intro v; by_cases hv : v.1 = i <;> simp only [hv, ite_true, ite_false, true_and, false_and, Finset.card_filter, Finset.sum_const_zero]
    simp_rw [hs]
    conv => rhs; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x.2.1, Finset.sum_eq_single (G.right x)]
    · by_cases hxi : x.1 = i <;> simp [G,hxi]
    · intro v _ hv; simp [Ne.symm hv]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · intro u i
    dsimp only [z]
    rw [Finset.sum_comm]
    trans ∑ x : E, if x.2.1 = u ∧ x.1 = i then (1 : ℕ) else 0
    · refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_eq_single (col x)]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · simp
    · rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · rw [Fintype.sum_sigma, Finset.sum_eq_single u]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      · intro j _ hj; simp [hj]
      · simp
