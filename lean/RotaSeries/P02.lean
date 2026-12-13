module
public import RotaSeries.P02.Parallel

/-!
# Paper 02. Rota's basis conjecture for support close to the rank

The final theorems take the dense triangle decomposition result of
Barber–Kühn–Lo–Osthus–Taylor as an explicit argument. The reduction,
including all labelling and matching steps, is proved here. The two
principal lemmas of Sections 2 and 3 have no such argument.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset Tripartite
open scoped Classical
set_option maxHeartbeats 1500000
universe u

/-- Theorem 1.2 with the dependence on the external threshold exposed. -/
theorem frequency_at {N : ℕ} (external : EqualDense.{u} N)
    {β : Type u} [DecidableEq β] {n : ℕ}
    (hn : max 1000 (2*N) ≤ n)
    (M : Matroid β) [M.Finite] (hr : rank M = n)
    (B : Fin n → Finset β) (hb : ∀ i, M.IsBase (B i : Set β))
    (hf : 10000 * (low (classRows M B) (classesMet M B)).card ≤ n) :
    ArrayBases M B := by
  apply lift_array hr hb
  exact symbols_frequency external (by omega) (by omega) hr (projected_sub M B)
    (fun i => rep_base (hb i)) ((Nat.mul_le_mul_left _ (low_class_count hb)).trans hf)

/-- A row meets exactly n parallel classes. -/
lemma classes_per_row {β : Type u} [DecidableEq β] {n : ℕ}
    {M : Matroid β} [M.Finite] (hr : rank M = n)
    {B : Fin n → Finset β} (hb : ∀ i, M.IsBase (B i : Set β)) (i : Fin n) :
    (classRows M B i).card = n := by
  have hi : Set.InjOn (line M) (B i : Set β) := by
    intro x hx y hy he
    rcases (line_iff hb (i:=i) (j:=i) hx hy).mp he with hxy | hc
    · exact hxy
    · exact False.elim (hc.dep.not_indep ((hb i).indep.subset
        (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))))
  rw [classRows,card_image_of_injOn hi,card_eq_rank_of_isBase (hb i),hr]

/-- Theorem 1.2. At most n/10,000 parallel classes may
occur in fewer than 99 percent of the rows. -/
theorem thm_freq (bk : BKLOT.{0,0,u}) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {β : Type u} [DecidableEq β]
      (M : Matroid β) [M.Finite], rank M = n →
      ∀ B : Fin n → Finset β, (∀ i, M.IsBase (B i : Set β)) →
      10000 * (low (classRows M B) (classesMet M B)).card ≤ n →
      ArrayBases M B := by
  obtain ⟨N,hN⟩ := equal_dense_of_BKLOT bk
  exact ⟨max 1000 (2*N),fun _ hn {_} [_] M [_] hr B hb hf =>
    frequency_at hN hn M hr B hb hf⟩

/-- Theorem 1.1. The input is any n bases of a rank-n finite matroid
whose union meets at most (1 + 10⁻⁶)n parallel classes. Each output
row lists its original entries bijectively, and each column is a base.
The bound on n is independent of the matroid and the chosen rows. -/
theorem thm_main (bk : BKLOT.{0,0,u}) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {β : Type u} [DecidableEq β]
      (M : Matroid β) [M.Finite], rank M = n →
      ∀ B : Fin n → Finset β, (∀ i, M.IsBase (B i : Set β)) →
      1000000 * (classesMet M B).card ≤ 1000001 * n →
      ∃ x : Fin n → Fin n → β,
        (∀ i, univ.image (x i) = B i ∧ Function.Injective (x i)) ∧
        (∀ j, M.IsBase (↑(univ.image fun i => x i j)) ∧ Function.Injective (fun i => x i j)) := by
  obtain ⟨N,hN⟩ := equal_dense_of_BKLOT bk
  refine ⟨max 1000 (2*N),?_⟩
  intro n hn β _ M _ hr B hb hcard
  have hs : ∀ i, classRows M B i ⊆ classesMet M B :=
    fun i _ he => mem_biUnion.mpr ⟨i,mem_univ i,he⟩
  exact frequency_at hN hn M hr B hb
    (rare_bound (by omega) hs (classes_per_row hr hb) hcard)

end RotaSeries.P02
