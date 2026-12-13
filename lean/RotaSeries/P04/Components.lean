module
public import RotaSeries.P04.Glue

/-! Structural split presentations. Work on the union of the input
bases. The exceptional component may be empty. -/
@[expose] public section
namespace RotaSeries.P04
open Finset Matroid RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite] {m : ℕ} {E : Finset α}

/-- The component description in JS Proposition 15 and BKSYY Theorem 11.
Only the independent sets of full size are needed. -/
def SplitStructure (M : Matroid α) [M.Finite] : Prop :=
  ∃ D : Finset α, (D = ∅ ∨ D ∈ components M) ∧
    (∃ A : Cuts α (rk M D), ∀ T ⊆ D, T.card = rk M D →
      ((M ↾ (D : Set α)).IsBase (T : Set α) ↔ A.Good T)) ∧
    ∀ B ∈ components M, B ≠ D → ∀ T ⊆ B, T.card = rk M B →
      (M ↾ (B : Set α)).IsBase (T : Set α)

def ElementaryResult (α : Type*) [DecidableEq α] (m : ℕ) : Prop :=
  ∀ {r : ℕ} (_ : r ≤ m) {E : Finset α} {col : α → Fin m} (A : Cuts α r),
    (∀ i, (E.filter (fun x => col x = i)).card = r) →
    (∀ i, A.Good (E.filter (fun x => col x = i))) →
    (∃ C, Layout E col r C) → ∃ C, Layout E col r C ∧ ∀ j, A.Good (C j)

theorem assemble_split (solve : ElementaryResult α m) (hs : SplitStructure M)
    (he : M.E = (E : Set α)) (hr : rank M ≤ m) (col : α → Fin m)
    (hb : ∀ i, M.IsBase ((E.filter (fun x => col x = i) : Finset α) : Set α)) :
    ∃ C, Layout E col (rank M) C ∧ ∀ j, M.IsBase (C j : Set α) := by
  classical
  obtain ⟨D,hd,⟨A,ha⟩,hu⟩ := hs
  have ds : IsSeparator M D := hd.elim (fun h => by rw [h,coe_empty];exact isSeparator_empty _)
    (fun h => components_isSeparator h)
  have project (B : Finset α) (s : IsSeparator M B) (i : Fin m) :
      (M ↾ (B : Set α)).IsBase ((B.filter (fun x => col x = i) : Finset α) : Set α) := by
    have u := (s.isBase_iff (hb i).subset_ground).mp (hb i)
    have e : E.filter (fun x => col x = i) ∩ B = B.filter (fun x => col x = i) := by
      have sub : B ⊆ E := coe_subset.mp (by rw [← he];exact s.1)
      ext x; simp only [mem_inter,mem_filter]; grind
    simpa only [← coe_inter,e] using u.1
  have count (B : Finset α) (s : IsSeparator M B) (i) :
      (B.filter (fun x => col x = i)).card = rk M B := by
    rw [card_eq_rank_of_isBase (project B s i),rank_restrict]
  have b : rk M D ≤ m := le_trans (rk_le_rank _) hr
  obtain ⟨C,hc,g⟩ := solve b A (count _ ds)
    (fun i => (ha _ (filter_subset _ _) (count _ ds i)).mp (project D ds i))
    (initial_layout D col b (count _ ds))
  let K := (components M).erase D
  have sub : ∀ T ∈ K, T ∈ components M := fun T h => (mem_erase.mp h).2
  have dis : ∀ T ∈ K, Disjoint D T := by
    intro T ht
    rcases hd with e|d
    · simp [e]
    exact components_pairwiseDisjoint (M:=M) d (sub T ht) (mem_erase.mp ht).1.symm
  have eq : D ∪ K.biUnion id = E := by
    have u : (components M).biUnion id = E := coe_injective (components_biUnion_eq.trans he)
    rw [← u]
    rcases hd with e|d
    · have z : D ∉ components M := fun h => (components_nonempty h).ne_empty e
      simp only [K,erase_eq_of_notMem z,e,empty_union]
    have hx := congrArg (fun s : Finset (Finset α) => s.biUnion id) (insert_erase d)
    rw [biUnion_insert] at hx
    exact hx
  have sz : rk M D + ∑ T ∈ K, rk M T = rank M := by
    rw [← sum_rk_components]
    rcases hd with e|d
    · have z : D ∉ components M := fun h => (components_nonempty h).ne_empty e
      simp [K,erase_eq_of_notMem z,e]
    exact add_sum_erase (components M) (fun T => rk M T) d
  obtain ⟨F,hf,hf',hf''⟩ := glue_layers (D:=K) (k:=fun T => rk M T) hc (count _ ds)
    (fun T a U a' => components_pairwiseDisjoint (M:=M) (sub T a) (sub U a'))
    dis (fun T a => count T (components_isSeparator (sub T a))) (sz.le.trans hr)
  rw [eq,sz] at hf
  refine ⟨F,hf,?_⟩
  intro j
  apply (isBase_iff_forall_component (by rw [he];exact coe_subset.mpr (hf.inside j))).mpr
  intro T ht
  rw [← coe_inter]
  by_cases e : T = D
  · subst T
    rw [hf']
    exact (ha _ (hc.inside _) (hc.size _)).mpr (g _)
  exact hu T ht e _ inter_subset_right (hf'' T (mem_erase.mpr ⟨e,ht⟩) j)

end RotaSeries.P04
