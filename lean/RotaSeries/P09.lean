module

public import RotaSeries.Common.Multigraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

/-!
# Paper 09: Graphic Counterexamples to Chow's Rectangular Basis Conjecture up to Width `n - 2`

Formalization of `input/09/main.tex`:
- Section 2 (`four_vertex_tree_triangle_even`, `four_vertex_parity_obstruction`):
  The four-vertex parity obstruction.
- Section 3 (`liftedGraph`, `lifted_ordinary_decomp`, `lifted_colour_partition`,
  `lifted_no_rainbow_decomp`, `thm_chow`):
  Lifted multigraph for every `n ≥ 4` and `2 ≤ b ≤ n - 2`, ordinary decomposition into
  `b` spanning trees, `n` colour classes of forests of size `b`, contraction of `W`,
  and non-existence of any rainbow spanning-tree decomposition.
- Section 4 (`prop_two_exceptional_trees`, `prop_two_prescribed_columns`):
  At `b = n - 2`, a decomposition in which precisely two trees fail to be rainbow,
  and an extension to `n` spanning-tree colour classes with two prescribed edge-disjoint
  rainbow spanning trees that cannot be extended to a full rainbow decomposition.
-/

@[expose] public section

namespace RotaSeries.P09

open RotaSeries.Common FinMultigraph

/-! ## Section 1: The Four-Vertex Parity Obstruction -/

/-- Unordered endpoint equality on `Fin 4`. -/
def UnorderedEnds4 (u v a b : Fin 4) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- The three opposite-edge pairs on `{0, 1, 2, 3}`:
`A = {01, 23}`, `B = {02, 13}`, `C = {03, 12}`. -/
def IsGroupA4 (u v : Fin 4) : Prop :=
  UnorderedEnds4 u v 0 1 ∨ UnorderedEnds4 u v 2 3

def IsGroupB4 (u v : Fin 4) : Prop :=
  UnorderedEnds4 u v 0 2 ∨ UnorderedEnds4 u v 1 3

def IsGroupC4 (u v : Fin 4) : Prop :=
  UnorderedEnds4 u v 0 3 ∨ UnorderedEnds4 u v 1 2

/-- An edge lies in the outer triangle `{1, 2, 3}` iff neither endpoint is `0`. -/
def IsTriangle4 (u v : Fin 4) : Prop :=
  u ≠ 0 ∧ v ≠ 0

instance (u v : Fin 4) : Decidable (IsTriangle4 u v) :=
  inferInstanceAs (Decidable (u ≠ 0 ∧ v ≠ 0))

lemma not_groupA_and_B {u v : Fin 4} : IsGroupA4 u v → ¬ IsGroupB4 u v := by
  fin_cases u <;> fin_cases v <;> simp [IsGroupA4, IsGroupB4, UnorderedEnds4]

lemma not_groupA_and_C {u v : Fin 4} : IsGroupA4 u v → ¬ IsGroupC4 u v := by
  fin_cases u <;> fin_cases v <;> simp [IsGroupA4, IsGroupC4, UnorderedEnds4]

lemma not_groupB_and_C {u v : Fin 4} : IsGroupB4 u v → ¬ IsGroupC4 u v := by
  fin_cases u <;> fin_cases v <;> simp [IsGroupB4, IsGroupC4, UnorderedEnds4]

/-- Helper: if three edges in a forest `T` on `Fin 4` form a triangle on `{x, y, z}`,
contradiction. -/
private lemma not_isForest_triangle {E : Type*} [DecidableEq E]
    (G : FinMultigraph (Fin 4) E) {T : Finset E} (hF : G.IsForest T)
    {e1 e2 e3 : E} (h1 : e1 ∈ T) (h2 : e2 ∈ T) (h3 : e3 ∈ T)
    (hne12 : e1 ≠ e2) (hne13 : e1 ≠ e3)
    {x y z : Fin 4}
    (he1 : UnorderedEnds4 (G.src e1) (G.dst e1) x y)
    (he2 : UnorderedEnds4 (G.src e2) (G.dst e2) y z)
    (he3 : UnorderedEnds4 (G.src e3) (G.dst e3) z x) : False := by
  have h2' : e2 ∈ T.erase e1 := Finset.mem_erase.mpr ⟨hne12.symm, h2⟩
  have h3' : e3 ∈ T.erase e1 := Finset.mem_erase.mpr ⟨hne13.symm, h3⟩
  have hyz : G.Reachable (T.erase e1) y z := by
    rcases he2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Reachable.single G ⟨e2, h2', Or.inl ⟨hs, hd⟩⟩
    · exact Reachable.single G ⟨e2, h2', Or.inr ⟨hs, hd⟩⟩
  have hzx : G.Reachable (T.erase e1) z x := by
    rcases he3 with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Reachable.single G ⟨e3, h3', Or.inl ⟨hs, hd⟩⟩
    · exact Reachable.single G ⟨e3, h3', Or.inr ⟨hs, hd⟩⟩
  have hyx : G.Reachable (T.erase e1) y x := hyz.trans G hzx
  rcases he1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact hF e1 h1 (by rw [hs, hd]; exact hyx.symm G)
  · exact hF e1 h1 (by rw [hs, hd]; exact hyx)

/-- Any spanning tree on `Fin 4` taking one edge from each opposite-edge pair `A, B, C`
is a star and therefore uses an even number (`0` or `2`) of edges of the triangle `{1, 2, 3}`. -/
theorem four_vertex_tree_triangle_even {E : Type*} [DecidableEq E]
    (G : FinMultigraph (Fin 4) E) {T : Finset E} (hT : G.IsSpanningTree T)
    {eA eB eC : E} (hA : eA ∈ T) (hB : eB ∈ T) (hC : eC ∈ T)
    (hgA : IsGroupA4 (G.src eA) (G.dst eA))
    (hgB : IsGroupB4 (G.src eB) (G.dst eB))
    (hgC : IsGroupC4 (G.src eC) (G.dst eC)) :
    Even ((T.filter (fun e => IsTriangle4 (G.src e) (G.dst e))).card) := by
  have hAB : eA ≠ eB := fun h => not_groupA_and_B hgA (h ▸ hgB)
  have hAC : eA ≠ eC := fun h => not_groupA_and_C hgA (h ▸ hgC)
  have hBC : eB ≠ eC := fun h => not_groupB_and_C hgB (h ▸ hgC)
  have hTcard : T.card = 3 := by
    have := ((isSpanningTree_iff_isForest_card G T).mp hT).2
    simpa using this
  have hTeq : T = {eA, eB, eC} := by
    have hsub : ({eA, eB, eC} : Finset E) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({eA, eB, eC} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hBC]
      · simp [hAB, hAC]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hF : G.IsForest T := hT.2
  have htriA0 : UnorderedEnds4 (G.src eA) (G.dst eA) 0 1 → ¬ IsTriangle4 (G.src eA) (G.dst eA) := by
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) ⟨h3, h4⟩ <;> [exact h3 h1; exact h4 h2]
  have htriA1 : UnorderedEnds4 (G.src eA) (G.dst eA) 2 3 → IsTriangle4 (G.src eA) (G.dst eA) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [IsTriangle4, h1, h2]
  have htriB0 : UnorderedEnds4 (G.src eB) (G.dst eB) 0 2 → ¬ IsTriangle4 (G.src eB) (G.dst eB) := by
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) ⟨h3, h4⟩ <;> [exact h3 h1; exact h4 h2]
  have htriB1 : UnorderedEnds4 (G.src eB) (G.dst eB) 1 3 → IsTriangle4 (G.src eB) (G.dst eB) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [IsTriangle4, h1, h2]
  have htriC0 : UnorderedEnds4 (G.src eC) (G.dst eC) 0 3 → ¬ IsTriangle4 (G.src eC) (G.dst eC) := by
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) ⟨h3, h4⟩ <;> [exact h3 h1; exact h4 h2]
  have htriC1 : UnorderedEnds4 (G.src eC) (G.dst eC) 1 2 → IsTriangle4 (G.src eC) (G.dst eC) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [IsTriangle4, h1, h2]
  have symm4 : ∀ {u v a b : Fin 4}, UnorderedEnds4 u v a b → UnorderedEnds4 u v b a := by
    rintro u v a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  rcases hgA with hA01 | hA23 <;> rcases hgB with hB02 | hB13 <;> rcases hgC with hC03 | hC12
  · -- (01, 02, 03): 0 triangle edges
    have hfilt : T.filter (fun e => IsTriangle4 (G.src e) (G.dst e)) = ∅ := by
      rw [hTeq]; ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl)
      · exact htriA0 hA01
      · exact htriB0 hB02
      · exact htriC0 hC03
    rw [hfilt, Finset.card_empty]; exact ⟨0, rfl⟩
  · -- (01, 02, 12): triangle on {0, 1, 2}
    exact absurd (not_isForest_triangle G hF hA hC hB hAC hAB hA01 hC12 (symm4 hB02)) id
  · -- (01, 13, 03): triangle on {0, 1, 3}
    exact absurd (not_isForest_triangle G hF hA hB hC hAB hAC hA01 hB13 (symm4 hC03)) id
  · -- (01, 13, 12): 2 triangle edges {eB, eC}
    have hfilt : T.filter (fun e => IsTriangle4 (G.src e) (G.dst e)) = {eB, eC} := by
      rw [hTeq]; ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · exact absurd ht (htriA0 hA01)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), htriB1 hB13⟩
        · exact ⟨Or.inr (Or.inr rfl), htriC1 hC12⟩
    rw [hfilt, Finset.card_pair hBC]; exact ⟨1, rfl⟩
  · -- (23, 02, 03): triangle on {0, 2, 3}
    exact absurd (not_isForest_triangle G hF hB hA hC hAB.symm hBC hB02 hA23 (symm4 hC03)) id
  · -- (23, 02, 12): 2 triangle edges {eA, eC}
    have hfilt : T.filter (fun e => IsTriangle4 (G.src e) (G.dst e)) = {eA, eC} := by
      rw [hTeq]; ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · exact Or.inl rfl
        · exact absurd ht (htriB0 hB02)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, htriA1 hA23⟩
        · exact ⟨Or.inr (Or.inr rfl), htriC1 hC12⟩
    rw [hfilt, Finset.card_pair hAC]; exact ⟨1, rfl⟩
  · -- (23, 13, 03): 2 triangle edges {eA, eB}
    have hfilt : T.filter (fun e => IsTriangle4 (G.src e) (G.dst e)) = {eA, eB} := by
      rw [hTeq]; ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd ht (htriC0 hC03)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, htriA1 hA23⟩
        · exact ⟨Or.inr (Or.inl rfl), htriB1 hB13⟩
    rw [hfilt, Finset.card_pair hAB]; exact ⟨1, rfl⟩
  · -- (23, 13, 12): triangle on {1, 2, 3}
    exact absurd (not_isForest_triangle G hF hC hA hB hAC.symm hBC.symm hC12 hA23 (symm4 hB13)) id

/-- Four-vertex parity obstruction: if a multigraph on `Fin 4` has exactly `3` edges in
the triangle `{1, 2, 3}`, it admits no partition into `b` spanning trees each containing
one edge from each of `A`, `B`, `C`. -/
theorem four_vertex_parity_obstruction {E : Type*} [Fintype E] [DecidableEq E] {b : ℕ}
    (G : FinMultigraph (Fin 4) E)
    (htri3 : (Finset.univ.filter (fun e => IsTriangle4 (G.src e) (G.dst e))).card = 3)
    (T : Fin b → Finset E)
    (hpart : ∀ e : E, ∃! t : Fin b, e ∈ T t)
    (htree : ∀ t : Fin b, G.IsSpanningTree (T t))
    (hABC : ∀ t : Fin b,
      (∃ eA ∈ T t, IsGroupA4 (G.src eA) (G.dst eA)) ∧
      (∃ eB ∈ T t, IsGroupB4 (G.src eB) (G.dst eB)) ∧
      (∃ eC ∈ T t, IsGroupC4 (G.src eC) (G.dst eC))) :
    False := by
  have heven_each : ∀ t : Fin b,
      Even ((T t |>.filter (fun e => IsTriangle4 (G.src e) (G.dst e))).card) := by
    intro t
    rcases hABC t with ⟨⟨eA, hA, hgA⟩, ⟨eB, hB, hgB⟩, ⟨eC, hC, hgC⟩⟩
    exact four_vertex_tree_triangle_even G (htree t) hA hB hC hgA hgB hgC
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin b))
      (fun t => (T t).filter (fun e => IsTriangle4 (G.src e) (G.dst e))) := by
    intro t1 _ t2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    have hm1 := (Finset.mem_filter.mp h1).1
    have hm2 := (Finset.mem_filter.mp h2).1
    rcases hpart e with ⟨t0, _, huniq⟩
    exact hne ((huniq t1 hm1).trans (huniq t2 hm2).symm)
  have hbi : Finset.univ.biUnion (fun t : Fin b =>
      (T t).filter (fun e => IsTriangle4 (G.src e) (G.dst e))) =
      Finset.univ.filter (fun e => IsTriangle4 (G.src e) (G.dst e)) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, _, htri⟩; exact htri
    · intro htri
      rcases hpart e with ⟨t, ht, _⟩
      exact ⟨t, ht, htri⟩
  have hsum : (∑ t : Fin b, ((T t).filter (fun e => IsTriangle4 (G.src e) (G.dst e))).card) = 3 := by
    rw [← Finset.card_biUnion hdisj, hbi, htri3]
  have heven_sum : Even (∑ t : Fin b, ((T t).filter (fun e => IsTriangle4 (G.src e) (G.dst e))).card) := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin b)) ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha]
      exact (heven_each a).add ih
  rw [hsum] at heven_sum
  rcases heven_sum with ⟨k, hk⟩
  omega

/-! ## Section 2: The Lifted Multigraph Construction (`n ≥ 4`, `2 ≤ b ≤ n - 2`) -/

/-- Edge type of the lifted multigraph for parameters `n, b`:
- `spokeA k`, `triA`: Group `A` (`b` edges)
- `spokeB k`, `triB`: Group `B` (`b` edges)
- `spokeC k`, `triC`: Group `C` (`b` edges)
- `internal copy ty`: `b` copies of the `n - 3` edges of a spanning star on `W`. -/
inductive LiftedEdge (n b : ℕ) where
  | spokeA : Fin (b - 1) → LiftedEdge n b
  | triA : LiftedEdge n b
  | spokeB : Fin (b - 1) → LiftedEdge n b
  | triB : LiftedEdge n b
  | spokeC : Fin (b - 1) → LiftedEdge n b
  | triC : LiftedEdge n b
  | internal : Fin b → Fin (n - 3) → LiftedEdge n b
  deriving DecidableEq

/-- Explicit equivalence establishing `Fintype (LiftedEdge n b)`. -/
def liftedEdgeEquiv (n b : ℕ) :
    LiftedEdge n b ≃
      (Fin (b - 1) ⊕ Unit) ⊕ (Fin (b - 1) ⊕ Unit) ⊕ (Fin (b - 1) ⊕ Unit) ⊕
      (Fin b × Fin (n - 3)) where
  toFun
    | .spokeA k => Sum.inl (Sum.inl k)
    | .triA => Sum.inl (Sum.inr ())
    | .spokeB k => Sum.inr (Sum.inl (Sum.inl k))
    | .triB => Sum.inr (Sum.inl (Sum.inr ()))
    | .spokeC k => Sum.inr (Sum.inr (Sum.inl (Sum.inl k)))
    | .triC => Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))
    | .internal c t => Sum.inr (Sum.inr (Sum.inr (c, t)))
  invFun
    | Sum.inl (Sum.inl k) => .spokeA k
    | Sum.inl (Sum.inr ()) => .triA
    | Sum.inr (Sum.inl (Sum.inl k)) => .spokeB k
    | Sum.inr (Sum.inl (Sum.inr ())) => .triB
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl k))) => .spokeC k
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))) => .triC
    | Sum.inr (Sum.inr (Sum.inr (c, t))) => .internal c t
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with (k | ⟨⟩) | (k | ⟨⟩) | (k | ⟨⟩) | ⟨c, t⟩ <;> rfl

instance (n b : ℕ) : Fintype (LiftedEdge n b) :=
  Fintype.ofEquiv _ (liftedEdgeEquiv n b).symm

/-- Predicate identifying the internal edges (those with both endpoints in `W = {3, ..., n}`). -/
def isInternal {n b : ℕ} : LiftedEdge n b → Bool
  | .internal _ _ => true
  | _ => false

/-- The tight vertex subset `W = {v : Fin (n + 1) | 3 ≤ v.val}` of size `n - 2`. -/
def tightW (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun v => 3 ≤ v.val)

lemma card_tightW {n : ℕ} (hn : 4 ≤ n) : (tightW n).card = n - 2 := by
  have hcomp : tightW n = Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (n + 1))) := by
    ext v
    simp only [tightW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (n + 1))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  rw [h3]; omega

/-- Source vertex of each edge in the lifted multigraph on `Fin (n + 1)`:
`0, 1, 2` are the outer triangle vertices (corresponding to `1, 2, 3` in the manuscript)
and `3, ..., n` form `W` (with `3` the center of the internal spanning star). -/
def liftedSrc {n b : ℕ} (hn : 4 ≤ n) (hb2 : b ≤ n - 2) : LiftedEdge n b → Fin (n + 1)
  | .spokeA k => ⟨3 + k.val, by omega⟩
  | .triA => ⟨1, by omega⟩
  | .spokeB k => ⟨3 + k.val, by omega⟩
  | .triB => ⟨0, by omega⟩
  | .spokeC k => ⟨3 + k.val, by omega⟩
  | .triC => ⟨0, by omega⟩
  | .internal _ _ => ⟨3, by omega⟩

/-- Destination vertex of each edge in the lifted multigraph on `Fin (n + 1)`. -/
def liftedDst {n b : ℕ} (hn : 4 ≤ n) : LiftedEdge n b → Fin (n + 1)
  | .spokeA _ => ⟨0, by omega⟩
  | .triA => ⟨2, by omega⟩
  | .spokeB _ => ⟨1, by omega⟩
  | .triB => ⟨2, by omega⟩
  | .spokeC _ => ⟨2, by omega⟩
  | .triC => ⟨1, by omega⟩
  | .internal _ ty => ⟨4 + ty.val, by omega⟩

/-- The lifted loopless multigraph on `Fin (n + 1)`. -/
def liftedGraph {n b : ℕ} (hn : 4 ≤ n) (hb2 : b ≤ n - 2) :
    FinMultigraph (Fin (n + 1)) (LiftedEdge n b) where
  src := liftedSrc hn hb2
  dst := liftedDst hn
  loopless e := by
    cases e <;> simp [liftedSrc, liftedDst, Fin.ext_iff] <;> omega

/-- Contraction map `q : Fin (n + 1) → Fin 4` collapsing `W = {3, ..., n}` to `0`
and mapping `{0, 1, 2}` to `{1, 2, 3}`. -/
def quotientMap (n : ℕ) (v : Fin (n + 1)) : Fin 4 :=
  if v.val = 0 then 1
  else if v.val = 1 then 2
  else if v.val = 2 then 3
  else 0

lemma quotientMap_surjective {n : ℕ} (hn : 4 ≤ n) : Function.Surjective (quotientMap n) := by
  intro y
  fin_cases y
  · exact ⟨⟨3, by omega⟩, by simp [quotientMap]⟩
  · exact ⟨⟨0, by omega⟩, by simp [quotientMap]⟩
  · exact ⟨⟨1, by omega⟩, by simp [quotientMap]⟩
  · exact ⟨⟨2, by omega⟩, by simp [quotientMap]⟩

lemma quotientMap_ne_iff {n b : ℕ} (hn : 4 ≤ n) (hb2 : b ≤ n - 2) (e : LiftedEdge n b) :
    quotientMap n ((liftedGraph hn hb2).src e) ≠ quotientMap n ((liftedGraph hn hb2).dst e) ↔
      isInternal e = false := by
  cases e with
  | spokeA k =>
    simp only [liftedGraph, liftedSrc, liftedDst, quotientMap, isInternal, iff_true]
    have h1 : 3 + k.val ≠ 1 := by omega
    have h2 : 3 + k.val ≠ 2 := by omega
    simp [h1, h2]
  | triA => simp [liftedGraph, liftedSrc, liftedDst, quotientMap, isInternal]
  | spokeB k =>
    simp only [liftedGraph, liftedSrc, liftedDst, quotientMap, isInternal, iff_true]
    have h1 : 3 + k.val ≠ 1 := by omega
    have h2 : 3 + k.val ≠ 2 := by omega
    simp [h1, h2]
  | triB => simp [liftedGraph, liftedSrc, liftedDst, quotientMap, isInternal]
  | spokeC k =>
    simp only [liftedGraph, liftedSrc, liftedDst, quotientMap, isInternal, iff_true]
    have h1 : 3 + k.val ≠ 1 := by omega
    have h2 : 3 + k.val ≠ 2 := by omega
    simp [h1, h2]
  | triC => simp [liftedGraph, liftedSrc, liftedDst, quotientMap, isInternal]
  | internal c ty =>
    simp only [liftedGraph, liftedSrc, liftedDst, quotientMap, isInternal, Bool.true_eq_false,
      iff_false, not_not]
    have h1 : 4 + ty.val ≠ 1 := by omega
    have h2 : 4 + ty.val ≠ 2 := by omega
    simp [h1, h2]

/-! ## Section 3: Ordinary Decomposition into `b` Spanning Trees -/

/-- Assignment of each edge to one of the `b` spanning trees in the ordinary decomposition:
- `t < b - 2`: star centered at `W` (spokes `t` of A, B, C + copy `t` of internal star)
- `t = b - 2`: `{triA (1-2), spokeA (b-2) (W-0), spokeB (b-2) (W-1)}` + copy `b - 2` of internal star
- `t = b - 1`: `{triB (0-2), triC (0-1), spokeC (b-2) (W-2)}` + copy `b - 1` of internal star. -/
def ordinaryTreeOf {n b : ℕ} (hb1 : 2 ≤ b) : LiftedEdge n b → Fin b
  | .spokeA k => ⟨k.val, by omega⟩
  | .triA => ⟨b - 2, by omega⟩
  | .spokeB k => ⟨k.val, by omega⟩
  | .triB => ⟨b - 1, by omega⟩
  | .spokeC k => if h : k.val < b - 2 then ⟨k.val, by omega⟩ else ⟨b - 1, by omega⟩
  | .triC => ⟨b - 1, by omega⟩
  | .internal copy _ => copy

def ordinaryTree {n b : ℕ} (hb1 : 2 ≤ b) (t : Fin b) : Finset (LiftedEdge n b) :=
  Finset.univ.filter (fun e => ordinaryTreeOf hb1 e = t)

/-- Helper: any set of internal edges containing one copy of every type `ty : Fin (n - 3)`
connects all vertices in `W` to `⟨3, _⟩`. -/
lemma reachable_tightW_of_all_types {n b : ℕ} (hn : 4 ≤ n) (hb2 : b ≤ n - 2)
    {S : Finset (LiftedEdge n b)}
    (hall : ∀ ty : Fin (n - 3), ∃ c : Fin b, LiftedEdge.internal c ty ∈ S)
    {v : Fin (n + 1)} (hv : 3 ≤ v.val) :
    (liftedGraph hn hb2).Reachable S ⟨3, by omega⟩ v := by
  by_cases hv3 : v.val = 3
  · have : v = ⟨3, by omega⟩ := Fin.ext hv3
    rw [this]; exact Reachable.refl _ _ _
  · let ty : Fin (n - 3) := ⟨v.val - 4, by omega⟩
    rcases hall ty with ⟨c, hc⟩
    have hmem := Reachable.of_mem (liftedGraph hn hb2) hc
    have hveq : (⟨4 + ty.val, by omega⟩ : Fin (n + 1)) = v := Fin.ext (by simp [ty]; omega)
    simpa [liftedGraph, liftedSrc, liftedDst, hveq] using hmem

lemma card_ordinaryTree {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (t : Fin b) :
    (ordinaryTree (n := n) hb1 t).card = n := by
  -- Express ordinaryTree t explicitly as disjoint union of internal edges (size n - 3) and 3 exterior edges
  let intSet : Finset (LiftedEdge n b) := Finset.univ.image (LiftedEdge.internal t)
  have hint_card : intSet.card = n - 3 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y h; injection h
  by_cases ht1 : t.val < b - 2
  · let k : Fin (b - 1) := ⟨t.val, by omega⟩
    have heq : ordinaryTree (n := n) hb1 t =
        insert (.spokeA k) (insert (.spokeB k) (insert (.spokeC k) intSet)) := by
      ext e
      simp only [ordinaryTree, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, intSet, Finset.mem_image]
      cases e with
      | spokeA j =>
        simp [ordinaryTreeOf, k, Fin.ext_iff]
      | triA =>
        simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
        omega
      | spokeB j =>
        simp [ordinaryTreeOf, k, Fin.ext_iff]
      | triB =>
        simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
        omega
      | spokeC j =>
        simp only [ordinaryTreeOf, reduceCtorEq, false_or, or_false, exists_false]
        split_ifs with hj
        · simp [k, Fin.ext_iff]
        · constructor
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; injection h with hjk; rw [hjk] at hj; exact absurd ht1 hj
      | triC =>
        simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
        omega
      | internal c ty =>
        simp only [ordinaryTreeOf, reduceCtorEq, false_or]
        constructor
        · rintro rfl; exact ⟨ty, rfl⟩
        · rintro ⟨ty', h⟩; injection h with hc _; exact hc.symm
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, hint_card]
    · omega
    · simp [intSet]
    · simp [intSet]
    · simp [intSet]
  · by_cases ht2 : t.val = b - 2
    · let k : Fin (b - 1) := ⟨b - 2, by omega⟩
      have heq : ordinaryTree (n := n) hb1 t =
          insert (.spokeA k) (insert .triA (insert (.spokeB k) intSet)) := by
        ext e
        simp only [ordinaryTree, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, intSet, Finset.mem_image]
        cases e with
        | spokeA j =>
          simp [ordinaryTreeOf, k, Fin.ext_iff, ht2]
        | triA =>
          simp [ordinaryTreeOf, Fin.ext_iff, ht2]
        | spokeB j =>
          simp [ordinaryTreeOf, k, Fin.ext_iff, ht2]
        | triB =>
          simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
          omega
        | spokeC j =>
          simp only [ordinaryTreeOf, reduceCtorEq, false_or, exists_false, iff_false]
          split_ifs with hj <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
        | triC =>
          simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
          omega
        | internal c ty =>
          simp only [ordinaryTreeOf, reduceCtorEq, false_or]
          constructor
          · rintro rfl; exact ⟨ty, rfl⟩
          · rintro ⟨ty', h⟩; injection h with hc _; exact hc.symm
      rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, hint_card]
      · omega
      · simp [intSet]
      · simp [intSet]
      · simp [intSet]
    · have ht3 : t.val = b - 1 := by omega
      let k : Fin (b - 1) := ⟨b - 2, by omega⟩
      have heq : ordinaryTree (n := n) hb1 t =
          insert .triB (insert (.spokeC k) (insert .triC intSet)) := by
        ext e
        simp only [ordinaryTree, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, intSet, Finset.mem_image]
        cases e with
        | spokeA j =>
          simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
          omega
        | triA =>
          simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
          omega
        | spokeB j =>
          simp only [ordinaryTreeOf, Fin.ext_iff, reduceCtorEq, false_or, exists_false, iff_false]
          omega
        | triB =>
          simp [ordinaryTreeOf, Fin.ext_iff, ht3]
        | spokeC j =>
          simp only [ordinaryTreeOf, reduceCtorEq, false_or, exists_false]
          split_ifs with hj
          · constructor
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
            · intro h; rcases h with h1 | h2
              · injection h1 with hjk; rw [hjk] at hj; simp [k] at hj
              · cases h2
          · simp only [Fin.ext_iff, ht3, true_iff]
            left; congr 1; apply Fin.ext; simp [k]; omega
        | triC =>
          simp [ordinaryTreeOf, Fin.ext_iff, ht3]
        | internal c ty =>
          simp only [ordinaryTreeOf, reduceCtorEq, false_or]
          constructor
          · rintro rfl; exact ⟨ty, rfl⟩
          · rintro ⟨ty', h⟩; injection h with hc _; exact hc.symm
      rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, hint_card]
      · omega
      · simp [intSet]
      · simp [intSet]
      · simp [intSet]

/-- Every part of `ordinaryTree` is a spanning tree of `liftedGraph hn hb2`. -/
theorem lifted_ordinary_decomp {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2)
    (t : Fin b) :
    (liftedGraph hn hb2).IsSpanningTree (ordinaryTree (n := n) hb1 t) := by
  rw [isSpanningTree_iff_isConnected_card]
  refine ⟨?_, by simpa using card_ordinaryTree hn hb1 t⟩
  set G := liftedGraph hn hb2
  set T := ordinaryTree (n := n) hb1 t
  have hW : ∀ v : Fin (n + 1), 3 ≤ v.val → G.Reachable T ⟨3, by omega⟩ v := by
    intro v hv
    apply reachable_tightW_of_all_types hn hb2 _ hv
    intro ty
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  -- Show every vertex is reachable from ⟨3, _⟩
  suffices hroot : ∀ v : Fin (n + 1), G.Reachable T ⟨3, by omega⟩ v by
    intro u v
    exact ((hroot u).symm G).trans G (hroot v)
  intro v
  by_cases hv3 : 3 ≤ v.val
  · exact hW v hv3
  · by_cases ht1 : t.val < b - 2
    · let k : Fin (b - 1) := ⟨t.val, by omega⟩
      have hA : LiftedEdge.spokeA k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩
      have hB : LiftedEdge.spokeB k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩
      have hC : LiftedEdge.spokeC k ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ordinaryTreeOf, k, ht1]⟩
      have h3k : G.Reachable T ⟨3, by omega⟩ ⟨3 + k.val, by have := k.isLt; omega⟩ := hW _ (by dsimp; omega)
      have hv012 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
      rcases hv012 with h0 | h1 | h2
      · have : v = ⟨0, by omega⟩ := Fin.ext h0
        rw [this]; exact h3k.trans G (Reachable.of_mem G hA)
      · have : v = ⟨1, by omega⟩ := Fin.ext h1
        rw [this]; exact h3k.trans G (Reachable.of_mem G hB)
      · have : v = ⟨2, by omega⟩ := Fin.ext h2
        rw [this]; exact h3k.trans G (Reachable.of_mem G hC)
    · by_cases ht2 : t.val = b - 2
      · let k : Fin (b - 1) := ⟨b - 2, by omega⟩
        have hA : LiftedEdge.spokeA k ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [ordinaryTreeOf, k, ht2])⟩
        have hB : LiftedEdge.spokeB k ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [ordinaryTreeOf, k, ht2])⟩
        have htriA : LiftedEdge.triA ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [ordinaryTreeOf, ht2])⟩
        have h3k : G.Reachable T ⟨3, by omega⟩ ⟨3 + k.val, by have := k.isLt; omega⟩ := hW _ (by dsimp; omega)
        have h31 : G.Reachable T ⟨3, by omega⟩ ⟨1, by omega⟩ := h3k.trans G (Reachable.of_mem G hB)
        have hv012 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
        rcases hv012 with h0 | h1 | h2
        · have : v = ⟨0, by omega⟩ := Fin.ext h0
          rw [this]; exact h3k.trans G (Reachable.of_mem G hA)
        · have : v = ⟨1, by omega⟩ := Fin.ext h1
          rw [this]; exact h31
        · have : v = ⟨2, by omega⟩ := Fin.ext h2
          rw [this]; exact h31.trans G (Reachable.of_mem G htriA)
      · have ht3 : t.val = b - 1 := by omega
        let k : Fin (b - 1) := ⟨b - 2, by omega⟩
        have hC : LiftedEdge.spokeC k ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ordinaryTreeOf, k, Fin.ext_iff, ht3]⟩
        have htriB : LiftedEdge.triB ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [ordinaryTreeOf, ht3])⟩
        have htriC : LiftedEdge.triC ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [ordinaryTreeOf, ht3])⟩
        have h3k : G.Reachable T ⟨3, by omega⟩ ⟨3 + k.val, by have := k.isLt; omega⟩ := hW _ (by dsimp; omega)
        have h32 : G.Reachable T ⟨3, by omega⟩ ⟨2, by omega⟩ := h3k.trans G (Reachable.of_mem G hC)
        have h30 : G.Reachable T ⟨3, by omega⟩ ⟨0, by omega⟩ :=
          h32.trans G ((Reachable.of_mem G htriB).symm G)
        have hv012 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
        rcases hv012 with h0 | h1 | h2
        · have : v = ⟨0, by omega⟩ := Fin.ext h0
          rw [this]; exact h30
        · have : v = ⟨1, by omega⟩ := Fin.ext h1
          rw [this]; exact h30.trans G (Reachable.of_mem G htriC)
        · have : v = ⟨2, by omega⟩ := Fin.ext h2
          rw [this]; exact h32

theorem lifted_isConnected {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2) :
    (liftedGraph hn hb2).IsConnected Finset.univ := by
  intro u v
  exact ((lifted_ordinary_decomp hn hb1 hb2 ⟨0, by omega⟩).1 u v).mono _ (Finset.subset_univ _)

/-! ## Section 4: The `n` Colour Classes (Forests of Size `b`) -/

/-- Linear index of an internal edge `(copy, ty)` in `[0, b * (n - 3))`. -/
def internalPos {n b : ℕ} (copy : Fin b) (ty : Fin (n - 3)) : ℕ :=
  copy.val * (n - 3) + ty.val

/-- Colour assignment `colourOf : LiftedEdge n b → Fin n`:
- `0`: Group A (`b` edges)
- `1`: Group C (`b` edges)
- `2 + i` (`0 ≤ i < b`): the `i`-th edge of Group B plus `b - 1` internal edges
- `2 + b + j` (`0 ≤ j < n - b - 2`): `b` internal edges. -/
def colourOf {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2) :
    LiftedEdge n b → Fin n
  | .spokeA _ => ⟨0, by omega⟩
  | .triA => ⟨0, by omega⟩
  | .spokeC _ => ⟨1, by omega⟩
  | .triC => ⟨1, by omega⟩
  | .spokeB k => ⟨2 + k.val, by omega⟩
  | .triB => ⟨2 + (b - 1), by omega⟩
  | .internal copy ty =>
      let p := internalPos copy ty
      if hp : p < b * (b - 1) then
        ⟨2 + p / (b - 1), by
          have : p / (b - 1) < b := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          omega⟩
      else
        ⟨2 + b + (p - b * (b - 1)) / b, by
          have hp_lt : p < b * (n - 3) := by
            have h1 : copy.val + 1 ≤ b := copy.isLt
            calc copy.val * (n - 3) + ty.val
                < copy.val * (n - 3) + (n - 3) := Nat.add_lt_add_left ty.isLt _
              _ = (copy.val + 1) * (n - 3) := by rw [Nat.succ_mul]
              _ ≤ b * (n - 3) := Nat.mul_le_mul_right _ h1
          have hsub : p - b * (b - 1) < b * (n - b - 2) := by
            have hmul : b * (b - 1) + b * (n - b - 2) = b * (n - 3) := by
              rw [← Nat.mul_add]; congr 1; omega
            omega
          have hdiv : (p - b * (b - 1)) / b < n - b - 2 := Nat.div_lt_of_lt_mul hsub
          omega⟩

def colourClass {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2) (c : Fin n) :
    Finset (LiftedEdge n b) :=
  Finset.univ.filter (fun e => colourOf hn hb1 hb2 e = c)

/-- Helper: an isolated vertex in `S` cannot reach any distinct vertex in `S`. -/
private lemma isolated_not_reachable {V E : Type*} (G : FinMultigraph V E) {S : Finset E} {u v : V}
    (hno : ∀ f ∈ S, G.src f ≠ u ∧ G.dst f ≠ u) (hne : u ≠ v) :
    ¬ G.Reachable S u v := by
  intro h
  suffices ∀ w, G.Reachable S u w → w = u by exact hne (this v h).symm
  intro w hw
  induction hw with
  | refl => rfl
  | @tail a b _ hab ih =>
    rw [ih] at hab
    rcases hab with ⟨f, hf, ⟨hs, _⟩ | ⟨_, hd⟩⟩
    · exact absurd hs (hno f hf).1
    · exact absurd hd (hno f hf).2

/-- Helper: any set of internal edges with pairwise distinct edge types `ty` is a forest. -/
lemma isForest_internal_distinct_types {n b : ℕ} (hn : 4 ≤ n) (hb2 : b ≤ n - 2)
    {S : Finset (LiftedEdge n b)}
    (hint : ∀ e ∈ S, isInternal e = true)
    (hdist : ∀ c1 c2 ty, LiftedEdge.internal c1 ty ∈ S → LiftedEdge.internal c2 ty ∈ S → c1 = c2) :
    (liftedGraph hn hb2).IsForest S := by
  intro e heS hreach
  cases e with
  | spokeA _ | triA | spokeB _ | triB | spokeC _ | triC =>
    have := hint _ heS; simp [isInternal] at this
  | internal c ty =>
    have hno_inc : ∀ f ∈ S.erase (.internal c ty),
        (liftedGraph hn hb2).src f ≠ (liftedGraph hn hb2).dst (.internal c ty) ∧
        (liftedGraph hn hb2).dst f ≠ (liftedGraph hn hb2).dst (.internal c ty) := by
      intro f hf
      rcases Finset.mem_erase.mp hf with ⟨hne, hfS⟩
      cases f with
      | spokeA _ | triA | spokeB _ | triB | spokeC _ | triC =>
        have := hint _ hfS; simp [isInternal] at this
      | internal c' ty' =>
        refine ⟨by simp [liftedGraph, liftedSrc, liftedDst, Fin.ext_iff]; omega, ?_⟩
        intro hd
        simp [liftedGraph, liftedDst, Fin.ext_iff] at hd
        have hty : ty' = ty := Fin.ext (by omega)
        subst hty
        have hc : c' = c := hdist c' c ty' hfS heS
        exact hne (by rw [hc])
    exact isolated_not_reachable (liftedGraph hn hb2) hno_inc
      ((liftedGraph hn hb2).loopless (.internal c ty)).symm (hreach.symm _)

/-- Helper: inserting an edge with at least one endpoint outside `W` into a forest of
internal edges yields a forest. -/
lemma isForest_insert_exterior_into_internal {n b : ℕ} (hn : 4 ≤ n) (hb2 : b ≤ n - 2)
    {S : Finset (LiftedEdge n b)} (hF : (liftedGraph hn hb2).IsForest S)
    (hint : ∀ e ∈ S, isInternal e = true)
    {e0 : LiftedEdge n b} (he0 : isInternal e0 = false) :
    (liftedGraph hn hb2).IsForest (insert e0 S) := by
  have hnotmem : e0 ∉ S := fun h => by rw [hint e0 h] at he0; exact Bool.noConfusion he0
  rw [isForest_insert_iff _ hnotmem]
  refine ⟨hF, ?_⟩
  intro hreach
  have hdst_lt : ((liftedGraph hn hb2).dst e0).val < 3 := by
    cases e0 <;> simp [liftedGraph, liftedDst, isInternal] at he0 ⊢
  have hno_inc : ∀ f ∈ S,
      (liftedGraph hn hb2).src f ≠ (liftedGraph hn hb2).dst e0 ∧
      (liftedGraph hn hb2).dst f ≠ (liftedGraph hn hb2).dst e0 := by
    intro f hf
    cases f with
    | spokeA _ | triA | spokeB _ | triB | spokeC _ | triC =>
      have := hint _ hf; simp [isInternal] at this
    | internal c ty =>
      refine ⟨?_, ?_⟩
      · intro h
        have hv : ((liftedGraph hn hb2).src (.internal c ty)).val = 3 := rfl
        rw [h] at hv; omega
      · intro h
        have hv : ((liftedGraph hn hb2).dst (.internal c ty)).val = 4 + ty.val := rfl
        rw [h] at hv; omega
  exact isolated_not_reachable (liftedGraph hn hb2) hno_inc
    ((liftedGraph hn hb2).loopless e0).symm (hreach.symm _)

/-- Helper: bijection between `[0, b * (n - 3))` and `Fin b × Fin (n - 3)` via `internalPos`. -/
lemma internalPos_lt {n b : ℕ} (copy : Fin b) (ty : Fin (n - 3)) :
    internalPos copy ty < b * (n - 3) := by
  have h1 : copy.val + 1 ≤ b := copy.isLt
  calc copy.val * (n - 3) + ty.val
      < copy.val * (n - 3) + (n - 3) := Nat.add_lt_add_left ty.isLt _
    _ = (copy.val + 1) * (n - 3) := by rw [Nat.succ_mul]
    _ ≤ b * (n - 3) := Nat.mul_le_mul_right _ h1

/-- Inverse of `internalPos`: given `p < b * (n - 3)` (with `n ≥ 4`), construct the
unique internal edge with `internalPos = p`. -/
def edgeOfPos {n b : ℕ} (hn : 4 ≤ n) (p : ℕ) (hp : p < b * (n - 3)) : LiftedEdge n b :=
  .internal ⟨p / (n - 3), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
            ⟨p % (n - 3), Nat.mod_lt p (by omega)⟩

def posOfEdge {n b : ℕ} : LiftedEdge n b → ℕ
  | .internal c ty => internalPos c ty
  | _ => 0

lemma posOfEdge_edgeOfPos {n b : ℕ} (hn : 4 ≤ n) (p : ℕ) (hp : p < b * (n - 3)) :
    posOfEdge (edgeOfPos (n := n) (b := b) hn p hp) = p := by
  simp only [edgeOfPos, posOfEdge, internalPos]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p (n - 3)

lemma edgeOfPos_internalPos {n b : ℕ} (hn : 4 ≤ n) (c : Fin b) (ty : Fin (n - 3)) :
    edgeOfPos hn (internalPos c ty) (internalPos_lt c ty) = .internal c ty := by
  unfold edgeOfPos internalPos
  have hpos : 0 < n - 3 := by omega
  congr 1
  · apply Fin.ext
    dsimp only
    rw [Nat.mul_comm c.val (n - 3), Nat.mul_add_div hpos, Nat.div_eq_of_lt ty.isLt, Nat.add_zero]
  · apply Fin.ext
    dsimp only
    rw [Nat.mul_comm c.val (n - 3), Nat.mul_add_mod, Nat.mod_eq_of_lt ty.isLt]

lemma colourOf_internal_ge_two {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2)
    (copy : Fin b) (ty : Fin (n - 3)) :
    2 ≤ (colourOf hn hb1 hb2 (.internal copy ty)).val := by
  simp only [colourOf]
  split_ifs
  · exact Nat.le_add_right 2 _
  · dsimp only; exact le_trans (Nat.le_add_right 2 b) (Nat.le_add_right _ _)

/-- Every colour class `colourClass c` is a forest of size `b`. -/
theorem lifted_colour_partition {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2)
    (c : Fin n) :
    (liftedGraph hn hb2).IsForest (colourClass hn hb1 hb2 c) ∧
    (colourClass hn hb1 hb2 c).card = b := by
  set G := liftedGraph hn hb2
  by_cases hc0 : c.val = 0
  · -- Colour 0 = Group A = {spokeA k} ∪ {triA}
    have hset : colourClass hn hb1 hb2 c =
        insert .triA (Finset.univ.image LiftedEdge.spokeA) := by
      ext e
      simp only [colourClass, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image]
      cases e with
      | spokeA k => simp [colourOf, Fin.ext_iff, hc0]
      | triA => simp [colourOf, Fin.ext_iff, hc0]
      | spokeB k => simp [colourOf, Fin.ext_iff, hc0]
      | triB => simp [colourOf, Fin.ext_iff, hc0]
      | spokeC k => simp [colourOf, Fin.ext_iff, hc0]
      | triC => simp [colourOf, Fin.ext_iff, hc0]
      | internal copy ty =>
        simp only [reduceCtorEq, false_or, exists_false, iff_false]
        intro h
        have hge := colourOf_internal_ge_two hn hb1 hb2 copy ty
        rw [h] at hge; omega
    have hcard : (colourClass hn hb1 hb2 c).card = b := by
      rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
      · simp; omega
      · intro x y h; injection h
    refine ⟨?_, hcard⟩
    rw [hset]
    intro e heS hreach
    rcases Finset.mem_insert.mp heS with rfl | hsp
    · have hno : ∀ f ∈ (insert LiftedEdge.triA (Finset.univ.image LiftedEdge.spokeA)).erase .triA,
          G.src f ≠ G.src .triA ∧ G.dst f ≠ G.src .triA := by
        intro f hf
        rcases Finset.mem_erase.mp hf with ⟨hne, hfS⟩
        rcases Finset.mem_insert.mp hfS with rfl | hfsp
        · exact absurd rfl hne
        · rcases Finset.mem_image.mp hfsp with ⟨k, _, rfl⟩
          exact ⟨by simp [G, liftedGraph, liftedSrc, Fin.ext_iff]; omega,
                 by simp [G, liftedGraph, liftedSrc, liftedDst, Fin.ext_iff]⟩
      exact isolated_not_reachable G hno (G.loopless .triA) hreach
    · rcases Finset.mem_image.mp hsp with ⟨k, _, rfl⟩
      have hno : ∀ f ∈ (insert LiftedEdge.triA (Finset.univ.image LiftedEdge.spokeA)).erase (.spokeA k),
          G.src f ≠ G.src (.spokeA k) ∧ G.dst f ≠ G.src (.spokeA k) := by
        intro f hf
        rcases Finset.mem_erase.mp hf with ⟨hne, hfS⟩
        rcases Finset.mem_insert.mp hfS with rfl | hfsp
        · exact ⟨by simp [G, liftedGraph, liftedSrc, Fin.ext_iff]; omega,
                 by simp [G, liftedGraph, liftedSrc, liftedDst, Fin.ext_iff]; omega⟩
        · rcases Finset.mem_image.mp hfsp with ⟨j, _, rfl⟩
          refine ⟨?_, by simp [G, liftedGraph, liftedSrc, liftedDst, Fin.ext_iff]; omega⟩
          intro h; simp [G, liftedGraph, liftedSrc, Fin.ext_iff] at h
          exact hne (congrArg LiftedEdge.spokeA (Fin.ext (by omega)))
      exact isolated_not_reachable G hno (G.loopless (.spokeA k)) hreach
  · by_cases hc1 : c.val = 1
    · -- Colour 1 = Group C = {spokeC k} ∪ {triC}
      have hset : colourClass hn hb1 hb2 c =
          insert .triC (Finset.univ.image LiftedEdge.spokeC) := by
        ext e
        simp only [colourClass, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image]
        cases e with
        | spokeA k => simp [colourOf, Fin.ext_iff, hc1]
        | triA => simp [colourOf, Fin.ext_iff, hc1]
        | spokeB k => simp [colourOf, Fin.ext_iff, hc1]; omega
        | triB => simp [colourOf, Fin.ext_iff, hc1]; omega
        | spokeC k => simp [colourOf, Fin.ext_iff, hc1]
        | triC => simp [colourOf, Fin.ext_iff, hc1]
        | internal copy ty =>
          simp only [reduceCtorEq, false_or, exists_false, iff_false]
          intro h
          have hge := colourOf_internal_ge_two hn hb1 hb2 copy ty
          rw [h] at hge; omega
      have hcard : (colourClass hn hb1 hb2 c).card = b := by
        rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
        · simp; omega
        · intro x y h; injection h
      refine ⟨?_, hcard⟩
      rw [hset]
      intro e heS hreach
      rcases Finset.mem_insert.mp heS with rfl | hsp
      · have hno : ∀ f ∈ (insert LiftedEdge.triC (Finset.univ.image LiftedEdge.spokeC)).erase .triC,
            G.src f ≠ G.src .triC ∧ G.dst f ≠ G.src .triC := by
          intro f hf
          rcases Finset.mem_erase.mp hf with ⟨hne, hfS⟩
          rcases Finset.mem_insert.mp hfS with rfl | hfsp
          · exact absurd rfl hne
          · rcases Finset.mem_image.mp hfsp with ⟨k, _, rfl⟩
            exact ⟨by simp [G, liftedGraph, liftedSrc, Fin.ext_iff],
                   by simp [G, liftedGraph, liftedSrc, liftedDst, Fin.ext_iff]⟩
        exact isolated_not_reachable G hno (G.loopless .triC) hreach
      · rcases Finset.mem_image.mp hsp with ⟨k, _, rfl⟩
        have hno : ∀ f ∈ (insert LiftedEdge.triC (Finset.univ.image LiftedEdge.spokeC)).erase (.spokeC k),
            G.src f ≠ G.src (.spokeC k) ∧ G.dst f ≠ G.src (.spokeC k) := by
          intro f hf
          rcases Finset.mem_erase.mp hf with ⟨hne, hfS⟩
          rcases Finset.mem_insert.mp hfS with rfl | hfsp
          · exact ⟨by simp [G, liftedGraph, liftedSrc, Fin.ext_iff]; omega,
                   by simp [G, liftedGraph, liftedSrc, liftedDst, Fin.ext_iff]; omega⟩
          · rcases Finset.mem_image.mp hfsp with ⟨j, _, rfl⟩
            refine ⟨?_, by simp [G, liftedGraph, liftedSrc, liftedDst, Fin.ext_iff]; omega⟩
            intro h; simp [G, liftedGraph, liftedSrc, Fin.ext_iff] at h
            exact hne (congrArg LiftedEdge.spokeC (Fin.ext (by omega)))
        exact isolated_not_reachable G hno (G.loopless (.spokeC k)) hreach
    · by_cases hcB : c.val < 2 + b
      · -- B-colour: i = c.val - 2 < b; 1 edge of B + (b - 1) internal edges
        let i := c.val - 2
        have hi : i < b := by omega
        let eB : LiftedEdge n b :=
          if hlt : i < b - 1 then .spokeB ⟨i, hlt⟩ else .triB
        have heB_ext : isInternal eB = false := by
          dsimp [eB]; split_ifs <;> rfl
        have hpos_lt : ∀ r : Fin (b - 1), i * (b - 1) + r.val < b * (n - 3) := by
          intro r
          have h1 : i * (b - 1) + r.val < b * (b - 1) := by
            calc i * (b - 1) + r.val < i * (b - 1) + (b - 1) := Nat.add_lt_add_left r.isLt _
              _ = (i + 1) * (b - 1) := by rw [Nat.succ_mul]
              _ ≤ b * (b - 1) := Nat.mul_le_mul_right _ hi
          have h2 : b * (b - 1) ≤ b * (n - 3) := Nat.mul_le_mul_left _ (by omega)
          omega
        let intSet : Finset (LiftedEdge n b) :=
          Finset.univ.image (fun r : Fin (b - 1) => edgeOfPos hn (i * (b - 1) + r.val) (hpos_lt r))
        have hint_mem : ∀ e, e ∈ intSet → isInternal e = true := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
          rfl
        have hset : colourClass hn hb1 hb2 c = insert eB intSet := by
          ext e
          simp only [colourClass, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, intSet, Finset.mem_image]
          cases e with
          | spokeA k =>
            have hne : LiftedEdge.spokeA k ≠ eB := by dsimp [eB]; split_ifs <;> simp
            simp only [colourOf, Fin.ext_iff, hne, false_or]
            constructor
            · intro h; omega
            · rintro ⟨r, hr⟩; cases hr
          | triA =>
            have hne : LiftedEdge.triA ≠ eB := by dsimp [eB]; split_ifs <;> simp
            simp only [colourOf, Fin.ext_iff, hne, false_or]
            constructor
            · intro h; omega
            · rintro ⟨r, hr⟩; cases hr
          | spokeC k =>
            have hne : LiftedEdge.spokeC k ≠ eB := by dsimp [eB]; split_ifs <;> simp
            simp only [colourOf, Fin.ext_iff, hne, false_or]
            constructor
            · intro h; omega
            · rintro ⟨r, hr⟩; cases hr
          | triC =>
            have hne : LiftedEdge.triC ≠ eB := by dsimp [eB]; split_ifs <;> simp
            simp only [colourOf, Fin.ext_iff, hne, false_or]
            constructor
            · intro h; omega
            · rintro ⟨r, hr⟩; cases hr
          | spokeB k =>
            simp only [colourOf, Fin.ext_iff]
            constructor
            · intro hk
              left
              dsimp [eB]
              have hklt : i < b - 1 := by omega
              simp only [hklt, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
            · rintro (h | ⟨r, hr⟩)
              · dsimp [eB] at h
                split_ifs at h with hlt
                injection h with hk; have := congrArg Fin.val hk; dsimp at this; omega
              · cases hr
          | triB =>
            simp only [colourOf, Fin.ext_iff]
            constructor
            · intro hk
              left
              dsimp [eB]
              have hnot : ¬ i < b - 1 := by omega
              simp only [hnot, ↓reduceDIte]
            · rintro (h | ⟨r, hr⟩)
              · dsimp [eB] at h
                split_ifs at h with hlt
                omega
              · cases hr
          | internal copy ty =>
            have hne : LiftedEdge.internal copy ty ≠ eB := by dsimp [eB]; split_ifs <;> simp
            simp only [hne, false_or]
            constructor
            · intro hcol
              have hp : internalPos copy ty < b * (b - 1) := by
                by_contra hge
                simp only [colourOf, hge, ↓reduceDIte, Fin.ext_iff] at hcol
                have hzero : 0 ≤ (internalPos copy ty - b * (b - 1)) / b := Nat.zero_le _
                omega
              simp only [colourOf, hp, ↓reduceDIte, Fin.ext_iff] at hcol
              have hdiv : internalPos copy ty / (b - 1) = i := by omega
              refine ⟨⟨internalPos copy ty % (b - 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
              have heq_p : i * (b - 1) + internalPos copy ty % (b - 1) = internalPos copy ty := by
                rw [← hdiv, Nat.mul_comm]; exact Nat.div_add_mod (internalPos copy ty) (b - 1)
              have h1 := edgeOfPos_internalPos hn copy ty
              convert h1 using 1
              simp only [edgeOfPos, heq_p]
            · rintro ⟨r, hr⟩
              have hp_eq : internalPos copy ty = i * (b - 1) + r.val := by
                have := congrArg posOfEdge hr
                rw [posOfEdge_edgeOfPos] at this
                exact this.symm
              have hp_lt : internalPos copy ty < b * (b - 1) := by
                rw [hp_eq]
                calc i * (b - 1) + r.val < i * (b - 1) + (b - 1) := Nat.add_lt_add_left r.isLt _
                  _ = (i + 1) * (b - 1) := by rw [Nat.succ_mul]
                  _ ≤ b * (b - 1) := Nat.mul_le_mul_right _ hi
              simp only [colourOf, hp_lt, ↓reduceDIte, Fin.ext_iff]
              rw [hp_eq, Nat.mul_comm i (b - 1), Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt r.isLt, Nat.add_zero]
              omega
        have hinj : Function.Injective
            (fun r : Fin (b - 1) => edgeOfPos hn (i * (b - 1) + r.val) (hpos_lt r)) := by
          intro r1 r2 h
          have hp := congrArg posOfEdge h
          rw [posOfEdge_edgeOfPos, posOfEdge_edgeOfPos] at hp
          exact Fin.ext (by omega)
        have hnotmem : eB ∉ intSet := by
          intro hm; have := hint_mem eB hm; rw [heB_ext] at this; exact Bool.noConfusion this
        have hcard : (colourClass hn hb1 hb2 c).card = b := by
          rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
            Finset.card_univ, Fintype.card_fin]
          omega
        refine ⟨?_, hcard⟩
        rw [hset]
        apply isForest_insert_exterior_into_internal hn hb2 _ hint_mem heB_ext
        apply isForest_internal_distinct_types hn hb2 hint_mem
        intro c1 c2 ty h1 h2
        rcases Finset.mem_image.mp h1 with ⟨r1, _, hr1⟩
        rcases Finset.mem_image.mp h2 with ⟨r2, _, hr2⟩
        have hp1 : internalPos c1 ty = i * (b - 1) + r1.val := by
          have := congrArg posOfEdge hr1; rw [posOfEdge_edgeOfPos] at this; exact this.symm
        have hp2 : internalPos c2 ty = i * (b - 1) + r2.val := by
          have := congrArg posOfEdge hr2; rw [posOfEdge_edgeOfPos] at this; exact this.symm
        unfold internalPos at hp1 hp2
        have hsub : c1.val = c2.val := by
          have hb_le : b - 1 ≤ n - 3 := by omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (c1.val + 1) * (n - 3) ≤ c2.val * (n - 3) := Nat.mul_le_mul_right _ hlt
            rw [Nat.succ_mul] at this
            omega
          · have : (c2.val + 1) * (n - 3) ≤ c1.val * (n - 3) := Nat.mul_le_mul_right _ hgt
            rw [Nat.succ_mul] at this
            omega
        exact Fin.ext hsub
      · -- Purely internal colour: j = c.val - (2 + b) < n - b - 2; b internal edges (note b ≤ n - 3!)
        let j := c.val - (2 + b)
        have hj : j < n - b - 2 := by omega
        have hb_le_r : b ≤ n - 3 := by omega
        have hpos_lt : ∀ r : Fin b, b * (b - 1) + j * b + r.val < b * (n - 3) := by
          intro r
          have h1 : j * b + r.val < (n - b - 2) * b := by
            calc j * b + r.val < j * b + b := Nat.add_lt_add_left r.isLt _
              _ = (j + 1) * b := by rw [Nat.succ_mul]
              _ ≤ (n - b - 2) * b := Nat.mul_le_mul_right _ hj
          have h2 : b * (b - 1) + (n - b - 2) * b = b * (n - 3) := by
            rw [Nat.mul_comm (n - b - 2) b, ← Nat.mul_add]; congr 1; omega
          omega
        let intSet : Finset (LiftedEdge n b) :=
          Finset.univ.image (fun r : Fin b => edgeOfPos hn (b * (b - 1) + j * b + r.val) (hpos_lt r))
        have hint_mem : ∀ e, e ∈ intSet → isInternal e = true := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
          rfl
        have hset : colourClass hn hb1 hb2 c = intSet := by
          ext e
          simp only [colourClass, Finset.mem_filter, Finset.mem_univ, true_and,
            intSet, Finset.mem_image]
          cases e with
          | spokeA k | triA | spokeB k | triB | spokeC k | triC =>
            simp only [colourOf, Fin.ext_iff]
            constructor
            · intro h; omega
            · rintro ⟨r, hr⟩; cases hr
          | internal copy ty =>
            constructor
            · intro hcol
              have hge : ¬ internalPos copy ty < b * (b - 1) := by
                intro hlt
                simp only [colourOf, hlt, ↓reduceDIte, Fin.ext_iff] at hcol
                have : internalPos copy ty / (b - 1) < b :=
                  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                omega
              simp only [colourOf, hge, ↓reduceDIte, Fin.ext_iff] at hcol
              have hdiv : (internalPos copy ty - b * (b - 1)) / b = j := by omega
              refine ⟨⟨(internalPos copy ty - b * (b - 1)) % b, Nat.mod_lt _ (by omega)⟩, ?_⟩
              have heq_p : b * (b - 1) + j * b + (internalPos copy ty - b * (b - 1)) % b =
                  internalPos copy ty := by
                have hdm := Nat.div_add_mod (internalPos copy ty - b * (b - 1)) b
                rw [hdiv, Nat.mul_comm] at hdm
                omega
              have h1 := edgeOfPos_internalPos hn copy ty
              convert h1 using 1
              simp only [edgeOfPos, heq_p]
            · rintro ⟨r, hr⟩
              have hp_eq : internalPos copy ty = b * (b - 1) + j * b + r.val := by
                have := congrArg posOfEdge hr; rw [posOfEdge_edgeOfPos] at this; exact this.symm
              have hge : ¬ internalPos copy ty < b * (b - 1) := by omega
              simp only [colourOf, hge, ↓reduceDIte, Fin.ext_iff]
              have hsub : internalPos copy ty - b * (b - 1) = j * b + r.val := by omega
              rw [hsub, Nat.mul_comm j b, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt r.isLt, Nat.add_zero]
              omega
        have hinj : Function.Injective
            (fun r : Fin b => edgeOfPos hn (b * (b - 1) + j * b + r.val) (hpos_lt r)) := by
          intro r1 r2 h
          have hp := congrArg posOfEdge h
          rw [posOfEdge_edgeOfPos, posOfEdge_edgeOfPos] at hp
          exact Fin.ext (by omega)
        have hcard : (colourClass hn hb1 hb2 c).card = b := by
          rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        refine ⟨?_, hcard⟩
        rw [hset]
        apply isForest_internal_distinct_types hn hb2 hint_mem
        intro c1 c2 ty h1 h2
        rcases Finset.mem_image.mp h1 with ⟨r1, _, hr1⟩
        rcases Finset.mem_image.mp h2 with ⟨r2, _, hr2⟩
        have hp1 : internalPos c1 ty = b * (b - 1) + j * b + r1.val := by
          have := congrArg posOfEdge hr1; rw [posOfEdge_edgeOfPos] at this; exact this.symm
        have hp2 : internalPos c2 ty = b * (b - 1) + j * b + r2.val := by
          have := congrArg posOfEdge hr2; rw [posOfEdge_edgeOfPos] at this; exact this.symm
        unfold internalPos at hp1 hp2
        have hsub : c1.val = c2.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (c1.val + 1) * (n - 3) ≤ c2.val * (n - 3) := Nat.mul_le_mul_right _ hlt
            rw [Nat.succ_mul] at this
            omega
          · have : (c2.val + 1) * (n - 3) ≤ c1.val * (n - 3) := Nat.mul_le_mul_right _ hgt
            rw [Nat.succ_mul] at this
            omega
        exact Fin.ext hsub

/-! ## Section 5: Contraction and Non-Existence of a Rainbow Decomposition (`thm:chow`) -/

/-- A subset of edges is rainbow with respect to `col : E → Fin n` if it contains
exactly one edge of every colour. -/
def IsRainbow {E : Type*} [DecidableEq E] {n : ℕ} (col : E → Fin n) (T : Finset E) : Prop :=
  ∀ c : Fin n, (T.filter (fun e => col e = c)).card = 1

instance {E : Type*} [DecidableEq E] {n : ℕ} (col : E → Fin n) (T : Finset E) :
    Decidable (IsRainbow col T) :=
  inferInstanceAs (Decidable (∀ c : Fin n, (T.filter (fun e => col e = c)).card = 1))

private lemma card_filter_true_add_false {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Bool) :
    (s.filter (fun x => p x = true)).card + (s.filter (fun x => p x = false)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; cases hp : p x <;> simp [hx]
  · rw [Finset.disjoint_left]; intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    rw [a] at b; exact Bool.noConfusion b

/-- No partition of the lifted multigraph into `b` spanning trees can be rainbow with
respect to `colourOf`. -/
theorem lifted_no_rainbow_decomp {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2)
    (T : Fin b → Finset (LiftedEdge n b))
    (hpart : ∀ e : LiftedEdge n b, ∃! t : Fin b, e ∈ T t)
    (htree : ∀ t : Fin b, (liftedGraph hn hb2).IsSpanningTree (T t))
    (hrainbow : ∀ t : Fin b, IsRainbow (colourOf hn hb1 hb2) (T t)) :
    False := by
  set G := liftedGraph hn hb2
  set col := colourOf hn hb1 hb2
  -- Step 1: Every tree T t has at most n - 3 internal edges
  have hint_le : ∀ t : Fin b, ((T t).filter (fun e => isInternal e = true)).card ≤ n - 3 := by
    intro t
    have hF : G.IsForest ((T t).filter (fun e => isInternal e = true)) :=
      (htree t).2.subset G (Finset.filter_subset _ _)
    have hWne : (tightW n).Nonempty := ⟨⟨3, by omega⟩, by simp [tightW]⟩
    have hsubW : ∀ e ∈ (T t).filter (fun e => isInternal e = true),
        G.src e ∈ tightW n ∧ G.dst e ∈ tightW n := by
      intro e he
      have hint := (Finset.mem_filter.mp he).2
      cases e with
      | internal c ty =>
        simp only [G, liftedGraph, liftedSrc, liftedDst, tightW, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      | spokeA _ | triA | spokeB _ | triB | spokeC _ | triC =>
        simp [isInternal] at hint
    have hle := isForest_inside_card_le G hWne hF hsubW
    rw [card_tightW hn] at hle
    omega
  -- Step 2: Total internal edges across all b trees is b * (n - 3)
  have hdisj_int : Set.PairwiseDisjoint (Finset.univ : Finset (Fin b))
      (fun t => (T t).filter (fun e => isInternal e = true)) := by
    intro t1 _ t2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    rcases hpart e with ⟨t0, _, huniq⟩
    exact hne ((huniq t1 (Finset.mem_filter.mp h1).1).trans (huniq t2 (Finset.mem_filter.mp h2).1).symm)
  have hbi_int : Finset.univ.biUnion (fun t : Fin b => (T t).filter (fun e => isInternal e = true)) =
      Finset.univ.filter (fun e : LiftedEdge n b => isInternal e = true) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, _, hi⟩; exact hi
    · intro hi; rcases hpart e with ⟨t, ht, _⟩; exact ⟨t, ht, hi⟩
  have htot_int : (Finset.univ.filter (fun e : LiftedEdge n b => isInternal e = true)).card =
      b * (n - 3) := by
    have heq : Finset.univ.filter (fun e : LiftedEdge n b => isInternal e = true) =
        Finset.univ.image (fun p : Fin b × Fin (n - 3) => LiftedEdge.internal p.1 p.2) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
      cases e <;> simp [isInternal]
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro p1 p2 h; injection h with h1 h2; exact Prod.ext h1 h2
  have hsum_int : (∑ t : Fin b, ((T t).filter (fun e => isInternal e = true)).card) = b * (n - 3) := by
    rw [← Finset.card_biUnion hdisj_int, hbi_int, htot_int]
  -- Hence every tree has EXACTLY n - 3 internal edges!
  have hint_eq : ∀ t : Fin b, ((T t).filter (fun e => isInternal e = true)).card = n - 3 := by
    intro t
    by_contra hne
    have hlt : ((T t).filter (fun e => isInternal e = true)).card < n - 3 :=
      Nat.lt_of_le_of_ne (hint_le t) hne
    have hsum_lt : (∑ s : Fin b, ((T s).filter (fun e => isInternal e = true)).card) <
        ∑ _s : Fin b, (n - 3) :=
      Finset.sum_lt_sum (fun s _ => hint_le s) ⟨t, Finset.mem_univ t, hlt⟩
    simp at hsum_lt
    omega
  -- Step 3: Project every tree T t along quotientMap n to a spanning tree on Fin 4
  let q := quotientMap n
  let G4 := G.contract q
  let T4 : Fin b → Finset {e : LiftedEdge n b // q (G.src e) ≠ q (G.dst e)} :=
    fun t => (T t).subtype (fun e => q (G.src e) ≠ q (G.dst e))
  have hpart4 : ∀ e : {e : LiftedEdge n b // q (G.src e) ≠ q (G.dst e)}, ∃! t : Fin b, e ∈ T4 t := by
    intro e
    rcases hpart e.1 with ⟨t, ht, huniq⟩
    exact ⟨t, Finset.mem_subtype.mpr ht, fun s hs => huniq s (Finset.mem_subtype.mp hs)⟩
  have htree4 : ∀ t : Fin b, G4.IsSpanningTree (T4 t) := by
    intro t
    rw [isSpanningTree_iff_isConnected_card]
    refine ⟨isConnected_contract G q (quotientMap_surjective hn) (htree t).1, ?_⟩
    rw [card_subtype_eq_card_filter]
    have hTcard : (T t).card = n := by
      have := ((isSpanningTree_iff_isForest_card G (T t)).mp (htree t)).2
      simpa using this
    have hfilt_eq : (T t).filter (fun e => q (G.src e) ≠ q (G.dst e)) =
        (T t).filter (fun e => isInternal e = false) := by
      ext e
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; exact quotientMap_ne_iff hn hb2 e
    rw [hfilt_eq]
    have hadd : ((T t).filter (fun e => isInternal e = true)).card +
        ((T t).filter (fun e => isInternal e = false)).card = (T t).card :=
      card_filter_true_add_false (T t) isInternal
    have := hint_eq t
    simp only [Fintype.card_fin]
    omega
  -- Step 4: Each T4 t has one edge of A, one of B, and one of C
  have hABC4 : ∀ t : Fin b,
      (∃ eA ∈ T4 t, IsGroupA4 (G4.src eA) (G4.dst eA)) ∧
      (∃ eB ∈ T4 t, IsGroupB4 (G4.src eB) (G4.dst eB)) ∧
      (∃ eC ∈ T4 t, IsGroupC4 (G4.src eC) (G4.dst eC)) := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · -- Colour 0 gives an edge of Group A
      have h1 := hrainbow t ⟨0, by omega⟩
      rcases Finset.card_eq_one.mp h1 with ⟨e, he⟩
      have hmem : e ∈ (T t).filter (fun x => col x = ⟨0, by omega⟩) := by rw [he]; simp
      rcases Finset.mem_filter.mp hmem with ⟨heT, heCol⟩
      cases e with
      | spokeA k =>
        have hne : q (G.src (.spokeA k)) ≠ q (G.dst (.spokeA k)) :=
          (quotientMap_ne_iff hn hb2 _).mpr rfl
        refine ⟨⟨.spokeA k, hne⟩, Finset.mem_subtype.mpr heT, Or.inl (Or.inl ?_)⟩
        have h1 : 3 + k.val ≠ 1 := by omega
        have h2 : 3 + k.val ≠ 2 := by omega
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, h1, h2]
      | triA =>
        have hne : q (G.src .triA) ≠ q (G.dst .triA) := (quotientMap_ne_iff hn hb2 _).mpr rfl
        refine ⟨⟨.triA, hne⟩, Finset.mem_subtype.mpr heT, Or.inr (Or.inl ?_)⟩
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap]
      | spokeB _ | triB | spokeC _ | triC =>
        simp [col, colourOf, Fin.ext_iff] at heCol
      | internal c ty =>
        have hge := colourOf_internal_ge_two hn hb1 hb2 c ty
        rw [show colourOf hn hb1 hb2 (.internal c ty) = ⟨0, by omega⟩ from heCol] at hge
        dsimp only at hge; omega
    · -- Among the b B-colours, at most b - 1 can supply internal edges to T t, so one supplies an exterior B-edge!
      have hB_ext : ∃ e ∈ T t, 2 ≤ (col e).val ∧ (col e).val < 2 + b ∧ isInternal e = false := by
        by_contra hno
        push Not at hno
        -- Then ALL b B-colours AND all n - b - 2 purely internal colours supply internal edges to T t!
        -- That would give at least b + (n - b - 2) = n - 2 internal edges in T t, contradicting hint_eq t = n - 3!
        let f : Fin (n - 2) → LiftedEdge n b := fun idx =>
          (Finset.card_eq_one.mp (hrainbow t ⟨2 + idx.val, by omega⟩)).choose
        have hf_spec : ∀ idx : Fin (n - 2),
            f idx ∈ T t ∧ col (f idx) = ⟨2 + idx.val, by omega⟩ := by
          intro idx
          have hspec := (Finset.card_eq_one.mp (hrainbow t ⟨2 + idx.val, by omega⟩)).choose_spec
          have hm : f idx ∈ (T t).filter (fun e => col e = ⟨2 + idx.val, by omega⟩) :=
            hspec.symm ▸ Finset.mem_singleton_self (f idx)
          exact Finset.mem_filter.mp hm
        have hf_int : ∀ idx : Fin (n - 2), isInternal (f idx) = true := by
          intro idx
          rcases hf_spec idx with ⟨hm, hcol⟩
          by_cases hlt : 2 + idx.val < 2 + b
          · have hnotf := hno (f idx) hm (by rw [hcol]; dsimp; omega) (by rw [hcol]; dsimp; exact hlt)
            cases hbool : isInternal (f idx)
            · exact absurd hbool hnotf
            · rfl
          · -- Purely internal colour has only internal edges
            cases hfe : f idx with
            | internal _ _ => rfl
            | spokeA _ | triA | spokeB _ | triB | spokeC _ | triC =>
              rw [hfe] at hcol
              simp only [col, colourOf, Fin.ext_iff] at hcol
              omega
        have hf_inj : Function.Injective f := by
          intro i1 i2 heq
          have h1 := (hf_spec i1).2
          have h2 := (hf_spec i2).2
          rw [heq] at h1
          have := congrArg Fin.val (h1.symm.trans h2)
          dsimp at this
          exact Fin.ext (by omega)
        have hsub : Finset.univ.image f ⊆ (T t).filter (fun e => isInternal e = true) := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨idx, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨(hf_spec idx).1, hf_int idx⟩
        have hcard_ge : n - 2 ≤ ((T t).filter (fun e => isInternal e = true)).card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at this
        have := hint_eq t
        omega
      rcases hB_ext with ⟨e, heT, hge2, hlt2b, hext⟩
      have hne : q (G.src e) ≠ q (G.dst e) := (quotientMap_ne_iff hn hb2 e).mpr hext
      refine ⟨⟨e, hne⟩, Finset.mem_subtype.mpr heT, ?_⟩
      cases e with
      | spokeB k =>
        left; left
        have h1 : 3 + k.val ≠ 1 := by omega
        have h2 : 3 + k.val ≠ 2 := by omega
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, h1, h2]
      | triB =>
        right; left
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap]
      | spokeA _ | triA | spokeC _ | triC =>
        simp [col, colourOf] at hge2
      | internal _ _ =>
        simp [isInternal] at hext
    · -- Colour 1 gives an edge of Group C
      have h1 := hrainbow t ⟨1, by omega⟩
      rcases Finset.card_eq_one.mp h1 with ⟨e, he⟩
      have hmem : e ∈ (T t).filter (fun x => col x = ⟨1, by omega⟩) := by rw [he]; simp
      rcases Finset.mem_filter.mp hmem with ⟨heT, heCol⟩
      cases e with
      | spokeC k =>
        have hne : q (G.src (.spokeC k)) ≠ q (G.dst (.spokeC k)) :=
          (quotientMap_ne_iff hn hb2 _).mpr rfl
        refine ⟨⟨.spokeC k, hne⟩, Finset.mem_subtype.mpr heT, Or.inl (Or.inl ?_)⟩
        have h1 : 3 + k.val ≠ 1 := by omega
        have h2 : 3 + k.val ≠ 2 := by omega
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, h1, h2]
      | triC =>
        have hne : q (G.src .triC) ≠ q (G.dst .triC) := (quotientMap_ne_iff hn hb2 _).mpr rfl
        refine ⟨⟨.triC, hne⟩, Finset.mem_subtype.mpr heT, Or.inr (Or.inl ?_)⟩
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap]
      | spokeA _ | triA =>
        simp [col, colourOf, Fin.ext_iff] at heCol
      | spokeB _ | triB =>
        simp [col, colourOf, Fin.ext_iff] at heCol; omega
      | internal c ty =>
        have hge := colourOf_internal_ge_two hn hb1 hb2 c ty
        rw [show colourOf hn hb1 hb2 (.internal c ty) = ⟨1, by omega⟩ from heCol] at hge
        dsimp only at hge; omega
  -- Step 5: Exactly 3 triangle edges in G4: triA, triB, triC!
  have htri3 : (Finset.univ.filter (fun e : {e : LiftedEdge n b // q (G.src e) ≠ q (G.dst e)} =>
      IsTriangle4 (G4.src e) (G4.dst e))).card = 3 := by
    let eA : {e : LiftedEdge n b // q (G.src e) ≠ q (G.dst e)} :=
      ⟨.triA, (quotientMap_ne_iff hn hb2 _).mpr rfl⟩
    let eB : {e : LiftedEdge n b // q (G.src e) ≠ q (G.dst e)} :=
      ⟨.triB, (quotientMap_ne_iff hn hb2 _).mpr rfl⟩
    let eC : {e : LiftedEdge n b // q (G.src e) ≠ q (G.dst e)} :=
      ⟨.triC, (quotientMap_ne_iff hn hb2 _).mpr rfl⟩
    have hset : Finset.univ.filter (fun e : {e : LiftedEdge n b // q (G.src e) ≠ q (G.dst e)} =>
        IsTriangle4 (G4.src e) (G4.dst e)) = {eA, eB, eC} := by
      ext ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, eA, eB, eC]
      cases e with
      | triA => simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, IsTriangle4]
      | triB => simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, IsTriangle4]
      | triC => simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, IsTriangle4]
      | spokeA k =>
        have h1 : 3 + k.val ≠ 1 := by omega
        have h2 : 3 + k.val ≠ 2 := by omega
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, IsTriangle4, h1, h2]
      | spokeB k =>
        have h1 : 3 + k.val ≠ 1 := by omega
        have h2 : 3 + k.val ≠ 2 := by omega
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, IsTriangle4, h1, h2]
      | spokeC k =>
        have h1 : 3 + k.val ≠ 1 := by omega
        have h2 : 3 + k.val ≠ 2 := by omega
        simp [G4, contract, G, liftedGraph, liftedSrc, liftedDst, q, quotientMap, IsTriangle4, h1, h2]
      | internal c ty =>
        have hfalse := (quotientMap_ne_iff hn hb2 _).mp he
        simp [isInternal] at hfalse
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [eB, eC]
    · simp [eA, eB, eC]
  exact four_vertex_parity_obstruction G4 htri3 T4 hpart4 htree4 hABC4

/-- **Theorem 1.1 (`thm:chow`) of Paper 09**:
For every `n ≥ 4` and `2 ≤ b ≤ n - 2`, there is a connected loopless multigraph on
`n + 1` vertices whose edges admit both:
1. a partition into `b` spanning trees, and
2. a partition into `n` forests of size `b` (colours),
such that no partition into `b` spanning trees is rainbow with respect to the second partition. -/
theorem thm_chow {n b : ℕ} (hn : 4 ≤ n) (hb1 : 2 ≤ b) (hb2 : b ≤ n - 2) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E)
      (G : FinMultigraph (Fin (n + 1)) E)
      (ordTree : Fin b → Finset E)
      (col : E → Fin n),
      G.IsConnected Finset.univ ∧
      (∀ e : E, ∃! t : Fin b, e ∈ ordTree t) ∧
      (∀ t : Fin b, G.IsSpanningTree (ordTree t)) ∧
      (∀ c : Fin n,
        G.IsForest (Finset.univ.filter (fun e => col e = c)) ∧
        (Finset.univ.filter (fun e => col e = c)).card = b) ∧
      (¬ ∃ (T : Fin b → Finset E),
        (∀ e : E, ∃! t : Fin b, e ∈ T t) ∧
        (∀ t : Fin b, G.IsSpanningTree (T t)) ∧
        (∀ t : Fin b, IsRainbow col (T t))) := by
  refine ⟨LiftedEdge n b, inferInstance, inferInstance, liftedGraph hn hb2,
    ordinaryTree hb1, colourOf hn hb1 hb2,
    lifted_isConnected hn hb1 hb2,
    ?_, lifted_ordinary_decomp hn hb1 hb2,
    lifted_colour_partition hn hb1 hb2, ?_⟩
  · intro e
    refine ⟨ordinaryTreeOf hb1 e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩, ?_⟩
    intro t ht
    exact (Finset.mem_filter.mp ht).2.symm
  · rintro ⟨T, hpart, htree, hrain⟩
    exact lifted_no_rainbow_decomp hn hb1 hb2 T hpart htree hrain

/-! ## Section 6: Width `b = n - 2` — Two Exceptional Trees and Two Prescribed Columns -/

/-- At `b = n - 2` (so `n - 3 = b - 1`), assign internal edge `(copy = i, ty)`
to tree `(i + ty + 1) mod b`, while keeping the same exterior edges per tree as
`ordinaryTreeOf`. -/
def nearRainbowTreeOf {n : ℕ} (hn : 4 ≤ n) : LiftedEdge n (n - 2) → Fin (n - 2)
  | .internal i ty => ⟨(i.val + ty.val + 1) % (n - 2), Nat.mod_lt _ (by omega)⟩
  | e => ordinaryTreeOf (by omega) e

def nearRainbowTree {n : ℕ} (hn : 4 ≤ n) (j : Fin (n - 2)) : Finset (LiftedEdge n (n - 2)) :=
  Finset.univ.filter (fun e => nearRainbowTreeOf hn e = j)

/-- Helper: when `b = n - 2`, colour `2 + i` (`i : Fin (n - 2)`) contains all internal
edges with `copy = i`. -/
lemma colourOf_internal_width_sub_two {n : ℕ} (hn : 4 ≤ n)
    (i : Fin (n - 2)) (ty : Fin (n - 3)) :
    colourOf hn (b := n - 2) (by omega) (le_refl _) (.internal i ty) = ⟨2 + i.val, by omega⟩ := by
  have hr : n - 2 - 1 = n - 3 := by omega
  have hp : internalPos i ty < (n - 2) * (n - 2 - 1) := by
    rw [hr]; exact internalPos_lt i ty
  simp only [colourOf, hp, ↓reduceDIte, Fin.ext_iff]
  unfold internalPos
  rw [hr, Nat.mul_comm i.val (n - 3), Nat.mul_add_div (by omega), Nat.div_eq_of_lt ty.isLt, Nat.add_zero]

/-- **Proposition 4.1 (Part 1) of Paper 09**:
At `b = n - 2` (`n ≥ 4`), the lifted multigraph admits a decomposition into `b = n - 2`
spanning trees in which **precisely two** trees fail to be rainbow (all `b - 2` star
trees are rainbow; the two path trees fail). -/
theorem prop_two_exceptional_trees {n : ℕ} (hn : 4 ≤ n) :
    let G := liftedGraph hn (b := n - 2) (le_refl _)
    let col := colourOf hn (b := n - 2) (by omega) (le_refl _)
    let T := nearRainbowTree hn
    (∀ e : LiftedEdge n (n - 2), ∃! j : Fin (n - 2), e ∈ T j) ∧
    (∀ j : Fin (n - 2), G.IsSpanningTree (T j)) ∧
    ((Finset.univ.filter (fun j : Fin (n - 2) => ¬ IsRainbow col (T j))).card = 2) := by
  set b := n - 2
  have hb1 : 2 ≤ b := by omega
  have hr : n - 3 = b - 1 := by omega
  set G := liftedGraph hn (b := b) (le_refl _)
  set col := colourOf hn (b := b) hb1 (le_refl _)
  set T := nearRainbowTree hn
  -- Helper: internal edges in T j are exactly {(i_of j ty, ty) | ty : Fin (n - 3)}
  let iOf (j : Fin b) (ty : Fin (n - 3)) : Fin b :=
    ⟨(j.val + b - (ty.val + 1)) % b, Nat.mod_lt _ (by omega)⟩
  have hiOf_spec : ∀ (j : Fin b) (ty : Fin (n - 3)),
      ((iOf j ty).val + ty.val + 1) % b = j.val := by
    intro j ty
    dsimp [iOf]
    have h1 : (j.val + b - (ty.val + 1)) + (ty.val + 1) = j.val + b := by omega
    rw [Nat.add_assoc, Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hiOf_uniq : ∀ (j i : Fin b) (ty : Fin (n - 3)),
      (i.val + ty.val + 1) % b = j.val → i = iOf j ty := by
    intro j i ty h
    apply Fin.ext
    dsimp [iOf]
    have hlt1 : i.val + ty.val + 1 < 2 * b := by omega
    by_cases hge : i.val + ty.val + 1 < b
    · rw [Nat.mod_eq_of_lt hge] at h
      have : j.val + b - (ty.val + 1) = i.val + b := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hmod : (i.val + ty.val + 1) % b = i.val + ty.val + 1 - b := by
        have := Nat.mod_eq_sub_mod (by omega : b ≤ i.val + ty.val + 1)
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h
      have : j.val + b - (ty.val + 1) = i.val := by omega
      rw [this, Nat.mod_eq_of_lt i.isLt]
  -- Also the inverse: for fixed j and i ≠ j, unique ty with (i + ty + 1) % b = j
  let tyOf (j i : Fin b) (hne : i ≠ j) : Fin (n - 3) :=
    ⟨(j.val + b - i.val - 1) % b, by
      have h1 : (j.val + b - i.val) % b ≠ 0 := by
        intro h0
        have hlt : j.val + b - i.val < 2 * b := by omega
        by_cases hle : i.val ≤ j.val
        · have : j.val + b - i.val = (j.val - i.val) + b := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
          exact hne (Fin.ext (by omega))
        · rw [Nat.mod_eq_of_lt (by omega)] at h0
          omega
      have hval : (j.val + b - i.val - 1) % b < b - 1 := by
        by_cases hle : i.val < j.val
        · have : j.val + b - i.val - 1 = (j.val - i.val - 1) + b := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hgt : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hle) (fun h => hne (Fin.ext h.symm))
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      omega⟩
  have htyOf_spec : ∀ (j i : Fin b) (hne : i ≠ j),
      (i.val + (tyOf j i hne).val + 1) % b = j.val := by
    intro j i hne
    dsimp [tyOf]
    by_cases hlt : i.val < j.val
    · have h1 : j.val + b - i.val - 1 = (j.val - i.val - 1) + b := by omega
      have hlt2 : j.val - i.val - 1 < b := by have := j.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have h2 : i.val + (j.val - i.val - 1) + 1 = j.val := by omega
      rw [h2, Nat.mod_eq_of_lt j.isLt]
    · have hgt : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
      have hlt2 : j.val + b - i.val - 1 < b := by have := j.isLt; omega
      rw [Nat.mod_eq_of_lt hlt2]
      have h2 : i.val + (j.val + b - i.val - 1) + 1 = j.val + b := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have htyOf_uniq : ∀ (j i : Fin b) (ty : Fin (n - 3)),
      (i.val + ty.val + 1) % b = j.val → i ≠ j ∧ ∀ hne : i ≠ j, ty = tyOf j i hne := by
    intro j i ty h
    have hne : i ≠ j := by
      intro heq; subst heq
      have hpos : 0 < ty.val + 1 := by omega
      have hlt : ty.val + 1 < b := by omega
      by_cases h1 : i.val + ty.val + 1 < b
      · rw [Nat.mod_eq_of_lt h1] at h; omega
      · have hmod : (i.val + ty.val + 1) % b = i.val + ty.val + 1 - b := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; omega
    refine ⟨hne, fun _ => ?_⟩
    apply Fin.ext
    dsimp [tyOf]
    by_cases hlt : i.val < j.val
    · have h1 : j.val + b - i.val - 1 = (j.val - i.val - 1) + b := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases h2 : i.val + ty.val + 1 < b
      · rw [Nat.mod_eq_of_lt h2] at h; omega
      · have hmod : (i.val + ty.val + 1) % b = i.val + ty.val + 1 - b := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; omega
    · have hgt : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases h2 : i.val + ty.val + 1 < b
      · rw [Nat.mod_eq_of_lt h2] at h; omega
      · have hmod : (i.val + ty.val + 1) % b = i.val + ty.val + 1 - b := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; omega
  refine ⟨?_, ?_, ?_⟩
  · -- Partition
    intro e
    refine ⟨nearRainbowTreeOf hn e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩, ?_⟩
    intro j hj; exact (Finset.mem_filter.mp hj).2.symm
  · -- Every T j is a spanning tree
    intro j
    rw [isSpanningTree_iff_isConnected_card]
    have hint_all : ∀ ty : Fin (n - 3), ∃ c : Fin b, LiftedEdge.internal c ty ∈ T j := by
      intro ty
      refine ⟨iOf j ty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact Fin.ext (hiOf_spec j ty)
    have hW : ∀ v : Fin (n + 1), 3 ≤ v.val → G.Reachable (T j) ⟨3, by omega⟩ v :=
      fun v hv => reachable_tightW_of_all_types hn (le_refl _) hint_all hv
    have hext_eq : ∀ e, isInternal e = false → (e ∈ T j ↔ e ∈ ordinaryTree hb1 j) := by
      intro e he
      simp only [T, nearRainbowTree, ordinaryTree, Finset.mem_filter, Finset.mem_univ, true_and]
      cases e <;> (try exact Iff.rfl)
      simp [isInternal] at he
    -- Connectedness follows identically to ordinaryTree (same exterior edges + full internal span of W!)
    have hconn : G.IsConnected (T j) := by
      suffices hroot : ∀ v : Fin (n + 1), G.Reachable (T j) ⟨3, by omega⟩ v by
        intro u v; exact ((hroot u).symm G).trans G (hroot v)
      intro v
      by_cases hv3 : 3 ≤ v.val
      · exact hW v hv3
      · by_cases hj1 : j.val < b - 2
        · let k : Fin (b - 1) := ⟨j.val, by omega⟩
          have hA : LiftedEdge.spokeA k ∈ T j :=
            (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩)
          have hB : LiftedEdge.spokeB k ∈ T j :=
            (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩)
          have hC : LiftedEdge.spokeC k ∈ T j :=
            (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [ordinaryTreeOf, k, hj1]⟩)
          have h3k := hW ⟨3 + k.val, by have := k.isLt; omega⟩ (by dsimp; omega)
          have hv012 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
          rcases hv012 with h0 | h1 | h2
          · have hv : v = ⟨0, by omega⟩ := Fin.ext h0; rw [hv]; exact h3k.trans G (Reachable.of_mem G hA)
          · have hv : v = ⟨1, by omega⟩ := Fin.ext h1; rw [hv]; exact h3k.trans G (Reachable.of_mem G hB)
          · have hv : v = ⟨2, by omega⟩ := Fin.ext h2; rw [hv]; exact h3k.trans G (Reachable.of_mem G hC)
        · by_cases hj2 : j.val = b - 2
          · let k : Fin (b - 1) := ⟨b - 2, by omega⟩
            have hA : LiftedEdge.spokeA k ∈ T j :=
              (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.ext (by simp [ordinaryTreeOf, k, hj2])⟩)
            have hB : LiftedEdge.spokeB k ∈ T j :=
              (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.ext (by simp [ordinaryTreeOf, k, hj2])⟩)
            have htriA : LiftedEdge.triA ∈ T j :=
              (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.ext (by simp [ordinaryTreeOf, hj2])⟩)
            have h3k := hW ⟨3 + k.val, by have := k.isLt; omega⟩ (by dsimp; omega)
            have h31 := h3k.trans G (Reachable.of_mem G hB)
            have hv012 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
            rcases hv012 with h0 | h1 | h2
            · have hv : v = ⟨0, by omega⟩ := Fin.ext h0; rw [hv]; exact h3k.trans G (Reachable.of_mem G hA)
            · have hv : v = ⟨1, by omega⟩ := Fin.ext h1; rw [hv]; exact h31
            · have hv : v = ⟨2, by omega⟩ := Fin.ext h2; rw [hv]; exact h31.trans G (Reachable.of_mem G htriA)
          · have hj3 : j.val = b - 1 := by omega
            let k : Fin (b - 1) := ⟨b - 2, by omega⟩
            have hC : LiftedEdge.spokeC k ∈ T j :=
              (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [ordinaryTreeOf, k, Fin.ext_iff, hj3]⟩)
            have htriB : LiftedEdge.triB ∈ T j :=
              (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.ext (by simp [ordinaryTreeOf, hj3])⟩)
            have htriC : LiftedEdge.triC ∈ T j :=
              (hext_eq _ rfl).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.ext (by simp [ordinaryTreeOf, hj3])⟩)
            have h3k := hW ⟨3 + k.val, by have := k.isLt; omega⟩ (by dsimp; omega)
            have h32 := h3k.trans G (Reachable.of_mem G hC)
            have h30 := h32.trans G ((Reachable.of_mem G htriB).symm G)
            have hv012 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
            rcases hv012 with h0 | h1 | h2
            · have hv : v = ⟨0, by omega⟩ := Fin.ext h0; rw [hv]; exact h30
            · have hv : v = ⟨1, by omega⟩ := Fin.ext h1; rw [hv]; exact h30.trans G (Reachable.of_mem G htriC)
            · have hv : v = ⟨2, by omega⟩ := Fin.ext h2; rw [hv]; exact h32
    -- Card of T j equals card of ordinaryTree j = n (same exterior edges, both have n - 3 internal edges!)
    have hcard_int : ((T j).filter (fun e => isInternal e = true)).card = n - 3 := by
      have heq : (T j).filter (fun e => isInternal e = true) =
          Finset.univ.image (fun ty : Fin (n - 3) => LiftedEdge.internal (iOf j ty) ty) := by
        ext e
        simp only [T, nearRainbowTree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        cases e with
        | spokeA _ | triA | spokeB _ | triB | spokeC _ | triC => simp [isInternal]
        | internal i ty =>
          simp only [nearRainbowTreeOf, isInternal, and_true]
          constructor
          · intro h
            have hval := congrArg Fin.val h
            dsimp at hval
            exact ⟨ty, by rw [hiOf_uniq j i ty hval]⟩
          · rintro ⟨ty', h⟩
            injection h with hi hty
            subst hty; rw [← hi]
            exact Fin.ext (hiOf_spec j ty')
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro x y h; injection h
    have hcard_ext : ((T j).filter (fun e => isInternal e = false)).card =
        ((ordinaryTree (n := n) hb1 j).filter (fun e => isInternal e = false)).card := by
      congr 1; ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(hext_eq e h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hext_eq e h2).mpr h1, h2⟩⟩
    have hcard_ord_int : ((ordinaryTree (n := n) hb1 j).filter (fun e => isInternal e = true)).card = n - 3 := by
      have heq : (ordinaryTree (n := n) hb1 j).filter (fun e => isInternal e = true) =
          Finset.univ.image (LiftedEdge.internal j) := by
        ext e
        simp only [ordinaryTree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        cases e with
        | spokeA _ | triA | spokeB _ | triB | spokeC _ | triC => simp [isInternal]
        | internal c ty =>
          simp only [ordinaryTreeOf, isInternal, and_true]
          exact ⟨fun h => ⟨ty, by rw [h]⟩, fun ⟨ty', h⟩ => by injection h with hc _; exact hc.symm⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro x y h; injection h
    have hadd1 := card_filter_true_add_false (T j) isInternal
    have hadd2 := card_filter_true_add_false (ordinaryTree (n := n) hb1 j) isInternal
    have hord := card_ordinaryTree hn hb1 j
    refine ⟨hconn, ?_⟩
    simp only [Fintype.card_fin]
    omega
  · -- Precisely the two trees j = b - 2 and j = b - 1 fail to be rainbow!
    let j1 : Fin b := ⟨b - 2, by omega⟩
    let j2 : Fin b := ⟨b - 1, by omega⟩
    have hj12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]; omega
    have hfail : Finset.univ.filter (fun j : Fin b => ¬ IsRainbow col (T j)) = {j1, j2} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hnotrain
        by_contra hneither
        push Not at hneither
        have hjlt : j.val < b - 2 := by
          have hne1 : j.val ≠ b - 2 := fun h => hneither.1 (Fin.ext h)
          have hne2 : j.val ≠ b - 1 := fun h => hneither.2 (Fin.ext h)
          omega
        apply hnotrain
        intro c
        by_cases hc0 : c.val = 0
        · -- Colour 0: unique edge spokeA ⟨j.val, _⟩
          have h1 : (T j).filter (fun e => col e = c) = {.spokeA ⟨j.val, by omega⟩} := by
            ext e
            simp only [T, nearRainbowTree, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            cases e with
            | spokeA k => simp [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, Fin.ext_iff, hc0]
            | triA =>
              simp only [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, Fin.ext_iff, hc0,
                and_true, reduceCtorEq, iff_false]
              omega
            | spokeB _ | triB | spokeC _ | triC =>
              simp [col, colourOf, Fin.ext_iff, hc0]
            | internal i ty =>
              have hcol := colourOf_internal_width_sub_two hn i ty
              change (nearRainbowTreeOf hn (.internal i ty) = j ∧
                colourOf hn (b := n - 2) hb1 (le_refl _) (.internal i ty) = c) ↔ _
              rw [hcol]
              simp only [Fin.ext_iff, hc0, reduceCtorEq, iff_false]; omega
          rw [h1, Finset.card_singleton]
        · by_cases hc1 : c.val = 1
          · -- Colour 1: unique edge spokeC ⟨j.val, _⟩
            have h1 : (T j).filter (fun e => col e = c) = {.spokeC ⟨j.val, by omega⟩} := by
              ext e
              simp only [T, nearRainbowTree, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton]
              cases e with
              | spokeC k =>
                simp only [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, Fin.ext_iff, hc1, and_true]
                split_ifs with hk
                · simp [Fin.ext_iff]
                · constructor
                  · intro h; dsimp [b] at h; omega
                  · intro h; injection h with hkj; rw [hkj] at hk; exact absurd hjlt hk
              | triC =>
                simp only [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, Fin.ext_iff, hc1,
                  and_true, reduceCtorEq, iff_false]
                omega
              | spokeA _ | triA =>
                simp [col, colourOf, Fin.ext_iff, hc1]
              | spokeB _ | triB =>
                simp [col, colourOf, Fin.ext_iff, hc1]; omega
              | internal i ty =>
                have hcol := colourOf_internal_width_sub_two hn i ty
                change (nearRainbowTreeOf hn (.internal i ty) = j ∧
                  colourOf hn (b := n - 2) hb1 (le_refl _) (.internal i ty) = c) ↔ _
                rw [hcol]
                simp only [Fin.ext_iff, hc1, reduceCtorEq, iff_false]; omega
            rw [h1, Finset.card_singleton]
          · -- Colour 2 + i (i : Fin b)
            let i : Fin b := ⟨c.val - 2, by omega⟩
            have hc_eq : c = ⟨2 + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            by_cases hij : i = j
            · -- Exterior edge spokeB ⟨j.val, _⟩
              have h1 : (T j).filter (fun e => col e = c) = {.spokeB ⟨j.val, by omega⟩} := by
                ext e
                simp only [T, nearRainbowTree, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                cases e with
                | spokeB k =>
                  simp only [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, hc_eq, hij, Fin.ext_iff]
                  constructor
                  · rintro ⟨h1, _⟩; congr 1; exact Fin.ext h1
                  · rintro h; injection h with hk; rw [hk]; exact ⟨rfl, rfl⟩
                | triB =>
                  simp only [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, hc_eq, hij, Fin.ext_iff,
                    reduceCtorEq, iff_false]
                  omega
                | spokeA _ | triA | spokeC _ | triC =>
                  simp only [col, colourOf, hc_eq, Fin.ext_iff, reduceCtorEq, iff_false]; omega
                | internal i' ty =>
                  have hcol := colourOf_internal_width_sub_two hn i' ty
                  change (nearRainbowTreeOf hn (.internal i' ty) = j ∧
                    colourOf hn (b := n - 2) hb1 (le_refl _) (.internal i' ty) = c) ↔ _
                  rw [hcol]
                  simp only [nearRainbowTreeOf, hc_eq, hij, Fin.ext_iff, reduceCtorEq, iff_false]
                  rintro ⟨hmod, hi'⟩
                  have hi'eq : i' = j := Fin.ext (by omega)
                  rw [hi'eq] at hmod
                  exact (htyOf_uniq j j ty hmod).1 rfl
              rw [h1, Finset.card_singleton]
            · -- Internal edge internal i (tyOf j i hij)
              have h1 : (T j).filter (fun e => col e = c) = {.internal i (tyOf j i hij)} := by
                ext e
                simp only [T, nearRainbowTree, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                cases e with
                | spokeB k =>
                  simp only [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, hc_eq, Fin.ext_iff,
                    reduceCtorEq, iff_false]
                  rintro ⟨h1, h2⟩
                  exact hij (Fin.ext (by omega))
                | triB =>
                  simp only [nearRainbowTreeOf, ordinaryTreeOf, col, colourOf, hc_eq, Fin.ext_iff,
                    reduceCtorEq, iff_false]
                  rintro ⟨h1, h2⟩
                  exact hij (Fin.ext (by omega))
                | spokeA _ | triA | spokeC _ | triC =>
                  simp only [col, colourOf, hc_eq, Fin.ext_iff, reduceCtorEq, iff_false]; omega
                | internal i' ty =>
                  have hcol := colourOf_internal_width_sub_two hn i' ty
                  change (nearRainbowTreeOf hn (.internal i' ty) = j ∧
                    colourOf hn (b := n - 2) hb1 (le_refl _) (.internal i' ty) = c) ↔ _
                  rw [hcol]
                  simp only [nearRainbowTreeOf, hc_eq, Fin.ext_iff]
                  constructor
                  · rintro ⟨hmod, hi'⟩
                    have hi'eq : i' = i := Fin.ext (by omega)
                    subst hi'eq
                    rw [(htyOf_uniq j i ty hmod).2 hij]
                  · intro h
                    injection h with hi' hty
                    subst hi'; subst hty
                    exact ⟨htyOf_spec j i hij, rfl⟩
              rw [h1, Finset.card_singleton]
      · rintro (rfl | rfl)
        · -- Tree j1 = b - 2 has NO edge of colour 1 (Group C)
          intro hrain
          have h1 := hrain ⟨1, by omega⟩
          have hempty : (T j1).filter (fun e => col e = ⟨1, by omega⟩) = ∅ := by
            ext e
            simp only [T, nearRainbowTree, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            cases e with
            | spokeC k =>
              intro h
              simp only [nearRainbowTreeOf, ordinaryTreeOf, j1] at h
              split_ifs at h with hk
              · have := congrArg Fin.val h; dsimp at this; omega
              · have := congrArg Fin.val h; dsimp at this; omega
            | triC =>
              intro h; have := congrArg Fin.val h; simp [nearRainbowTreeOf, ordinaryTreeOf, j1] at this; omega
            | spokeA _ | triA =>
              intro _; simp [col, colourOf, Fin.ext_iff]
            | spokeB _ | triB =>
              intro _; simp [col, colourOf, Fin.ext_iff]; omega
            | internal i ty =>
              intro _
              change colourOf hn (b := n - 2) hb1 (le_refl _) (.internal i ty) ≠ ⟨1, by omega⟩
              rw [colourOf_internal_width_sub_two hn i ty]; simp [Fin.ext_iff]; omega
          rw [hempty, Finset.card_empty] at h1
          exact absurd h1 (by decide)
        · -- Tree j2 = b - 1 has NO edge of colour 0 (Group A)
          intro hrain
          have h0 := hrain ⟨0, by omega⟩
          have hempty : (T j2).filter (fun e => col e = ⟨0, by omega⟩) = ∅ := by
            ext e
            simp only [T, nearRainbowTree, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            cases e with
            | spokeA k =>
              intro h; have := congrArg Fin.val h; simp [nearRainbowTreeOf, ordinaryTreeOf, j2] at this; omega
            | triA =>
              intro h; have := congrArg Fin.val h; simp [nearRainbowTreeOf, ordinaryTreeOf, j2] at this; omega
            | spokeB _ | triB | spokeC _ | triC =>
              intro _; simp [col, colourOf, Fin.ext_iff]
            | internal i ty =>
              intro _
              change colourOf hn (b := n - 2) hb1 (le_refl _) (.internal i ty) ≠ ⟨0, by omega⟩
              rw [colourOf_internal_width_sub_two hn i ty]; simp [Fin.ext_iff]
          rw [hempty, Finset.card_empty] at h0
          exact absurd h0 (by decide)
    rw [hfail, Finset.card_pair hj12]

/-- Helper step for building one additional rainbow spanning tree on top of `n` forest
colour classes of size `< n`: inductively adjoins one fresh edge per colour using
`exists_common_bridge`. -/
private lemma extend_one_rainbow_tree {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {n : ℕ}
    (hV : Fintype.card V = n + 1)
    (G : FinMultigraph V E)
    (col : E → Fin n)
    (hcolF : ∀ c : Fin n, G.IsForest (Finset.univ.filter (fun e => col e = c)))
    (hcolCard : ∀ c : Fin n, (Finset.univ.filter (fun e => col e = c)).card < n) :
    ∃ (G' : FinMultigraph V (E ⊕ Fin n)),
      (∀ e : E, G'.src (Sum.inl e) = G.src e ∧ G'.dst (Sum.inl e) = G.dst e) ∧
      G'.IsSpanningTree (Finset.univ.image Sum.inr) ∧
      (∀ c : Fin n,
        G'.IsForest (Finset.univ.filter (fun e => Sum.elim col id e = c)) ∧
        (Finset.univ.filter (fun e => Sum.elim col id e = c)).card =
          (Finset.univ.filter (fun e => col e = c)).card + 1) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- Build endpoints `(u k, v k)` for `k = 0, ..., n - 1` by induction on `m ≤ n`
  suffices hstep : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ (us vs : Fin m → V) (hne : ∀ i : Fin m, us i ≠ vs i),
        let Gm : FinMultigraph V (E ⊕ Fin m) := {
          src := Sum.elim G.src us
          dst := Sum.elim G.dst vs
          loopless := fun x => by cases x with | inl e => exact G.loopless e | inr i => exact hne i
        }
        Gm.IsForest (Finset.univ.image Sum.inr) ∧
        (∀ i : Fin m,
          Gm.IsForest (insert (Sum.inr i) ((Finset.univ.filter (fun e => col e = ⟨i.val, by have := i.isLt; omega⟩)).image Sum.inl))) by
    rcases hstep n (le_refl n) with ⟨us, vs, hne, htreeF, hcolF'⟩
    let G' : FinMultigraph V (E ⊕ Fin n) := {
      src := Sum.elim G.src us
      dst := Sum.elim G.dst vs
      loopless := fun x => by cases x with | inl e => exact G.loopless e | inr i => exact hne i
    }
    refine ⟨G', fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [isSpanningTree_iff_isForest_card]
      refine ⟨htreeF, ?_⟩
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin, hV]
      omega
    · intro c
      have hset : Finset.univ.filter (fun e : E ⊕ Fin n => Sum.elim col id e = c) =
          insert (Sum.inr c) ((Finset.univ.filter (fun e => col e = c)).image Sum.inl) := by
        ext x
        cases x with
        | inl e => simp
        | inr i => simp [eq_comm]
      rw [hset]
      refine ⟨by simpa using hcolF' c, ?_⟩
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Sum.inl_injective]
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    have : (Finset.univ.image (Sum.inr : Fin 0 → E ⊕ Fin 0)) = ∅ := by simp
    rw [this]; exact isForest_empty _
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨us, vs, hne, htreeFk, hcolFk⟩
    let Gk : FinMultigraph V (E ⊕ Fin k) := {
      src := Sum.elim G.src us
      dst := Sum.elim G.dst vs
      loopless := fun x => by cases x with | inl e => exact G.loopless e | inr i => exact hne i
    }
    let Tcur : Finset (E ⊕ Fin k) := Finset.univ.image Sum.inr
    let Ccur : Finset (E ⊕ Fin k) :=
      (Finset.univ.filter (fun e => col e = ⟨k, by omega⟩)).image Sum.inl
    -- Both Tcur and Ccur are forests of size < n = |V| - 1, hence disconnected!
    have hTnotconn : ¬ Gk.IsConnected Tcur := by
      intro hconn
      have hcard := ((isSpanningTree_iff_isForest_card Gk Tcur).mp ⟨hconn, htreeFk⟩).2
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin, hV] at hcard
      omega
    have hCforest : Gk.IsForest Ccur := by
      have hreach_inl : ∀ (S : Finset E) (x y : V),
          Gk.Reachable (S.image Sum.inl) x y ↔ G.Reachable S x y := by
        intro S x y
        constructor
        · intro h
          induction h with
          | refl => exact Reachable.refl G S x
          | tail _ hab ih =>
            rcases hab with ⟨f, hf, hends⟩
            rcases Finset.mem_image.mp hf with ⟨e, heS, rfl⟩
            exact ih.trans G (Reachable.single G ⟨e, heS, hends⟩)
        · intro h
          induction h with
          | refl => exact Reachable.refl Gk _ x
          | tail _ hab ih =>
            rcases hab with ⟨e, heS, hends⟩
            exact ih.trans Gk (Reachable.single Gk ⟨Sum.inl e, Finset.mem_image_of_mem _ heS, hends⟩)
      intro f hf hr
      rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
      have herase : Ccur.erase (Sum.inl e) = ((Finset.univ.filter (fun e => col e = ⟨k, by omega⟩)).erase e).image Sum.inl := by
        ext x; cases x with
        | inl e' => simp [Ccur, Finset.mem_erase]
        | inr i => simp [Ccur]
      rw [herase, hreach_inl] at hr
      exact hcolF ⟨k, by omega⟩ e he hr
    have hCnotconn : ¬ Gk.IsConnected Ccur := by
      intro hconn
      have hcard := ((isSpanningTree_iff_isForest_card Gk Ccur).mp ⟨hconn, hCforest⟩).2
      rw [Finset.card_image_of_injective _ Sum.inl_injective, hV] at hcard
      have := hcolCard ⟨k, by omega⟩
      omega
    rcases exists_common_bridge Gk hTnotconn hCnotconn with ⟨u, v, huv, hnrT, hnrC⟩
    let us' : Fin (k + 1) → V := Fin.snoc us u
    let vs' : Fin (k + 1) → V := Fin.snoc vs v
    have hne' : ∀ i : Fin (k + 1), us' i ≠ vs' i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [us', vs'] using huv
      · intro j; simpa [us', vs'] using hne j
    let Gk1 : FinMultigraph V (E ⊕ Fin (k + 1)) := {
      src := Sum.elim G.src us'
      dst := Sum.elim G.dst vs'
      loopless := fun x => by cases x with | inl e => exact G.loopless e | inr i => exact hne' i
    }
    -- Embedding map emb : E ⊕ Fin k → E ⊕ Fin (k + 1) preserving src, dst
    let emb : E ⊕ Fin k → E ⊕ Fin (k + 1) := Sum.map id Fin.castSucc
    have hemb_inj : Function.Injective emb := Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective k⟩
    have hemb_src : ∀ x, Gk1.src (emb x) = Gk.src x := by
      intro x; cases x with
      | inl e => rfl
      | inr i => simp [Gk1, Gk, emb, us']
    have hemb_dst : ∀ x, Gk1.dst (emb x) = Gk.dst x := by
      intro x; cases x with
      | inl e => rfl
      | inr i => simp [Gk1, Gk, emb, vs']
    have hreach_emb : ∀ (S : Finset (E ⊕ Fin k)) (x y : V),
        Gk1.Reachable (S.image emb) x y ↔ Gk.Reachable S x y := by
      intro S x y
      constructor
      · intro h
        induction h with
        | refl => exact Reachable.refl Gk S x
        | tail _ hab ih =>
          rcases hab with ⟨f, hf, hends⟩
          rcases Finset.mem_image.mp hf with ⟨e, heS, rfl⟩
          rw [hemb_src, hemb_dst] at hends
          exact ih.trans Gk (Reachable.single Gk ⟨e, heS, hends⟩)
      · intro h
        induction h with
        | refl => exact Reachable.refl Gk1 _ x
        | tail _ hab ih =>
          rcases hab with ⟨e, heS, hends⟩
          rw [← hemb_src e, ← hemb_dst e] at hends
          exact ih.trans Gk1 (Reachable.single Gk1 ⟨emb e, Finset.mem_image_of_mem _ heS, hends⟩)
    have hforest_emb : ∀ (S : Finset (E ⊕ Fin k)), Gk.IsForest S → Gk1.IsForest (S.image emb) := by
      intro S hFS f hf hr
      rcases Finset.mem_image.mp hf with ⟨e, heS, rfl⟩
      have herase : (S.image emb).erase (emb e) = (S.erase e).image emb := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, y, hyS, rfl⟩
          exact ⟨y, ⟨fun hy => hne (congrArg emb hy), hyS⟩, rfl⟩
        · rintro ⟨y, ⟨hne, hyS⟩, rfl⟩
          exact ⟨fun h => hne (hemb_inj h), y, hyS, rfl⟩
      rw [herase, hemb_src, hemb_dst, hreach_emb] at hr
      exact hFS e heS hr
    refine ⟨us', vs', hne', ?_, ?_⟩
    · -- Tcur' = insert (Sum.inr (Fin.last k)) (Tcur.image emb)
      have hTeq : (Finset.univ.image (Sum.inr : Fin (k + 1) → E ⊕ Fin (k + 1))) =
          insert (Sum.inr (Fin.last k)) (Tcur.image emb) := by
        ext x
        cases x with
        | inl e => simp [Tcur, emb]
        | inr i =>
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq,
            Finset.mem_insert, Tcur, emb]
          constructor
          · intro _
            refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩) i
          · intro _; exact ⟨i, rfl⟩
      rw [hTeq, isForest_insert_iff]
      · refine ⟨hforest_emb Tcur htreeFk, ?_⟩
        rw [show Gk1.src (Sum.inr (Fin.last k)) = u by simp [Gk1, us'],
            show Gk1.dst (Sum.inr (Fin.last k)) = v by simp [Gk1, vs'], hreach_emb]
        exact hnrT
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, Tcur, emb, not_exists, not_and]
        rintro x ⟨j, rfl⟩ h
        have hlast := Sum.inr.inj h
        exact (Fin.castSucc_ne_last j) hlast
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · -- New colour k: insert (Sum.inr (Fin.last k)) (Ccur.image emb)
        have hCeq : ((Finset.univ.filter (fun e => col e = ⟨(Fin.last k).val, by omega⟩)).image
            (Sum.inl : E → E ⊕ Fin (k + 1))) = Ccur.image emb := by
          ext x; cases x with
          | inl e => simp [Ccur, emb]
          | inr j => simp [Ccur, emb]
        rw [hCeq, isForest_insert_iff]
        · refine ⟨hforest_emb Ccur hCforest, ?_⟩
          rw [show Gk1.src (Sum.inr (Fin.last k)) = u by simp [Gk1, us'],
              show Gk1.dst (Sum.inr (Fin.last k)) = v by simp [Gk1, vs'], hreach_emb]
          exact hnrC
        · simp [Ccur, emb]
      · intro j
        have hJeq : insert (Sum.inr j.castSucc)
            ((Finset.univ.filter (fun e => col e = ⟨j.castSucc.val, by omega⟩)).image
              (Sum.inl : E → E ⊕ Fin (k + 1))) =
            (insert (Sum.inr j)
              ((Finset.univ.filter (fun e => col e = ⟨j.val, by omega⟩)).image Sum.inl)).image emb := by
          ext x
          cases x with
          | inl e => simp [emb]
          | inr i' =>
            simp only [Finset.mem_insert, Sum.inr.injEq, Finset.mem_image, reduceCtorEq,
              and_false, exists_false, or_false]
            constructor
            · rintro rfl; exact ⟨Sum.inr j, Or.inl rfl, rfl⟩
            · rintro ⟨y, hy, hyx⟩
              rcases hy with rfl | ⟨e, _, rfl⟩
              · exact (Sum.inr.inj hyx).symm
              · cases hyx
        rw [hJeq]
        exact hforest_emb _ (hcolFk j)

/-- **Proposition 4.1 (Part 2) of Paper 09**:
For every `n ≥ 4`, there exist a connected loopless multigraph on `n + 1` vertices and a
partition of its `n^2` edges into `n` spanning trees (colour classes), together with two
edge-disjoint rainbow spanning trees `T₁, T₂`, such that no partition of all edges into
`n` rainbow spanning trees contains `T₁` and `T₂` among its parts. -/
theorem prop_two_prescribed_columns {n : ℕ} (hn : 4 ≤ n) :
    ∃ (E' : Type) (_ : Fintype E') (_ : DecidableEq E')
      (G' : FinMultigraph (Fin (n + 1)) E')
      (col' : E' → Fin n)
      (T₁ T₂ : Finset E'),
      G'.IsConnected Finset.univ ∧
      (∀ c : Fin n, G'.IsSpanningTree (Finset.univ.filter (fun e => col' e = c))) ∧
      Disjoint T₁ T₂ ∧
      G'.IsSpanningTree T₁ ∧ IsRainbow col' T₁ ∧
      G'.IsSpanningTree T₂ ∧ IsRainbow col' T₂ ∧
      (¬ ∃ (T : Fin n → Finset E'),
        (∀ e : E', ∃! t : Fin n, e ∈ T t) ∧
        (∀ t : Fin n, G'.IsSpanningTree (T t)) ∧
        (∀ t : Fin n, IsRainbow col' (T t)) ∧
        (∃ t₁ : Fin n, T t₁ = T₁) ∧ (∃ t₂ : Fin n, T t₂ = T₂)) := by
  let b := n - 2
  have hb1 : 2 ≤ b := by omega
  let G0 := liftedGraph hn (b := b) (le_refl _)
  let col0 := colourOf hn (b := b) hb1 (le_refl _)
  -- Step 1: Adjoin T₁ (size n) so each colour becomes a forest of size n - 1
  have hcol0F : ∀ c : Fin n, G0.IsForest (Finset.univ.filter (fun e => col0 e = c)) :=
    fun c => (lifted_colour_partition hn hb1 (le_refl _) c).1
  have hcol0C : ∀ c : Fin n, (Finset.univ.filter (fun e => col0 e = c)).card < n := by
    intro c
    have hc : (Finset.univ.filter (fun e => col0 e = c)).card = b :=
      (lifted_colour_partition hn hb1 (le_refl _) c).2
    omega
  rcases extend_one_rainbow_tree (Fintype.card_fin (n + 1)) G0 col0 hcol0F hcol0C with
    ⟨G1, hG1_sub, hT1_tree, hcol1⟩
  let col1 : LiftedEdge n b ⊕ Fin n → Fin n := Sum.elim col0 id
  -- Step 2: Adjoin T₂ (size n) so each colour becomes a forest of size n (hence a spanning tree!)
  have hcol1F : ∀ c : Fin n, G1.IsForest (Finset.univ.filter (fun e => col1 e = c)) :=
    fun c => (hcol1 c).1
  have hcol1C : ∀ c : Fin n, (Finset.univ.filter (fun e => col1 e = c)).card < n := by
    intro c
    have hc0 : (Finset.univ.filter (fun e => col0 e = c)).card = b :=
      (lifted_colour_partition hn hb1 (le_refl _) c).2
    rw [(hcol1 c).2, hc0]
    omega
  rcases extend_one_rainbow_tree (Fintype.card_fin (n + 1)) G1 col1 hcol1F hcol1C with
    ⟨G2, hG2_sub, hT2_tree, hcol2⟩
  let col2 : (LiftedEdge n b ⊕ Fin n) ⊕ Fin n → Fin n := Sum.elim col1 id
  let T₁ : Finset ((LiftedEdge n b ⊕ Fin n) ⊕ Fin n) := Finset.univ.image (fun c => Sum.inl (Sum.inr c))
  let T₂ : Finset ((LiftedEdge n b ⊕ Fin n) ⊕ Fin n) := Finset.univ.image Sum.inr
  -- Lift G1 reachability/forest/tree to G2 via Sum.inl
  have hreach12 : ∀ (S : Finset (LiftedEdge n b ⊕ Fin n)) (x y : Fin (n + 1)),
      G2.Reachable (S.image Sum.inl) x y ↔ G1.Reachable S x y := by
    intro S x y
    constructor
    · intro h
      induction h with
      | refl => exact Reachable.refl G1 S x
      | tail _ hab ih =>
        rcases hab with ⟨f, hf, hends⟩
        rcases Finset.mem_image.mp hf with ⟨e, heS, rfl⟩
        rw [(hG2_sub e).1, (hG2_sub e).2] at hends
        exact ih.trans G1 (Reachable.single G1 ⟨e, heS, hends⟩)
    · intro h
      induction h with
      | refl => exact Reachable.refl G2 _ x
      | tail _ hab ih =>
        rcases hab with ⟨e, heS, hends⟩
        rw [← (hG2_sub e).1, ← (hG2_sub e).2] at hends
        exact ih.trans G2 (Reachable.single G2 ⟨Sum.inl e, Finset.mem_image_of_mem _ heS, hends⟩)
  have hT1_tree2 : G2.IsSpanningTree T₁ := by
    have hTeq : T₁ = (Finset.univ.image Sum.inr).image Sum.inl := by
      ext x; simp [T₁]
    rw [hTeq, isSpanningTree_iff_isConnected_card]
    refine ⟨fun u v => (hreach12 _ u v).mpr (hT1_tree.1 u v), ?_⟩
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    simp
  have hT1_rain : IsRainbow col2 T₁ := by
    intro c
    have hfilt : T₁.filter (fun e => col2 e = c) = {Sum.inl (Sum.inr c)} := by
      ext x
      simp only [T₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, hc⟩
        simp [col2, col1] at hc
        rw [hc]
      · rintro rfl
        exact ⟨⟨c, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hT2_rain : IsRainbow col2 T₂ := by
    intro c
    have hfilt : T₂.filter (fun e => col2 e = c) = {Sum.inr c} := by
      ext x
      simp only [T₂, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, hc⟩
        simp [col2] at hc
        rw [hc]
      · rintro rfl
        exact ⟨⟨c, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_singleton]
  refine ⟨(LiftedEdge n b ⊕ Fin n) ⊕ Fin n, inferInstance, inferInstance,
    G2, col2, T₁, T₂, ?_, ?_, ?_, hT1_tree2, hT1_rain, hT2_tree, hT2_rain, ?_⟩
  · -- Connected
    intro u v; exact (hT2_tree.1 u v).mono G2 (Finset.subset_univ _)
  · -- Each colour class is a spanning tree
    intro c
    rw [isSpanningTree_iff_isForest_card]
    refine ⟨(hcol2 c).1, ?_⟩
    have hc0 : (Finset.univ.filter (fun e => col0 e = c)).card = b :=
      (lifted_colour_partition hn hb1 (le_refl _) c).2
    rw [(hcol2 c).2, (hcol1 c).2, hc0]
    simp; omega
  · -- Disjoint T₁ T₂
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨c1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨c2, _, h⟩
    cases h
  · -- Cannot extend T₁, T₂ to a full rainbow decomposition!
    rintro ⟨T, hpart, htree, hrain, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
    have ht12 : t1 ≠ t2 := by
      intro heq; subst heq
      have h1 : Sum.inr (⟨0, by omega⟩ : Fin n) ∈ T t1 := by rw [ht2]; simp [T₂]
      rw [ht1] at h1
      rcases Finset.mem_image.mp h1 with ⟨c, _, hc⟩
      cases hc
    -- The remaining n - 2 indices of Fin n give a rainbow decomposition of G0!
    let rem : Finset (Fin n) := (Finset.univ.erase t1).erase t2
    have hrem_card : rem.card = b := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht12.symm, Finset.mem_univ t2⟩),
        Finset.card_erase_of_mem (Finset.mem_univ t1), Finset.card_univ, Fintype.card_fin]
      omega
    have hrem_equiv : Fin b ≃ {t : Fin n // t ∈ rem} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card])).symm
    -- Every edge of T t for t ∈ rem is of the form Sum.inl (Sum.inl e)
    have hrem_orig : ∀ t ∈ rem, ∀ x ∈ T t, ∃ e : LiftedEdge n b, x = Sum.inl (Sum.inl e) := by
      intro t ht x hx
      have ht_ne1 : t ≠ t1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have ht_ne2 : t ≠ t2 := (Finset.mem_erase.mp ht).1
      cases x with
      | inr c =>
        have hmem2 : Sum.inr c ∈ T t2 := by rw [ht2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
        rcases hpart (Sum.inr c) with ⟨t0, _, huniq⟩
        exact absurd ((huniq t hx).trans (huniq t2 hmem2).symm) ht_ne2
      | inl y =>
        cases y with
        | inr c =>
          have hmem1 : Sum.inl (Sum.inr c) ∈ T t1 := by
            rw [ht1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
          rcases hpart (Sum.inl (Sum.inr c)) with ⟨t0, _, huniq⟩
          exact absurd ((huniq t hx).trans (huniq t1 hmem1).symm) ht_ne1
        | inl e => exact ⟨e, rfl⟩
    let emb0 : LiftedEdge n b → (LiftedEdge n b ⊕ Fin n) ⊕ Fin n := fun e => Sum.inl (Sum.inl e)
    have hemb0_inj : Function.Injective emb0 :=
      Sum.inl_injective.comp Sum.inl_injective
    let T0 : Fin b → Finset (LiftedEdge n b) := fun i =>
      Finset.univ.filter (fun e => emb0 e ∈ T (hrem_equiv i).1)
    have himage0 : ∀ i : Fin b, (T0 i).image emb0 = T (hrem_equiv i).1 := by
      intro i
      ext x
      simp only [Finset.mem_image, T0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩; exact he
      · intro hx
        rcases hrem_orig (hrem_equiv i).1 (hrem_equiv i).2 x hx with ⟨e, rfl⟩
        exact ⟨e, hx, rfl⟩
    have hreach02 : ∀ (S : Finset (LiftedEdge n b)) (x y : Fin (n + 1)),
        G2.Reachable (S.image emb0) x y ↔ G0.Reachable S x y := by
      intro S x y
      have h1 : S.image emb0 = (S.image Sum.inl).image Sum.inl := by ext z; simp [emb0]
      rw [h1, hreach12]
      constructor
      · intro h
        induction h with
        | refl => exact Reachable.refl G0 S x
        | tail _ hab ih =>
          rcases hab with ⟨f, hf, hends⟩
          rcases Finset.mem_image.mp hf with ⟨e, heS, rfl⟩
          rw [(hG1_sub e).1, (hG1_sub e).2] at hends
          exact ih.trans G0 (Reachable.single G0 ⟨e, heS, hends⟩)
      · intro h
        induction h with
        | refl => exact Reachable.refl G1 _ x
        | tail _ hab ih =>
          rcases hab with ⟨e, heS, hends⟩
          rw [← (hG1_sub e).1, ← (hG1_sub e).2] at hends
          exact ih.trans G1 (Reachable.single G1 ⟨Sum.inl e, Finset.mem_image_of_mem _ heS, hends⟩)
    apply lifted_no_rainbow_decomp hn hb1 (le_refl _) T0
    · -- Partition of LiftedEdge n b
      intro e
      rcases hpart (emb0 e) with ⟨t, ht, huniq⟩
      have ht_ne1 : t ≠ t1 := by
        intro heq; subst heq; rw [ht1] at ht
        rcases Finset.mem_image.mp ht with ⟨c, _, hc⟩; cases hc
      have ht_ne2 : t ≠ t2 := by
        intro heq; subst heq; rw [ht2] at ht
        rcases Finset.mem_image.mp ht with ⟨c, _, hc⟩; cases hc
      have htrem : t ∈ rem :=
        Finset.mem_erase.mpr ⟨ht_ne2, Finset.mem_erase.mpr ⟨ht_ne1, Finset.mem_univ t⟩⟩
      let i := hrem_equiv.symm ⟨t, htrem⟩
      refine ⟨i, ?_, ?_⟩
      · simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, i, Equiv.apply_symm_apply]
        exact ht
      · intro j hj
        have hjt : (hrem_equiv j).1 = t := huniq (hrem_equiv j).1 (Finset.mem_filter.mp hj).2
        apply hrem_equiv.injective
        exact Subtype.ext (by simp [i, hjt])
    · -- Each T0 i is a spanning tree of G0
      intro i
      rw [isSpanningTree_iff_isConnected_card]
      have hti := htree (hrem_equiv i).1
      rw [← himage0 i] at hti
      refine ⟨fun u v => (hreach02 (T0 i) u v).mp (hti.1 u v), ?_⟩
      have hcard := ((isSpanningTree_iff_isForest_card G2 _).mp hti).2
      rwa [Finset.card_image_of_injective _ hemb0_inj] at hcard
    · -- Each T0 i is rainbow with respect to col0
      intro i c
      have hr := hrain (hrem_equiv i).1 c
      rw [← himage0 i] at hr
      have hfilt : ((T0 i).image emb0).filter (fun x => col2 x = c) =
          ((T0 i).filter (fun e => col0 e = c)).image emb0 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨e, he, rfl⟩, hc⟩
          exact ⟨e, ⟨he, hc⟩, rfl⟩
        · rintro ⟨e, ⟨he, hc⟩, rfl⟩
          exact ⟨⟨e, he, rfl⟩, hc⟩
      rwa [hfilt, Finset.card_image_of_injective _ hemb0_inj] at hr

end RotaSeries.P09
