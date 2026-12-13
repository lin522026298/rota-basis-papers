module

public import RotaSeries.P08.NearPartition
public import RotaSeries.P08.Diameter

/-!
The decision problem for two unprescribed columns. The predicates in the
first section refer only to a table of labelled edges and a list of frozen
columns. They do not refer to a formula, colouring or choice of cycles.
-/

@[expose] public section

namespace RotaSeries.P08.Columns.Padded

open Finset
open scoped Classical

/-- A colour a has one label at each head x. The label (a,x) joins
some x and tail a x, with none denoting the common star centre. -/
structure Instance (H J : Type) where
  tail : H → H → Option H
  fixed : J → H → H

namespace Instance

variable {H J : Type} [Fintype H]

def Tree (I : Instance H J) (L : Finset (H × H)) :=
  L.card = Fintype.card H ∧
  ∀ b : Option H → Bool, b none = false →
    (∀ z ∈ L, b (some z.2) = b (I.tail z.1 z.2)) → ∀ x, b (some x) = false

noncomputable def row (a : H) : Finset (H × H) :=
  univ.image (fun x => (a,x))

noncomputable def column (f : H → H) : Finset (H × H) :=
  univ.image (fun a => (a,f a))

/-- The label set of every row is prescribed. Each column takes one
label per colour and is tested for connectedness on the full vertex set. -/
def Solution (I : Instance H J) (b : (J ⊕ Bool) → H → H) :=
  (∀ a, Function.Bijective (fun j => b j a)) ∧ ∀ j, I.Tree (column (b j))

def Completion (I : Instance H J) :=
  ∃ b, I.Solution b ∧ ∀ j a, b (.inl j) a = I.fixed j a

omit [Fintype H] in
noncomputable def freq (L : Finset (H × H)) (a : H) :=
  (L.filter fun z => z.1 = a).card

def Near (I : Instance H J) (L : Bool → Finset (H × H)) :=
  (∀ s, I.Tree (L s)) ∧ Disjoint (L false) (L true) ∧
  (∀ a x, ((a,x) ∈ L false ∨ (a,x) ∈ L true) ↔ ∀ j, I.fixed j a ≠ x) ∧
  ∃ a b, a ≠ b ∧
    freq (L false) a = 2 ∧ freq (L true) a = 0 ∧
    freq (L false) b = 0 ∧ freq (L true) b = 2 ∧
    ∀ c, c ≠ a → c ≠ b → ∀ s, freq (L s) c = 1

/-- All restrictions and both auxiliary witnesses in the two-column theorem. -/
structure Promised [Fintype J] (I : Instance H J) : Prop where
  dimensions : Fintype.card J + 2 = Fintype.card H
  loopless : ∀ a x, I.tail a x ≠ some x
  rows : ∀ a, I.Tree (row a)
  diameter : ∀ a u v, Diameter.WithinFour (I.tail a) u v
  fixedStars : ∀ j, Function.Bijective (I.fixed j) ∧ ∀ a, I.tail a (I.fixed j a) = none
  fixedTrees : ∀ j, I.Tree (column (I.fixed j))
  disjoint : ∀ i j, i ≠ j → Disjoint (column (I.fixed i)) (column (I.fixed j))
  near : ∃ L, I.Near L
  unrestricted : ∃ b, I.Solution b

theorem tree_row_iff (I : Instance H J) (a : H) :
    I.Tree (row a) ↔ Diameter.Rooted (I.tail a) := by
  have card : (row a).card = Fintype.card H :=
    (card_image_of_injective _ (show Function.Injective (fun x => (a,x)) from
      fun _ _ h => congrArg Prod.snd h)).trans card_univ
  constructor
  · rintro ⟨_,h⟩ b h0 hr
    apply h b h0
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact hr x
  · intro h
    refine ⟨card,?_⟩
    intro b h0 he
    exact h b h0 (fun x => he (a,x) (mem_image.mpr ⟨x,mem_univ _,rfl⟩))

theorem tree_col_iff (I : Instance H J) (f : H → H) :
    I.Tree (column f) ↔
      ∀ b : Option H → Bool, b none = false →
        (∀ a, b (some (f a)) = b (I.tail a (f a))) → ∀ x, b (some x) = false := by
  have card : (column f).card = Fintype.card H :=
    (card_image_of_injective _ (show Function.Injective (fun x => (x,f x)) from
      fun _ _ h => congrArg Prod.fst h)).trans card_univ
  constructor
  · rintro ⟨_,h⟩ b h0 hc
    apply h b h0
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact hc x
  · intro h
    refine ⟨card,?_⟩
    intro b h0 he
    exact h b h0 (fun a => he (a,f a) (mem_image.mpr ⟨a,mem_univ _,rfl⟩))

theorem disjoint_columns {f g : H → H} (he : ∀ a, f a ≠ g a) :
    Disjoint (column f) (column g) := by
  apply disjoint_left.mpr
  intro z hf hg
  obtain ⟨a,_,rfl⟩ := mem_image.mp hf
  obtain ⟨a',_,e⟩ := mem_image.mp hg
  obtain rfl : a' = a := congrArg Prod.fst e
  exact he a' (congrArg Prod.snd e.symm)

end Instance

variable {C X : Type} [Fintype C] {σ : Equiv.Perm (Pos C)}
variable {g : Fixed C → Equiv.Perm (Head C)}

/-- The padded labelled table and the prescribed star columns. -/
noncomputable def build (σ : Equiv.Perm (Pos C)) (g : Fixed C → Equiv.Perm (Head C)) :
    Instance (Head C) (Fixed C) where
  tail := tail σ
  fixed j := g j

theorem solution_iff (b : Square C (Col C)) :
    (build σ g).Solution b ↔ Solution σ b := by
  unfold Instance.Solution Solution
  exact and_congr_right (fun _ => forall_congr' (fun j => Instance.tree_col_iff _ _))

theorem completion_iff :
    (build σ g).Completion ↔ Frozen σ g := by
  unfold Instance.Completion Frozen
  exact exists_congr (fun b => and_congr_left (fun _ => solution_iff b))

theorem near_iff (L : Bool → Finset (Edge C)) :
    (build σ g).Near L ↔ NearPartition σ g L := by
  have eq (s : Bool) (a : Head C) : Instance.freq (L s) a = multiplicity (L s) a := by
    unfold Instance.freq multiplicity
    congr 1
    ext z
    simp
  unfold Instance.Near NearPartition
  simp only [eq]
  rfl

theorem promised (hs : ∀ i, σ i ≠ i) (hg : Stars σ g)
    (hn : ∃ d, Defects d ∧ ∀ s, Connected σ d s) : (build σ g).Promised := by
  obtain ⟨d,hd,hc⟩ := hn
  obtain ⟨b,hb⟩ := unrestricted_array σ
  refine ⟨?_,loopless σ,?_,input_diameter σ,fun j => ⟨(g j).bijective,hg.star j⟩,
    ?_,?_,⟨painted σ d,(near_iff _).mpr (near_partition hs hg hd hc)⟩,⟨b,(solution_iff b).mpr hb⟩⟩
  · simp [Fixed]
  · exact fun a => (Instance.tree_row_iff _ _).mpr (input_rows σ a).1
  · exact fun j => (Instance.tree_col_iff _ _).mpr (hg.column j)
  · intro i j h
    exact Instance.disjoint_columns (fun a he => h ((hg a).1 he))

variable [Fintype X]

/-- Given *any* valid cyclic ordering of occurrences and *any* allowed
factorization of the star complement, the complete instance satisfies
all graph-theoretic promises. Its frozen completion problem is equivalent
to the original Boolean formula. -/
theorem reduce_with_choices (F : Formula X C) (S : Cycles (label (encode F)))
    {g : Fixed (Clause X C) → Equiv.Perm (Head (Clause X C))}
    (hg : Stars (succPerm S) g) :
    (build (succPerm S) g).Promised ∧ (SAT F ↔ (build (succPerm S) g).Completion) := by
  refine ⟨?_,(sat_iff F).trans (((completion_iff).trans (frozen_iff_nae S hg)).symm)⟩
  obtain ⟨v,hm,hv⟩ := near F
  obtain ⟨A,ht,hd⟩ := near_trees (encode F) S v none hm (by
    rintro (_|j) h
    · exact (h rfl).elim
    · exact hv j)
  exact promised (succPerm_moves S) hg ⟨_,pack_defects S hd,pack_connected S A ht⟩

/-- The complete finite two-column reduction. -/
theorem two_columns (F : Formula X C) :
    ∃ I : Instance (Head (Clause X C)) (Fixed (Clause X C)),
      I.Promised ∧ (SAT F ↔ I.Completion) := by
  obtain ⟨S⟩ := Cycles.exists_of_repeated (repeated F)
  obtain ⟨g,hg⟩ := stars_exist (succPerm S) (succPerm_moves S)
  exact ⟨_,reduce_with_choices F S hg⟩


theorem variable_count (X C : Type) [Fintype X] [Fintype C] :
    Fintype.card (Var X C) = Fintype.card X + 2 + 3 * Fintype.card C := by
  rw [← Fintype.card_congr (Var.proxyTypeEquiv X C)]
  simp [Fintype.card_sum]
  omega

theorem clause_count (X C : Type) [Fintype X] [Fintype C] :
    Fintype.card (Clause X C) = 2 * Fintype.card X + 14 * Fintype.card C + 5 := by
  simp [Clause,Fintype.card_option,Fintype.card_prod,Fintype.card_sum,variable_count]
  omega

/-- Size of the output per input with X variables and C clauses. -/
def order (X C : Type) [Fintype X] [Fintype C] :=
  24 * Fintype.card X + 168 * Fintype.card C + 62

theorem head_count (X C : Type) [Fintype X] [Fintype C] :
    Fintype.card (Head (Clause X C)) = order X C := by
  rw [card,clause_count]
  unfold order
  omega

theorem dimensions (X C : Type) [Fintype X] [Fintype C] :
    Fintype.card (Option (Head (Clause X C))) = order X C + 1 ∧
    Fintype.card (Head (Clause X C)) = order X C ∧
    Fintype.card (Fixed (Clause X C)) = order X C - 2 ∧
    Fintype.card (Col (Clause X C)) = order X C ∧
    Fintype.card (Edge (Clause X C)) = (order X C)^2 ∧
    Fintype.card (Fixed (Clause X C) × Head (Clause X C)) = (order X C - 2) * order X C := by
  rw [Fintype.card_option,col_card,Fintype.card_prod]
  simp only [Fixed,Fintype.card_prod,Fintype.card_fin,head_count,Nat.pow_two,and_self]

/-- The input table of labelled edges and a solution each have quadratic
size in the number of input variables plus clauses. -/
theorem size_bound (X C : Type) [Fintype X] [Fintype C] :
    Fintype.card (Edge (Clause X C)) ≤
      (168 * (Fintype.card X + Fintype.card C + 1))^2 := by
  rw [(dimensions X C).2.2.2.2.1,Nat.pow_two,Nat.pow_two]
  have h : order X C ≤ 168 * (Fintype.card X + Fintype.card C + 1) := by unfold order; omega
  exact Nat.mul_le_mul h h

end RotaSeries.P08.Columns.Padded
