module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Triangle decompositions and prescribed columns

The three types of edges are represented by three binary relations.
A triangle is a triple in the product of the three vertex sets. The
support condition and the three uniqueness conditions together say that
the triangles partition all edges, including the two kinds of membership
edges. Consequently the labels of repeated appearances are retained.
-/

@[expose] public section

namespace RotaSeries.P07.Design

open Finset

variable {I J E A : Type*}

/-- A triangle partition of a simple tripartite graph. Distinct parts are
kept separate even if their index types coincide. -/
structure Decomposes (U : I → J → Prop) (V : I → E → Prop) (W : J → E → Prop)
    (T : I → J → E → Prop) : Prop where
  support : ∀ i j e, T i j e → U i j ∧ V i e ∧ W j e
  cell : ∀ i j, U i j → ∃! e, T i j e
  row : ∀ i e, V i e → ∃! j, T i j e
  col : ∀ j e, W j e → ∃! i, T i j e

def Incidence (B : I → Finset E) (T : I → I → E → Prop) :=
  Decomposes (fun _ _ => True) (fun i e => e ∈ B i) (fun j e => e ∈ B j) T

/-- A class gets its assigned cells and both types of membership edges
incident to elements of that class. Other elements are isolated. -/
def Part (B : I → Finset E) (χ : E → A) (κ : I → I → A) (a : A)
    (T : I → I → E → Prop) :=
  Decomposes (fun i j => κ i j = a) (fun i e => e ∈ B i ∧ χ e = a)
    (fun j e => e ∈ B j ∧ χ e = a) T

/-- Taking the union over classes never reuses a cell or a membership edge. -/
theorem merge {B : I → Finset E} {χ : E → A} {κ : I → I → A}
    {T : A → I → I → E → Prop} (h : ∀ a, Part B χ κ a (T a)) :
    Incidence B (fun i j e => ∃ a, T a i j e) ∧
    ∀ i j e a, T a i j e → χ e = κ i j := by
  have hs := fun a => (h a).support
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rintro i j e ⟨a,ht⟩
    exact ⟨trivial,(hs a i j e ht).2.1.1,(hs a i j e ht).2.2.1⟩
  · intro i j _
    obtain ⟨e,he,hu⟩ := (h (κ i j)).cell i j rfl
    refine ⟨e,⟨_,he⟩,?_⟩
    rintro e' ⟨a,ht⟩
    apply hu
    rw [(hs a i j e' ht).1]
    exact ht
  · intro i e he
    obtain ⟨j,hj,hu⟩ := (h (χ e)).row i e ⟨he,rfl⟩
    refine ⟨j,⟨_,hj⟩,?_⟩
    rintro j' ⟨a,ht⟩
    apply hu
    rw [(hs a i j' e ht).2.1.2]
    exact ht
  · intro j e he
    obtain ⟨i,hi,hu⟩ := (h (χ e)).col j e ⟨he,rfl⟩
    refine ⟨i,⟨_,hi⟩,?_⟩
    rintro i' ⟨a,ht⟩
    apply hu
    rw [(hs a i' j e ht).2.2.2]
    exact ht
  · intro i j e a ht
    exact (hs a i j e ht).2.1.2.trans (hs a i j e ht).1.symm

/-- The output square. The column list has its original order. -/
def Prescribed [Fintype I] [DecidableEq E] (B : I → Finset E) (b : I → I → E) : Prop :=
  (∀ i, univ.image (b i) = B i) ∧ (∀ j, univ.image (fun i => b i j) = B j)

section Array
variable [Fintype I] [DecidableEq E] {B : I → Finset E}

/-- Construct the array and retain the graph of its entries. A row edge (i,e)
occurs exactly once, and a column edge (j,e) occurs exactly once. -/
theorem to_array {T : I → I → E → Prop} (h : Incidence B T) :
    ∃ b, Prescribed B b ∧ (∀ i j e, T i j e ↔ b i j = e) ∧
      (∀ i, Function.Injective (b i)) ∧ (∀ j, Function.Injective (fun i => b i j)) := by
  choose b hb using (fun i j => (h.cell i j trivial).exists)
  have iffT (i j e) : T i j e ↔ b i j = e :=
    ⟨fun he => (h.cell i j trivial).unique (hb i j) he, fun he => he ▸ hb i j⟩
  refine ⟨b,⟨?_,?_⟩,iffT,?_,?_⟩
  · intro i
    ext e
    constructor
    · intro he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact (h.support i j _ (hb i j)).2.1
    · intro he
      obtain ⟨j,hj,_⟩ := h.row i e he
      exact mem_image.mpr ⟨j,mem_univ _,(iffT i j e).mp hj⟩
  · intro j
    ext e
    constructor
    · intro he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact (h.support i j _ (hb i j)).2.2
    · intro he
      obtain ⟨i,hi,_⟩ := h.col j e he
      exact mem_image.mpr ⟨i,mem_univ _,(iffT i j e).mp hi⟩
  · intro i j j' he
    exact (h.row i _ (h.support i j _ (hb i j)).2.1).unique (hb i j)
      ((iffT _ _ _).mpr he.symm)
  · intro j i i' he
    exact (h.col j _ (h.support i j _ (hb i j)).2.2).unique (hb i j)
      ((iffT _ _ _).mpr he.symm)

private theorem line {f : I → E} {S : Finset E} (hc : S.card = Fintype.card I)
    (hf : univ.image f = S) (e : E) (he : e ∈ S) : ∃! i, f i = e := by
  have hin : Set.InjOn f (univ : Finset I) := card_image_iff.mp (by rw [hf,hc,card_univ])
  rw [← hf] at he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact ⟨i,rfl,fun j hj => hin (mem_univ _) (mem_univ _) hj⟩

/-- The rank-size condition is needed in this direction, since image
equalities alone allow repetitions for shorter prescribed sets. -/
theorem of_array (hsize : ∀ i, (B i).card = Fintype.card I)
    {b : I → I → E} (hb : Prescribed B b) : Incidence B (fun i j e => b i j = e) := by
  refine ⟨?_,fun i j _ => ⟨_,rfl,fun _ he => he.symm⟩,
    fun i => line (hsize i) (hb.1 i),fun j => line (hsize j) (hb.2 j)⟩
  rintro i j e rfl
  refine ⟨trivial,?_,?_⟩
  · rw [← hb.1]
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  · rw [← hb.2]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem incidence_iff (hsize : ∀ i, (B i).card = Fintype.card I) :
    (∃ T, Incidence B T) ↔ ∃ b, Prescribed B b := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨b,hb,_⟩ := to_array h
    exact ⟨b,hb⟩
  · rintro ⟨b,h⟩
    exact ⟨_,of_array hsize h⟩

theorem classes_to_array (χ : E → A) (κ : I → I → A)
    (h : ∀ a, ∃ T, Part B χ κ a T) :
    ∃ b, Prescribed B b ∧ (∀ i j, χ (b i j) = κ i j) ∧
      (∀ i, Function.Injective (b i)) ∧ (∀ j, Function.Injective (fun i => b i j)) := by
  choose T hT using h
  obtain ⟨ht,hχ⟩ := merge hT
  obtain ⟨b,hb,hbT,hin⟩ := to_array ht
  refine ⟨b,hb,?_,hin⟩
  intro i j
  obtain ⟨a,ha⟩ := (hbT i j (b i j)).mpr rfl
  exact hχ i j _ a ha

theorem classes_iff (χ : E → A) (κ : I → I → A) (hsize : ∀ i, (B i).card = Fintype.card I) :
    (∀ a, ∃ T, Part B χ κ a T) ↔ ∃ b, Prescribed B b ∧ (∀ i j, χ (b i j) = κ i j) := by
  constructor
  · intro h
    obtain ⟨b,hb,hχ,_⟩ := classes_to_array χ κ h
    exact ⟨b,hb,hχ⟩
  · rintro ⟨b,hb,hχ⟩ a
    have ht := of_array hsize hb
    refine ⟨fun i j e => b i j = e ∧ χ e = a,?_,?_,?_,?_⟩
    · rintro i j e ⟨he,ha⟩
      have hs := ht.support i j e he
      exact ⟨(hχ i j).symm.trans ((congrArg χ he).trans ha),⟨hs.2.1,ha⟩,⟨hs.2.2,ha⟩⟩
    · intro i j h
      exact ⟨_,⟨rfl,(hχ i j).trans h⟩,fun _ he => he.1.symm⟩
    · rintro i e ⟨he,ha⟩
      obtain ⟨j,hj,hu⟩ := ht.row i e he
      exact ⟨j,⟨hj,ha⟩,fun j' h => hu j' h.1⟩
    · rintro j e ⟨he,ha⟩
      obtain ⟨i,hi,hu⟩ := ht.col j e he
      exact ⟨i,⟨hi,ha⟩,fun i' h => hu i' h.1⟩

end Array
section Lattice

variable [Fintype I] [Fintype J] [Fintype E]

/-- Margins of an integer combination of ambient triangles. A zero entry
of a margin means zero total multiplicity on an absent edge. -/
def Margins (U : I → J → ℤ) (V : I → E → ℤ) (W : J → E → ℤ)
    (M : I → J → E → ℤ) :=
  (∀ i j, ∑ e, M i j e = U i j) ∧
  (∀ i e, ∑ j, M i j e = V i e) ∧
  (∀ j e, ∑ i, M i j e = W j e)

def Balanced (U : I → J → ℤ) (V : I → E → ℤ) (W : J → E → ℤ) :=
  (∀ i, ∑ j, U i j = ∑ e, V i e) ∧
  (∀ j, ∑ i, U i j = ∑ e, W j e) ∧
  (∀ e, ∑ i, V i e = ∑ j, W j e)

/-- The integral lattice condition from the design lemma. Use one row
and one column to realize the margins in each layer. The discrepancy of
the first margin then has zero row and column sums, so a correction in
one layer suffices. The coefficients may be negative. -/
theorem signed_lift (i₀ : I) (j₀ : J) (e₀ : E)
    {U : I → J → ℤ} {V : I → E → ℤ} {W : J → E → ℤ} (h : Balanced U V W) :
    ∃ M, Margins U V W M := by
  classical
  obtain ⟨hu,hv,hw⟩ := h
  let d (i : I) (e : E) := V i e - (if i = i₀ then ∑ j, W j e else 0)
  let L (i : I) (j : J) (e : E) :=
    (if i = i₀ then W j e else 0) + (if j = j₀ then d i e else 0)
  have hd (e) : ∑ i, d i e = 0 := by
    simp [d,sum_sub_distrib,hw]
  have hr (i e) : ∑ j, L i j e = V i e := by
    by_cases hi : i = i₀
    · simp [L,sum_add_distrib,hi,d,add_sub_cancel]
    · simp [L,hi,d]
  have hc (j e) : ∑ i, L i j e = W j e := by
    by_cases hj : j = j₀ <;> simp [L,sum_add_distrib,hj,hd]
  let D (i : I) (j : J) := U i j - ∑ e, L i j e
  have dr (i) : ∑ j, D i j = 0 := by
    unfold D
    rw [sum_sub_distrib,hu,sum_comm (s := (univ : Finset J))]
    simp [hr]
  have dc (j) : ∑ i, D i j = 0 := by
    unfold D
    rw [sum_sub_distrib,hv,sum_comm (s := (univ : Finset I))]
    simp [hc]
  refine ⟨fun i j e => L i j e + if e = e₀ then D i j else 0,?_,?_,?_⟩
  · intro i j
    simp [sum_add_distrib,D,add_sub_cancel]
  · intro i e
    by_cases he : e = e₀ <;> simp [sum_add_distrib,he,dr,hr]
  · intro j e
    by_cases he : e = e₀ <;> simp [sum_add_distrib,he,dc,hc]

theorem signed_iff [Nonempty I] [Nonempty J] [Nonempty E]
    (U : I → J → ℤ) (V : I → E → ℤ) (W : J → E → ℤ) :
    (∃ M, Margins U V W M) ↔ Balanced U V W := by
  constructor
  · rintro ⟨M,hu,hv,hw⟩
    constructor
    · intro i
      simp only [← hu,← hv]
      exact sum_comm
    constructor
    · intro j
      simp only [← hu,← hw]
      exact sum_comm
    · intro e
      simp only [← hv,← hw]
      exact sum_comm
  · exact signed_lift (Classical.arbitrary I) (Classical.arbitrary J) (Classical.arbitrary E)

end Lattice

end RotaSeries.P07.Design
