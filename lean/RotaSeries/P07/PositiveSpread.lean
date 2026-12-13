module
public import RotaSeries.P07.PositiveBalance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A bounded number of changes per row and column preserves all the common
neighbourhoods needed by the triangle decomposition criterion.
-/
@[expose] public section
namespace RotaSeries.P07.Positive
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E A : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] [DecidableEq A]

/-- Candidates in I, for imposed neighbours J and elements H. -/
def nbr (U : I → I → Prop) (V : I → Finset E)
    (J : Finset I) (H : Finset E) : Finset I :=
  univ.filter (fun i => (∀ j ∈ J, U i j) ∧ H ⊆ V i)

/-- Lower bounds for all three choices of the target part. The third
part is restricted to S. The empty constraint set is allowed. -/
structure Thick (S : Finset E) (U : I → I → Prop) (V : I → Finset E)
    (K L : ℕ) : Prop where
  rows : ∀ (J : Finset I) (H : Finset E), H ⊆ S → J.card + H.card ≤ K →
    L ≤ (nbr U V J H).card
  cols : ∀ (J : Finset I) (H : Finset E), H ⊆ S → J.card + H.card ≤ K →
    L ≤ (nbr (flip U) V J H).card
  elems : ∀ (J : Finset I), J.card ≤ K →
    L ≤ (S.filter (fun e => ∀ j ∈ J, e ∈ V j)).card

def mask (f : I → I → A) (a : A) := fun i j => f i j = a

theorem nbr_loss {f g : I → I → A} (V : I → Finset E) (a : A)
    (J : Finset I) (H : Finset E) {D K : ℕ} (hJ : J.card ≤ K)
    (h : ∀ j, dist (col f j) (col g j) ≤ D) :
    (nbr (mask f a) V J H).card ≤ (nbr (mask g a) V J H).card + K * D := by
  let X := fun j => univ.filter (fun i => f i j ≠ g i j)
  have hx : (J.biUnion X).card ≤ K * D := calc
    _ ≤ ∑ j ∈ J, (X j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, D := sum_le_sum (fun i _ => h i)
    _ = J.card * D := by simp
    _ ≤ _ := Nat.mul_le_mul_right D hJ
  have hs : nbr (mask f a) V J H ⊆ nbr (mask g a) V J H ∪ J.biUnion X := by
    intro i hi
    by_cases he : i ∈ J.biUnion X
    · exact mem_union_right _ he
    obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_,h2⟩)
    intro j hj
    have eq : f i j = g i j := by
      by_contra hn
      exact he (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
    exact eq.symm.trans (h1 j hj)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hx _))

theorem Thick.transfer {f g : I → I → A} {V : I → Finset E} {S : Finset E}
    {a : A} {K D L : ℕ}
    (ht : Thick S (mask f a) V K (L + K * D))
    (hr : ∀ i, dist (f i) (g i) ≤ D)
    (hc : ∀ j, dist (col f j) (col g j) ≤ D) :
    Thick S (mask g a) V K L := by
  constructor
  · intro J H hh hk
    exact Nat.le_of_add_le_add_right ((ht.rows J H hh hk).trans (nbr_loss V a J H (by omega) hc))
  · intro J H hh hk
    exact Nat.le_of_add_le_add_right ((ht.cols J H hh hk).trans
      (nbr_loss (f:=col f) (g:=col g) V a J H (by omega) hr))
  · intro J hJ
    exact (Nat.le_add_right _ _).trans (ht.elems J hJ)

/-- The positions of neighbours of e on a line of colour a. -/
def line (U : I → Prop) (V : I → Finset E) (e : E) :=
  univ.filter (fun j => U j ∧ e ∈ V j)

@[simp] lemma mem_line {U : I → Prop} {V : I → Finset E} {e : E} {i : I} :
    i ∈ line U V e ↔ U i ∧ e ∈ V i := by
  simp [line]

theorem line_loss {f g : I → A} (V : I → Finset E) (e : E) (a : A)
    {D : ℕ} (h : dist f g ≤ D) :
    (line (fun j => f j = a) V e).card ≤ (line (fun j => g j = a) V e).card + D := by
  have hs : line (fun j => f j = a) V e ⊆ line (fun j => g j = a) V e ∪
      univ.filter (fun i => f i ≠ g i) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_line.mp hi
    by_cases he : f i = g i
    · exact mem_union_left _ (mem_line.mpr ⟨he.symm.trans h1,h2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

lemma dist_comm (f g : I → A) : dist f g = dist g f := by
  unfold dist
  congr 1
  ext i
  simp [ne_comm]

end
end RotaSeries.P07.Positive
