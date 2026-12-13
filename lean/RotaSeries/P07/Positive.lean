module
public import RotaSeries.P07.PositiveWeights

/-!
# A finite deterministic reduction for prescribed columns

Starting with one row-exact table, the main result `prescribe` repairs
the columns, constructs the three integral margins and the weights,
checks their perturbation estimates, then produces the array. Its
explicit design hypothesis is the triangle input of Section 2 with a
finite choice of thresholds. The proof of that input from Keevash's
theorem, and probabilistic generation of the initial table, are in the
paper.
-/

@[expose] public section
namespace RotaSeries.P07.Positive
open Finset
open scoped Classical
open RotaSeries.P07.Design
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E A : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [Fintype A] [DecidableEq A]

def edge (U : I → I → Prop) (i j : I) : ℤ := if U i j then 1 else 0
def member (V : I → Finset E) (i : I) (e : E) : ℤ := if e ∈ V i then 1 else 0

lemma edge_sum (g : I → I → A) (a : A) (i : I) :
    ∑ j, edge (mask g a) i j = (count (g i) a : ℤ) := by
  have he (j : I) (_ : j ∈ (univ : Finset I)) :
      edge (mask g a) i j = (if g i j = a then 1 else 0) := by
    by_cases h : g i j = a <;> simp [edge,mask,h]
  rw [sum_congr rfl he]
  simp [count]

lemma member_sum (V : I → Finset E) (i : I) :
    ∑ e, member V i e = ((V i).card : ℤ) := by
  simp [member]

/-- Integer coefficients may use any ambient triangle. The coefficient
sums on edges not in the graph are zero. Only active third-part labels
may occur in this lift. -/
def Integral (S : Finset E) (U : I → I → Prop) (V : I → Finset E) :=
  ∃ M : I → I → E → ℤ, Margins (edge U) (member V) (member V) M ∧
    ∀ i j e, e ∉ S → M i j e = 0

lemma integral_of_counts [Nonempty I] (g : I → I → A) (a : A)
    {S : Finset E} {V : I → Finset E}
    (hS : S.Nonempty) (hv : ∀ i, V i ⊆ S)
    (hr : ∀ i, count (g i) a = (V i).card)
    (hc : ∀ j, count (col g j) a = (V j).card) :
    Integral S (mask g a) V := by
  obtain ⟨e₀,he₀⟩ := hS
  have bal : Balanced (edge (mask g a)) (member V) (member V) := by
    refine ⟨?_,?_,fun _ => rfl⟩
    · intro i
      rw [edge_sum,member_sum,hr]
    · intro j
      change ∑ i, edge (mask (col g) a) j i = _
      rw [edge_sum,member_sum,hc]
  obtain ⟨M,h1,h2,h3⟩ := signed_lift (Classical.arbitrary I) (Classical.arbitrary I) e₀ bal
  let F := fun (i j : I) (e : E) =>
    if e ∈ S then M i j e + (if e = e₀ then ∑ f ∈ univ \ S, M i j f else 0) else 0
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro i j
    unfold F
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_ite_eq',
       ite_eq_left he₀,add_comm,sum_sdiff (subset_univ S),h1]
  · intro i e
    by_cases he : e ∈ S
    · have hz : (∑ j, ∑ f ∈ univ \ S, M i j f) = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro f hf
        rw [h2]
        have hno : f ∉ V i := fun hh => (mem_sdiff.mp hf).2 (hv i hh)
        simp [member,hno]
      by_cases he' : e = e₀
      · simp only [F,he',ite_eq_left he₀,ite_true,sum_add_distrib,h2,hz,add_zero]
      · simp [F,he',he,h2]
    · have hno : e ∉ V i := fun hh => he (hv i hh)
      simp [F,he,member,hno]
  · intro j e
    by_cases he : e ∈ S
    · have hz : (∑ i, ∑ f ∈ univ \ S, M i j f) = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro f hf
        rw [h3]
        have hno : f ∉ V j := fun hh => (mem_sdiff.mp hf).2 (hv j hh)
        simp [member,hno]
      by_cases he' : e = e₀
      · simp only [F,he',ite_eq_left he₀,ite_true,sum_add_distrib,h3,hz,add_zero]
      · simp [F,he',he,h3]
    · have hno : e ∉ V j := fun hh => he (hv j hh)
      simp [F,he,member,hno]
  · intro i j e he
    simp [F,he]

/-- External triangle decomposition input at fixed size. Here L is the
common-neighbour lower bound, M bounds the third part, and lo,hi are the
actual weight bounds (of order 1/n). Only the third part S is active.
This is the case of identical row-element and column-element incidence
in the paper. -/
def DesignInput (I E : Type*) [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (K L M : ℕ) (lo hi η : ℝ) : Prop :=
  ∀ (S : Finset E) (U : I → I → Prop) (V : I → Finset E),
    S.card ≤ M → (∀ i, V i ⊆ S) →
    Thick S U V K L → Integral S U V →
    (∃ W, Loads U V lo hi η W) →
    ∃ T, Decomposes U (fun i e => e ∈ V i) (fun j e => e ∈ V j) T

def carrier (χ : E → A) (a : A) : Finset E := univ.filter (fun e => χ e = a)
def slice (B : I → Finset E) (χ : E → A) (a : A) (i : I) : Finset E :=
  (B i).filter (fun e => χ e = a)

lemma slice_sub (B : I → Finset E) (χ : E → A) (a : A) (i : I) :
    slice B χ a i ⊆ carrier χ a := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩

/-- Finite input for a single class, checked on the initial table only. -/
structure Initial (B : I → Finset E) (χ : E → A) (f : I → I → A)
    (a : A) (w : E → ℝ) (K L M T : ℕ) (lo hi δ : ℝ) : Prop where
  upper : (carrier χ a).card ≤ M
  row : ∀ i, count (f i) a = (slice B χ a i).card
  thick : Thick (carrier χ a) (mask f a) (slice B χ a) K (L + K * T)
  weights : Weights (slice B χ a) w lo hi δ
  freqRow : Frequencies (mask f a) (slice B χ a) w δ
  freqCol : Frequencies (flip (mask f a)) (slice B χ a) w δ

variable {B : I → Finset E} {χ : E → A} {f g : I → I → A} {K L M T : ℕ}
    {lo hi δ : ℝ} {w : E → ℝ} {a : A} [Nonempty I]

theorem Initial.decompose (h : Initial B χ f a w K L M T lo hi δ)
    (input : DesignInput I E K L M lo hi (δ + (T + 1 : ℝ) * hi))
    (hr : ∀ i, count (g i) a = count (f i) a)
    (hc : ∀ j, count (col g j) a = count (f j) a)
    (dr : ∀ i, dist (f i) (g i) ≤ T) (dc : ∀ j, dist (col f j) (col g j) ≤ T) :
    ∃ D, Part B χ g a D := by
  have hsub := slice_sub B χ a
  have hs := (h.weights.size (Classical.arbitrary I)).mono (hsub _)
  have hint := integral_of_counts g a hs hsub (fun i => (hr i).trans (h.row i))
    (fun j => (hc j).trans (h.row j))
  obtain ⟨D,hD⟩ := input (carrier χ a) (mask g a) (slice B χ a) h.upper hsub
    (h.thick.transfer dr dc) hint ⟨_,h.weights.loads h.freqRow h.freqCol dr dc⟩
  unfold mask at hD
  exact ⟨D,by simpa only [Part,slice,mem_filter] using hD⟩

/-- From one random row-exact table satisfying local tests, repair all
column counts and produce a square with exactly prescribed rows and
columns. The only existential input besides the initial table is the
external design criterion. D,R bound the initial discrepancy and the
allowable row load, T bounds the final number of changes per line. -/
theorem prescribe {w : A → E → ℝ} (b : A) (D R : ℕ)
    (hD : ∀ j, err b (col f j) (f j) ≤ D)
    (hroom : ∀ j k, j ≠ k → ∀ a, a ≠ b →
      Fintype.card I * D < ((pairs f j k a b).card - D - D) * R)
    (ht : max D (R + 1) ≤ T)
    (h : ∀ a, Initial B χ f a (w a) K L M T lo hi δ)
    (input : DesignInput I E K L M lo hi (δ + (T + 1 : ℝ) * hi)) :
    ∃ x, Prescribed B x ∧ (∀ i, Function.Injective (x i)) ∧
      (∀ j, Function.Injective (fun i => x i j)) := by
  obtain ⟨g,hr,hc,dr,dc⟩ := correct f b D R hD hroom
  obtain ⟨x,hx,_,hin⟩ := classes_to_array χ g (B:=B)
    (fun a => (h a).decompose input (fun i => hr i a) (fun j => hc j a)
      (fun i => (dr i).trans ((le_max_right _ _).trans ht))
      (fun j => (dc j).trans ((le_max_left _ _).trans ht)))
  exact ⟨x,hx,hin⟩

end
end RotaSeries.P07.Positive
