module
public import RotaSeries.P07.PositiveHoles

/-!
# Completing a sparse partial square
-/
@[expose] public section
namespace RotaSeries.P07.Positive.Holes
open Finset
open scoped Classical
open RotaSeries.P07.Design
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E A : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Nonempty I]
variable {B : I → Finset E} {χ : E → A} {F : I → I → E → Prop}
    {f g : I → I → A} {w : A → E → ℝ} {a : A} {K L M T P : ℕ}
    {lo hi δ : ℝ}

def agrees (χ : E → A) (f : I → I → A) (F : I → I → E → Prop) :=
  ∀ i j e, F i j e → f i j = χ e

theorem in_class
    (h : Initial B χ f a (w a) K (L + K * P) M T lo hi δ)
    (input : DesignInput3 I E K L M lo hi (δ + (T + 1 : ℝ) * hi + 2 * P * hi))
    (hr : ∀ i, count (g i) a = count (f i) a)
    (hc : ∀ j, count (col g j) a = count (f j) a)
    (dr : ∀ i, dist (f i) (g i) ≤ T) (dc : ∀ j, dist (col f j) (col g j) ≤ T)
    (hv : Valid (fun _ _ => True) B F) (hp : Sparse F P) (hs : agrees χ g F) :
    ∃ D, Part B χ g a D ∧ ∀ i j e, F i j e → χ e = a → D i j e := by
  have hsub := slice_sub B χ a
  have hs' := (h.weights.size (Classical.arbitrary I)).mono (hsub _)
  have hint := integral_of_counts g a hs' hsub (fun i => (hr i).trans (h.row i))
    (fun j => (hc j).trans (h.row j))
  let G := fun i j e => F i j e ∧ χ e = a
  have hG : Valid (mask g a) (slice B χ a) G := by
    constructor
    · rintro i j e ⟨hf,he⟩
      obtain ⟨_,h1,h2⟩ := hv.sub i j e hf
      exact ⟨(hs i j e hf).trans he,mem_filter.mpr ⟨h1,he⟩,mem_filter.mpr ⟨h2,he⟩⟩
    · exact fun i j e t he ht => hv.cell i j e t he.1 ht.1
    · exact fun i j k e hj hk => hv.row i j k e hj.1 hk.1
    · exact fun i j k e hi hk => hv.col i j k e hi.1 hk.1
  obtain ⟨D,hD,he⟩ := extend_design input h.upper hsub (h.thick.transfer dr dc) hint
    (h.weights.loads h.freqRow h.freqCol dr dc) h.weights.pos h.weights.posHi
    hG (hp.mono fun _ _ _ h' => h'.1)
  unfold mask at hD
  exact ⟨D,by simpa only [Part,slice,mem_filter] using hD,
    fun i j e hf he' => he i j e ⟨hf,he'⟩⟩

theorem finish
    (h : ∀ a, Initial B χ f a (w a) K (L + K * P) M T lo hi δ)
    (input : DesignInput3 I E K L M lo hi (δ + (T + 1 : ℝ) * hi + 2 * P * hi))
    (hr : ∀ i a, count (g i) a = count (f i) a)
    (hc : ∀ j a, count (col g j) a = count (f j) a)
    (dr : ∀ i, dist (f i) (g i) ≤ T) (dc : ∀ j, dist (col f j) (col g j) ≤ T)
    (hv : Valid (fun _ _ => True) B F) (hp : Sparse F P) (hs : agrees χ g F) :
    ∃ x, Prescribed B x ∧ (∀ i, Function.Injective (x i)) ∧
      (∀ j, Function.Injective (fun i => x i j)) ∧ (∀ i j e, F i j e → x i j = e) := by
  choose D hD hF using (fun a => in_class (w:=w) (h a) input (fun i => hr i a)
    (fun j => hc j a) dr dc hv hp hs)
  obtain ⟨ht,_⟩ := merge hD
  obtain ⟨x,hx,hT,h1,h2⟩ := to_array ht
  exact ⟨x,hx,h1,h2,fun i j e he => (hT i j e).mp ⟨χ e,hF _ i j e he rfl⟩⟩

/-- The initial table already fits the locked classes. No other entries
are prescribed. Only free pairs are used in the correction. -/
theorem prescribe_protected (b : A) (D R : ℕ)
    (hD : ∀ j, err b (col f j) (f j) ≤ D)
    (hroom : ∀ j k, j ≠ k → ∀ a, a ≠ b →
      Fintype.card I * D < ((freePairs (colCell F) f j k a b).card - D - D) * R)
    (ht : max D (R + 1) ≤ T)
    (h : ∀ a, Initial B χ f a (w a) K (L + K * P) M T lo hi δ)
    (input : DesignInput3 I E K L M lo hi (δ + (T + 1 : ℝ) * hi + 2 * P * hi))
    (hv : Valid (fun _ _ => True) B F) (hp : Sparse F P) (hs : agrees χ f F) :
    ∃ x, Prescribed B x ∧ (∀ i, Function.Injective (x i)) ∧
      (∀ j, Function.Injective (fun i => x i j)) ∧ (∀ i j e, F i j e → x i j = e) := by
  obtain ⟨g,hr,hc,dr,dc,hl⟩ := correct_protected (colCell F) f b D R hD hroom
  refine finish h input hr hc (fun i => (dr i).trans ((le_max_right _ _).trans ht))
    (fun j => (dc j).trans ((le_max_left _ _).trans ht)) hv hp ?_
  exact fun i j e he => (hl j i (mem_occupied.mpr ⟨e,he⟩)).trans (hs i j e he)

end
end RotaSeries.P07.Positive.Holes
