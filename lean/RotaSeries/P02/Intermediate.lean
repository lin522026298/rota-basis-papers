module
public import RotaSeries.P02.Permutations

/-!
# Placing the intermediate symbols

Forbidden events are exactly the assignments using an occupied cell
and the collisions between two distinct symbols. A collision is a set
of two assignments, so the two orders describe the same event.
-/

@[expose] public section
namespace RotaSeries.P02.Permutations
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {I J : ι → Finset κ} {R : Finset κ} {block : κ → κ → Prop}

def single (e : ι) (i j : κ) : Event ι κ := {(e,i,j)}
def pair (e f : ι) (i j : κ) : Event ι κ := {(e,i,j),(f,i,j)}

def forbidden (I J : ι → Finset κ) (block : κ → κ → Prop) (A : Event ι κ) : Prop :=
  (∃ e i j, i ∈ I e ∧ j ∈ J e ∧ block i j ∧ A = single e i j) ∨
  (∃ e f i j, e ≠ f ∧ i ∈ I e ∧ i ∈ I f ∧ j ∈ J e ∧ j ∈ J f ∧ A = pair e f i j)

noncomputable def events (I J : ι → Finset κ) (block : κ → κ → Prop) :
    Finset (Event ι κ) := univ.filter (forbidden I J block)

def users (J : ι → Finset κ) (j : κ) : Finset ι :=
  univ.filter fun e => j ∈ J e

noncomputable def unitCost (I : ι → Finset κ) (e : ι) : ℝ :=
  ((I e).card : ℝ)⁻¹

lemma unit_nonneg (I : ι → Finset κ) (e : ι) : 0 ≤ unitCost I e := by
  unfold unitCost
  positivity

lemma prob_nonneg (I : ι → Finset κ) (A : Event ι κ) : 0 ≤ prob I A :=
  prod_nonneg fun _ _ => by positivity

@[simp] lemma prob_single (I : ι → Finset κ) (e : ι) (i j : κ) :
    prob I (single e i j) = unitCost I e := by simp [single,prob,unitCost]

lemma prob_pair (I : ι → Finset κ) {e f : ι} (h : e ≠ f) (i j : κ) :
    prob I (pair e f i j) = unitCost I e * unitCost I f := by
  simp [pair,prob,unitCost,h,mul_comm]

lemma pair_symm (e f : ι) (i j : κ) : pair e f i j = pair f e i j := by
  unfold pair
  exact pair_comm _ _

lemma cover_cost {γ : Type*} {W T : Finset (Event ι κ)}
    {K : Finset γ} {V : γ → Finset (Event ι κ)} (I : ι → Finset κ)
    (hc : ∀ A ∈ T, A ∈ W ∨ ∃ j ∈ K, A ∈ V j) :
    ∑ A ∈ T, prob I A ≤ (∑ A ∈ W, prob I A) + ∑ j ∈ K, ∑ A ∈ V j, prob I A := by
  have hs (U : Finset (Event ι κ)) :
      (∑ A ∈ T, if A ∈ U then prob I A else 0) ≤ ∑ A ∈ U, prob I A := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun A h => (mem_filter.mp h).2)
      (fun A _ _ => prob_nonneg I A)
  apply le_trans _ (add_le_add (hs W) (sum_le_sum (fun j _ => hs (V j))))
  rw [sum_comm (s:=K), ← sum_add_distrib]
  apply sum_le_sum
  intro A hA
  have hn (U : Finset (Event ι κ)) : 0 ≤ if A ∈ U then prob I A else 0 := by
    split
    · exact prob_nonneg _ _
    · exact le_rfl
  rcases hc A hA with hm | ⟨j,hj,hm⟩
  · rw [ite_eq_left hm]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _)
  · apply le_add_of_nonneg_of_le (hn _)
    simpa only [ite_eq_left hm] using single_le_sum (fun i (_ : i ∈ K) => hn (V i)) hj

lemma incidence_data {A : Event ι κ} (h : A ∈ events I J block) :
    A.Nonempty ∧ A.card ≤ 2 ∧ (∀ a ∈ A, a.2.1 ∈ I a.1) ∧
      Set.InjOn Prod.fst (A : Set (Entry ι κ)) := by
  rcases (mem_filter.mp h).2 with ⟨e,i,j,hi,_,_,rfl⟩ | ⟨e,f,i,j,hne,he,hf,_,_,rfl⟩
  · simp [single,hi]
  · refine ⟨by simp [pair], (card_insert_le _ _).trans (by simp), by simp [pair,he,hf], ?_⟩
    intro a ha b hb hab
    simp only [pair,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

lemma incident_shape {A : Event ι κ} {e : ι} {x : Sum κ κ}
    (h : A ∈ events I J block) (hplace : (e,x) ∈ places A) :
    ∃ i j, (x = .inl i ∨ x = .inr j) ∧ i ∈ I e ∧ j ∈ J e ∧
      ((block i j ∧ A = single e i j) ∨ ∃ f, e ≠ f ∧ i ∈ I f ∧ j ∈ J f ∧ A = pair e f i j) := by
  rcases (mem_filter.mp h).2 with ⟨a,i,j,hi,hj,hb,rfl⟩ | ⟨a,b,i,j,hne,h1,h2,h3,h4,rfl⟩
  · have ht : e = a ∧ (x = .inl i ∨ x = .inr j) := by
      simp [places,single,row,col] at hplace
      tauto
    obtain ⟨rfl,hx⟩ := ht
    exact ⟨i,j,hx,hi,hj,Or.inl ⟨hb,rfl⟩⟩
  · have ht : (e = a ∨ e = b) ∧ (x = .inl i ∨ x = .inr j) := by
      simp [places,pair,row,col] at hplace
      tauto
    rcases ht with ⟨rfl | rfl,hx⟩
    · exact ⟨i,j,hx,h1,h3,Or.inr ⟨b,hne,h2,h4,rfl⟩⟩
    · exact ⟨i,j,hx,h2,h4,Or.inr ⟨a,hne.symm,h1,h3,pair_symm _ _ _ _⟩⟩

lemma unit_small {e : ι} (h : 100 ≤ (I e).card) :
    unitCost I e ≤ 0.01 ∧ ((I e).card : ℝ) * unitCost I e = 1 := by
  have h' : (100:ℝ) ≤ (I e).card := by exact_mod_cast h
  unfold unitCost
  refine ⟨?_,mul_inv_cancel₀ (by linarith)⟩
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  linarith

lemma row_cost (e : ι) (i : κ) (hlarge : 100 ≤ (I e).card)
    (hc : (I e).card = (J e).card)
    (hR : ∀ i j, block i j → j ∈ R)
    (hsmall : ((J e ∩ R).card : ℝ) ≤ 0.03 * (I e).card + 1)
    (hk : ∀ j, ∑ f ∈ users J j, unitCost I f ≤ 0.0155) :
    ∑ A ∈ (events I J block).filter (fun A => (e,Sum.inl i) ∈ places A),
        prob I A ≤ 0.0555 := by
  let W := (J e ∩ R).image (fun j => single e i j)
  let V := fun j => ((users J j).erase e).image (fun f => pair e f i j)
  apply le_trans (cover_cost (W:=W) (K:=J e) (V:=V) I ?_)
  · have hu := unit_small hlarge
    have h1 : ∑ A ∈ W, prob I A ≤ 0.04 := by
      apply (sum_image_le_of_nonneg (fun A _ => prob_nonneg I A)).trans
      simp only [prob_single,sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hsmall (unit_nonneg I e),hu.1,hu.2]
    have h2 : ∑ j ∈ J e, ∑ A ∈ V j, prob I A ≤ 0.0155 := by
      apply le_trans (b:=∑ _j ∈ J e, unitCost I e * 0.0155)
      · apply sum_le_sum
        intro j _
        apply (sum_image_le_of_nonneg (fun A _ => prob_nonneg I A)).trans
        have hle : ∑ f ∈ (users J j).erase e, unitCost I f ≤ 0.0155 :=
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun f _ _ => unit_nonneg I f)).trans (hk j)
        apply le_trans _ (mul_le_mul_of_nonneg_left hle (unit_nonneg I e))
        rw [mul_sum]
        apply sum_le_sum
        intro f hf
        exact (prob_pair I (mem_erase.mp hf).1.symm i j).le
      · rw [sum_const,nsmul_eq_mul,← hc,← mul_assoc,hu.2,one_mul]
    linarith
  · intro A hA
    obtain ⟨he,hp⟩ := mem_filter.mp hA
    obtain ⟨k,j,hx,_,hj,h⟩ := incident_shape he hp
    simp at hx
    subst k
    rcases h with ⟨hb,rfl⟩ | ⟨f,hne,_,hf,rfl⟩
    · exact Or.inl (mem_image.mpr ⟨j,mem_inter.mpr ⟨hj,hR _ _ hb⟩,rfl⟩)
    · exact Or.inr ⟨j,hj,mem_image.mpr ⟨f,mem_erase.mpr ⟨hne.symm,
        mem_filter.mpr ⟨mem_univ _,hf⟩⟩,rfl⟩⟩

lemma col_cost (e : ι) (j : κ) (hlarge : ∀ f, 100 ≤ (I f).card)
    (hcol : ∀ i k j, block i j → block k j → i = k)
    (hk : ∀ j, ∑ f ∈ users J j, unitCost I f ≤ 0.0155) :
    ∑ A ∈ (events I J block).filter (fun A => (e,Sum.inr j) ∈ places A),
        prob I A ≤ 0.0555 := by
  let X := univ.filter (fun i => block i j)
  let W := X.image (fun i => single e i j)
  let V := fun f => (I e).image (fun i => pair e f i j)
  apply le_trans (cover_cost (W:=W) (K:=(users J j).erase e) (V:=V) I ?_)
  · have hu := unit_small (hlarge e)
    have h1 : ∑ A ∈ W, prob I A ≤ 0.01 := by
      apply (sum_image_le_of_nonneg (fun A _ => prob_nonneg I A)).trans
      simp only [prob_single,sum_const,nsmul_eq_mul]
      have hx : X.card ≤ 1 := card_le_one.mpr (fun i hi k hk =>
        hcol i k j (mem_filter.mp hi).2 (mem_filter.mp hk).2)
      have hx' : (X.card : ℝ) ≤ 1 := by exact_mod_cast hx
      exact (mul_le_of_le_one_left (unit_nonneg I e) hx').trans hu.1
    have h2 : ∑ f ∈ (users J j).erase e, ∑ A ∈ V f, prob I A ≤ 0.0155 := by
      apply le_trans (b:=∑ f ∈ (users J j).erase e, unitCost I f)
      · apply sum_le_sum
        intro f hf
        apply (sum_image_le_of_nonneg (fun A _ => prob_nonneg I A)).trans
        simp only [prob_pair I (mem_erase.mp hf).1.symm,sum_const,nsmul_eq_mul]
        rw [← mul_assoc,hu.2,one_mul]
      · exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          (fun f _ _ => unit_nonneg I f)).trans (hk j)
    linarith
  · intro A hA
    obtain ⟨he,hp⟩ := mem_filter.mp hA
    obtain ⟨i,k,hx,hi,_,h⟩ := incident_shape he hp
    simp at hx
    subst k
    rcases h with ⟨hb,rfl⟩ | ⟨f,hne,_,hf,rfl⟩
    · exact Or.inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩)
    · exact Or.inr ⟨f,mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨mem_univ _,hf⟩⟩,
        mem_image.mpr ⟨i,hi,rfl⟩⟩

/-- Paper 02, Lemma "inter". Each permutation restricts to a bijection
from a symbol's input rows to its prescribed columns. No cell is used
twice, and none of the previously occupied cells is used. -/
theorem lemma_inter
    (hc : ∀ e, (I e).card = (J e).card) (hlarge : ∀ e, 100 ≤ (I e).card)
    (hR : ∀ i j, block i j → j ∈ R)
    (hcol : ∀ i k j, block i j → block k j → i = k)
    (hsmall : ∀ e, ((J e ∩ R).card : ℝ) ≤ 0.03 * (I e).card + 1)
    (hk : ∀ j, ∑ f ∈ users J j, unitCost I f ≤ 0.0155) :
    ∃ σ : State ι κ,
      (∀ e, (I e).image (σ e) = J e) ∧
      (∀ e i, i ∈ I e → ¬ block i (σ e i)) ∧
      (∀ e f i, e ≠ f → i ∈ I e → i ∈ I f → σ e i ≠ σ f i) := by
  obtain ⟨σ,hv,hgood⟩ := permutation_avoidance (events I J block) hc
    (fun _ h => (incidence_data h).1)
    (fun _ h => (incidence_data h).2.1)
    (fun _ h => (incidence_data h).2.2.1)
    (fun _ h => (incidence_data h).2.2.2) (by
      rintro ⟨e,i|j⟩
      · exact row_cost e i (hlarge e) (hc e) hR (hsmall e) hk
      · exact col_cost e j hlarge hcol hk)
  refine ⟨σ,?_,?_,?_⟩
  · intro e
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact hv e i hi
    · rw [card_image_of_injective _ (σ e).injective, hc e]
  · intro e i hi hh
    have ha : single e i (σ e i) ∈ events I J block :=
      mem_filter.mpr ⟨mem_univ _,Or.inl ⟨e,i,σ e i,hi,hv e i hi,hh,rfl⟩⟩
    exact hgood _ ha (by simp [holds,single])
  · intro e f i hne he hf heq
    have hj : σ e i ∈ J f := heq.symm ▸ hv f i hf
    have ha : pair e f i (σ e i) ∈ events I J block :=
      mem_filter.mpr ⟨mem_univ _,Or.inr ⟨e,f,i,σ e i,hne,he,hf,hv e i he,hj,rfl⟩⟩
    exact hgood _ ha (by simp [holds,pair,heq])

end RotaSeries.P02.Permutations
