module
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RotaSeries.P05.Queries
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

/-! Uniform images of slots of a uniformly permuted edge set. -/
variable {E : Type*} [Fintype E] [DecidableEq E]

lemma relabel (S T : Finset E) (h : S.card = T.card) :
    ∃ π : Equiv.Perm E, S.image π = T := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact e.extendSubtype_mem _ hy
  · rw [card_image_of_injective _ e.extendSubtype.injective,h]

def fibre (S T : Finset E) := univ.filter (fun π : Equiv.Perm E => S.image π = T)

lemma fibre_card (S T U : Finset E) (h : T.card = U.card) :
    (fibre S T).card = (fibre S U).card := by
  obtain ⟨τ,hτ⟩ := relabel T U h
  subst U
  apply card_bij' (fun (π : Equiv.Perm E) _ => π.trans τ)
    (fun (π : Equiv.Perm E) _ => π.trans τ.symm)
  · intro π hπ
    exact mem_filter.mpr ⟨mem_univ _,by rw [← (mem_filter.mp hπ).2, image_image]; rfl⟩
  · intro π hπ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have eq : S.image (π.trans τ.symm) = (S.image π).image τ.symm := by
      rw [image_image]; rfl
    rw [eq,(mem_filter.mp hπ).2,image_image]
    simp
  · intro π _; ext x; simp
  · intro π _; ext x; simp

def sets (E : Type*) [Fintype E] (r : ℕ) := (univ : Finset E).powersetCard r

lemma block_fibres (S : Finset E) (v : Finset E → ℝ) :
    (∑ π : Equiv.Perm E, v (S.image π)) =
      ((fibre S S).card : ℝ) * ∑ t ∈ sets E S.card, v t := by
  have hs : ∀ π ∈ (univ : Finset (Equiv.Perm E)), S.image π ∈ sets E S.card :=
    fun π _ => mem_powersetCard.mpr ⟨subset_univ _,card_image_of_injective _ π.injective⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun π : Equiv.Perm E => S.image π) hs
    (fun π => v (S.image π)),mul_sum]
  apply sum_congr rfl
  intro t ht
  have he := fibre_card S t S (mem_powersetCard.mp ht).2
  rw [← he]
  change ∑ π ∈ fibre S t, v (S.image π) = _
  have hx (π : Equiv.Perm E) (hπ : π ∈ fibre S t) : v (S.image π) = v t :=
    congrArg v (mem_filter.mp hπ).2
  rw [sum_congr rfl hx,sum_const,nsmul_eq_mul]

def mean {X : Type*} (S : Finset X) (v : X → ℝ) :=
  (∑ x ∈ S, v x) / (S.card : ℝ)

/-- Any fixed block of a permutation, viewed as a set, has exactly the
uniform law on all subsets of the prescribed cardinality. -/
theorem image_uniform (S : Finset E) (v : Finset E → ℝ) :
    mean (univ : Finset (Equiv.Perm E)) (fun π => v (S.image π)) =
      mean (sets E S.card) v := by
  have h₁ : ((univ : Finset (Equiv.Perm E)).card:ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (univ_nonempty : (univ : Finset (Equiv.Perm E)).Nonempty)).ne'
  have h₂ : ((sets E S.card).card:ℝ) ≠ 0 := by
    have hs : S ∈ sets E S.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    exact_mod_cast (card_pos.mpr (show (sets E S.card).Nonempty from ⟨_,hs⟩)).ne'
  have hw := block_fibres S (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hw
  unfold mean
  rw [div_eq_div_iff h₁ h₂,block_fibres,hw]
  ring

end RotaSeries.P05.Queries
end
