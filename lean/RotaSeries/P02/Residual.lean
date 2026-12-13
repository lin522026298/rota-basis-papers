module
public import RotaSeries.P02.Placement

/-!
# The balanced dense graph before equalizing the three parts

The incidence graph of the remaining symbols is locally balanced, with
both degrees at each active vertex at least 0.99 n. This is a statement
about the graph on the original rows, columns and frequent symbols.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {β : Type*} [DecidableEq β] {M : Matroid β} [M.Finite] {n : ℕ}
    {B A : Fin n → Finset β} {D H : Finset β}

def used (B : Fin n → Finset β) (H : Finset β) (σ : β → Equiv.Perm (Fin n)) (i : Fin n) :=
  (B i ∩ H).image (fun e => σ e i)

lemma free_count {U H : Finset β} (hu : U.card = n) (hh : 10000 * H.card ≤ n)
    (f : β → Fin n) (hf : Set.InjOn f ((U ∩ H : Finset β) : Set β)) :
    (univ \ (U ∩ H).image f).card = (U \ H).card ∧ 99*n ≤ 100*(U \ H).card := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_image_of_injOn hf]
  have h := card_sdiff_add_card_inter U H
  have hle := card_le_card (show U ∩ H ⊆ H from inter_subset_right)
  omega

theorem residual_frequency (hn : 1000 ≤ n) (hr : rank M = n) (hs : ∀ i, B i ⊆ D)
    (hb : ∀ i, M.IsBase (B i : Set β)) (hfreq : 10000 * (low B D).card ≤ n) :
    let H := low B D
    ∃ A : Fin n → Finset β, ∃ σ : β → Equiv.Perm (Fin n),
      (∀ j, M.IsBase (A j : Set β) ∧ A j ⊆ D) ∧
      (∀ e, (requests B e).image (σ e) = requests A e) ∧
      (∀ e ∈ H, ∀ f ∈ H, ∀ i : Fin n, e ≠ f → e ∈ B i → f ∈ B i → σ e i ≠ σ f i) ∧
      (∀ i, (univ \ used B H σ i).card = (B i \ H).card ∧ 99*n ≤ 100*(B i \ H).card) ∧
      (∀ j, (univ.filter (fun i => j ∉ used B H σ i)).card = (A j \ H).card ∧
          99*n ≤ 100*(A j \ H).card) ∧
      (∀ e ∈ D \ H, (requests B e).card = (requests A e).card ∧
          99*n ≤ 100*(requests B e).card) := by
  obtain ⟨A,σ,ha,hσ,hp⟩ := partial_frequency hn hb hfreq
  let H := low B D
  have eq (e : β) (j : Fin n) : e ∈ A j ↔ e ∈ B ((σ e).symm j) := by
    rw [← requests_mem,← hσ,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      simpa using hi
    · intro he
      exact ⟨_,requests_mem.mpr he,(σ e).apply_symm_apply j⟩
  refine ⟨A,σ,fun j => ⟨ha j,fun e he => hs _ ((eq e j).mp he)⟩,hσ,hp,?_,?_,?_⟩
  · intro i
    apply free_count ((card_eq_rank_of_isBase (hb i)).trans hr) hfreq
    intro e he f hf heq
    obtain ⟨heB,heH⟩ := mem_inter.mp he
    obtain ⟨hfB,hfH⟩ := mem_inter.mp hf
    by_contra hne
    exact hp _ heH _ hfH i hne heB hfB heq
  · intro j
    let g := fun e => (σ e).symm j
    have heq : univ.filter (fun i => j ∉ used B H σ i) = univ \ (A j ∩ H).image g := by
      ext i
      rw [Finset.mem_filter, Finset.mem_sdiff]
      apply and_congr_right
      intro _
      apply not_congr
      constructor
      · intro h
        obtain ⟨e,he,heq⟩ := mem_image.mp h
        obtain ⟨heB,heH⟩ := mem_inter.mp he
        have hg : g e = i := (σ e).symm_apply_eq.mpr heq.symm
        exact mem_image.mpr ⟨e,mem_inter.mpr ⟨(eq e j).mpr (by change e ∈ B (g e); rw [hg]; exact heB),heH⟩,hg⟩
      · intro h
        obtain ⟨e,he,rfl⟩ := mem_image.mp h
        obtain ⟨heA,heH⟩ := mem_inter.mp he
        exact mem_image.mpr ⟨e,mem_inter.mpr ⟨(eq e j).mp heA,heH⟩,(σ e).apply_symm_apply j⟩
    rw [heq]
    apply free_count ((card_eq_rank_of_isBase (ha j)).trans hr) hfreq
    intro e he f hf h
    obtain ⟨heA,heH⟩ := mem_inter.mp he
    obtain ⟨hfA,hfH⟩ := mem_inter.mp hf
    change g e = g f at h
    by_contra hne
    apply hp _ heH _ hfH (g e) hne ((eq e j).mp heA) (by rw [h]; exact (eq f j).mp hfA)
    exact ((σ e).apply_symm_apply j).trans
      (show σ f (g e) = j by rw [h]; exact (σ f).apply_symm_apply j).symm
  · intro e he
    obtain ⟨heD,heH⟩ := mem_sdiff.mp he
    constructor
    · rw [← hσ,card_image_of_injective _ (σ e).injective]
    · exact le_of_not_gt (fun h => heH (mem_filter.mpr ⟨heD,h⟩))

end RotaSeries.P02
