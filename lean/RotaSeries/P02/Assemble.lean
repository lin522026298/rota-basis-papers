module
public import RotaSeries.P02.Completion

/-!
# Passing from triangles to the array of symbols

The low-frequency cells and the vacant cells partition the board.
Triangles cover the vacancies and the outstanding requests on both
sides. Each resulting row and column is checked bijectively.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset Tripartite
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
universe u

variable {β : Type u} [DecidableEq β] {M : Matroid β} [M.Finite] {n : ℕ}
    {B A : Fin n → Finset β} {D H : Finset β}

/-- A complete array preserving each input row bijectively. The row
index of each entry distinguishes all occurrences, even when the same
underlying matroid element occurs in more than one row. -/
def ArrayBases (M : Matroid β) (B : Fin n → Finset β) : Prop :=
  ∃ x : Fin n → Fin n → β,
    (∀ i, univ.image (x i) = B i ∧ Function.Injective (x i)) ∧
    (∀ j, M.IsBase (↑(univ.image fun i => x i j)) ∧ Function.Injective (fun i => x i j))

lemma inj_of_size {f : Fin n → β} {S : Finset β} (hs : S.card = n)
    (he : univ.image f = S) : Function.Injective f := by
  have hh : Set.InjOn f (univ : Finset (Fin n)) := card_image_iff.mp (by
    rw [he,hs,card_univ,Fintype.card_fin])
  exact fun i j h => hh (mem_univ i) (mem_univ j) h

lemma tile_array {σ : β → Equiv.Perm (Fin n)}
    (hr : rank M = n) (hb : ∀ i, M.IsBase (B i : Set β))
    (ha : ∀ j, M.IsBase (A j : Set β))
    (hσ : ∀ e, (requests B e).image (σ e) = requests A e)
    (hplace : ∀ e ∈ H, ∀ f ∈ H, ∀ i : Fin n, e ≠ f → e ∈ B i → f ∈ B i → σ e i ≠ σ f i)
    (ht : Tiled (vacant B H σ) (freeLabels A H) (fun e i => freeLabels B H i e)) :
    ArrayBases M B := by
  obtain ⟨T,tx,ty,tz⟩ := ht
  let U : Fin n → Fin n → β → Prop :=
    fun i j e => (e ∈ B i ∩ H ∧ σ e i = j) ∨ T i j e
  have occ (i j : Fin n) (e : β) (h : e ∈ B i ∩ H ∧ σ e i = j) :
      j ∈ used B H σ i := mem_image.mpr ⟨e,h⟩
  have hex (i j : Fin n) : ∃! e, U i j e := by
    by_cases ho : j ∈ used B H σ i
    · obtain ⟨e,he,heq⟩ := mem_image.mp ho
      refine ⟨e,Or.inl ⟨he,heq⟩,?_⟩
      rintro f (⟨hf,hfq⟩|ht)
      · obtain ⟨hfe,hfh⟩ := mem_inter.mp hf
        obtain ⟨hee,heh⟩ := mem_inter.mp he
        by_contra hn
        exact hplace _ hfh _ heh i hn hfe hee (hfq.trans heq.symm)
      · exact False.elim (tx.edge _ _ _ ht ho)
    · obtain ⟨e,he,huniq⟩ := tx.unique i j ho
      refine ⟨e,Or.inr he,?_⟩
      rintro f (hf|ht)
      · exact False.elim (ho (occ i j f hf))
      · exact huniq _ ht
  choose x hx huniq using hex
  have row (i : Fin n) : univ.image (x i) = B i := by
    ext e
    constructor
    · intro he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      rcases hx i j with ho|ht
      · exact (mem_inter.mp ho.1).1
      exact (mem_sdiff.mp (tz.edge _ _ _ ht)).1
    · intro he
      by_cases hh : e ∈ H
      · exact mem_image.mpr ⟨σ e i,mem_univ _,
          (huniq i _ _ (Or.inl ⟨mem_inter.mpr ⟨he,hh⟩,rfl⟩)).symm⟩
      · obtain ⟨j,hj,_⟩ := tz.unique e i (mem_sdiff.mpr ⟨he,hh⟩)
        exact mem_image.mpr ⟨j,mem_univ _,(huniq _ _ _ (Or.inr hj)).symm⟩
  have col (j : Fin n) : univ.image (fun i => x i j) = A j := by
    ext e
    constructor
    · intro he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      rcases hx i j with ho|ht
      · apply requests_mem.mp
        rw [← hσ]
        exact mem_image.mpr ⟨i,requests_mem.mpr (mem_inter.mp ho.1).1,ho.2⟩
      exact (mem_sdiff.mp (ty.edge _ _ _ ht)).1
    · intro he
      by_cases hh : e ∈ H
      · have hje := requests_mem.mpr he
        rw [← hσ] at hje
        obtain ⟨i,hi,hij⟩ := mem_image.mp hje
        exact mem_image.mpr ⟨i,mem_univ _,
          (huniq i j e (Or.inl ⟨mem_inter.mpr ⟨requests_mem.mp hi,hh⟩,hij⟩)).symm⟩
      · obtain ⟨i,hi,_⟩ := ty.unique j e (mem_sdiff.mpr ⟨he,hh⟩)
        exact mem_image.mpr ⟨i,mem_univ _,(huniq _ _ _ (Or.inr hi)).symm⟩
  refine ⟨x,fun i => ⟨row i,inj_of_size ((card_eq_rank_of_isBase (hb i)).trans hr) (row i)⟩,
    fun j => ⟨?_,inj_of_size ((card_eq_rank_of_isBase (ha j)).trans hr) (col j)⟩⟩
  rw [col]
  exact ha j

/-- The frequency criterion at the symbol level. The dependence on the
external threshold N is uniform in the matroid, support and bases. -/
theorem symbols_frequency {N : ℕ} (external : EqualDense.{u} N)
    (hn : 1000 ≤ n) (hN : 2*N ≤ n)
    (hr : rank M = n) (hs : ∀ i, B i ⊆ D)
    (hb : ∀ i, M.IsBase (B i : Set β)) (hf : 10000 * (low B D).card ≤ n) :
    ArrayBases M B := by
  obtain ⟨A,σ,ha,hσ,hp,hrow,hcol,hsym⟩ := residual_frequency hn hr hs hb hf
  have hc i := (card_eq_rank_of_isBase (hb i)).trans hr
  have hreg := residual_graph (H:=low B D) (B:=B) (A:=A) (σ:=σ)
    (fun i => ⟨hc i,hs i⟩)
    (fun j => ⟨(card_eq_rank_of_isBase (ha j).1).trans hr,(ha j).2⟩)
    hrow hcol hsym
  obtain ⟨hd,hk,_⟩ := density_margin (by omega) hs hc hf
  have he : (D \ low B D).card + (low B D).card = n + (D.card - n) := by
    have hs' : low B D ⊆ D := filter_subset _ _
    rw [card_sdiff_of_subset hs']
    have hle := card_le_card hs'
    omega
  have ht := complete_rectangular external hn hN hk hf he hreg
  exact tile_array hr hb (fun j => (ha j).1) hσ hp ht

end RotaSeries.P02
