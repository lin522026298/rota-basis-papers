module
public import RotaSeries.P04.Complements
public import RotaSeries.P04.Hyperplanes

/-! # Near-decompositions for paving matroids and their duals -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

open Matroid RotaSeries.Common.FinMatroid
variable {M : Matroid α} [M.Finite] {B : Fin m → Finset α} {F : Switching α m r}

def NearBases (M : Matroid α) (C : Fin m → Finset α) : Prop :=
  ∀ i, ¬ M.IsBase (C i : Set α) →
    (∀ j, j ≠ i → M.IsBase (C j : Set α)) ∧ ∃ j, 3 ≤ (C j \ C i).card

lemma Balanced.paving_near (l : Balanced F E B)
    (hp : P03.IsPaving M) (hE : M.E = (E : Set α)) (hr : rank M = r)
    (hb : ∀ i, M.IsBase (B i : Set α)) :
    ∃ C, F.legal C ∧ NearBases M C := by
  subst r
  obtain ⟨A,ha,hg⟩ := paving_cuts hp hE
  have hs : Supply F A := l.supply (fun i =>
    (hg _ (l.inB i) (card_eq_rank_of_isBase (hb i))).mpr (hb i))
  obtain ⟨D,ld⟩ := min_support A l.init
  have he (i) := hg _ (l.inside ld.ok i) (F.size ld.ok i)
  refine ⟨D,ld.ok,fun i hbad => ?_⟩
  obtain ⟨H,hH⟩ : ∃ H, A.Bad (D i) H := by
    by_contra hn
    exact hbad ((he i).mp (Cuts.good_of_not_bad hn))
  obtain ⟨j,hj⟩ := ld.slack hs hH
  have hij : i ≠ j := by rintro rfl;have := hH.high;omega
  exact ⟨fun k h => (he k).mp (ld.near ha hs hH _ h),
    j,ld.far ha hH hij (ld.away ha hH hj).1⟩

omit [M.Finite] in
lemma dual_complement (hE : M.E = (E : Set α)) (h : X ⊆ E) :
    M✶.IsBase (↑(E \ X : Finset α) : Set α) ↔ M.IsBase (X : Set α) := by
  rw [Matroid.dual_isBase_iff (show (↑(E \ X : Finset α) : Set α) ⊆ M.E by
    rw [hE];exact coe_subset.mpr sdiff_subset),hE,coe_sdiff,Set.sdiff_sdiff_cancel_left (coe_subset.mpr h)]

lemma dual_rank_card (hE : M.E = (E : Set α)) : rank M✶ = E.card - rank M := by
  obtain ⟨T,hT⟩ := M.exists_isBase
  let X := (M.ground_finite.subset hT.subset_ground).toFinset
  have hX : M.IsBase (X : Set α) := by
    rw [show (X : Set α) = T from Set.Finite.coe_toFinset _];exact hT
  have hx : X ⊆ E := coe_subset.mp (by rw [← hE];exact hX.subset_ground)
  rw [← card_eq_rank_of_isBase ((dual_complement hE hx).mpr hX),card_sdiff_of_subset hx,
    card_eq_rank_of_isBase hX]

theorem Balanced.near (l : Balanced F E B)
    (hp : P03.IsPaving M ∨ P03.IsPaving M✶) (hE : M.E = (E : Set α))
    (hr : rank M = r) (hb : ∀ i, M.IsBase (B i : Set α)) :
    ∃ C, F.legal C ∧ NearBases M C := by
  rcases hp with h|h
  · exact l.paving_near h hE hr hb
  have hu : rank M✶ = E.card - r := by rw [dual_rank_card hE,hr]
  obtain ⟨_,⟨D,hd,rfl⟩,hn⟩ := l.dual.paving_near h hE hu
    (fun i => (dual_complement hE (l.inB i)).mpr (hb i))
  refine ⟨D,hd,fun i hi => ?_⟩
  obtain ⟨hgood,j,hj⟩ := hn i (fun h => hi ((dual_complement hE (l.inside hd i)).mp h))
  refine ⟨fun k hk => (dual_complement hE (l.inside hd k)).mp (hgood k hk),j,?_⟩
  dsimp only at hj
  have eq : (E \ D j) \ (E \ D i) = D i \ D j := by
    ext x
    have h : x ∈ D i → x ∈ E := fun h => l.inside hd i h
    simp only [mem_sdiff];tauto
  rw [eq,card_sdiff,F.size hd,inter_comm] at hj
  rw [card_sdiff,F.size hd]
  exact hj

omit [M.Finite] in
theorem NearBases.small (h : NearBases M C) (inside : ∀ i, C i ⊆ E)
    (hsize : ∀ i, (C i).card = r) (hl : r ≤ 2 ∨ E.card ≤ r+2) :
    ∀ i, M.IsBase (C i : Set α) := by
  intro i
  by_contra hn
  obtain ⟨_,j,hj⟩ := h i hn
  have h₁ := card_le_card (show C j \ C i ⊆ C j from sdiff_subset)
  have h₂ := card_le_card (show C j \ C i ⊆ E \ C i from
    sdiff_subset_sdiff (inside j) (Subset.refl _))
  rw [hsize] at h₁
  rw [card_sdiff_of_subset (inside i),hsize] at h₂
  omega
end RotaSeries.P04
