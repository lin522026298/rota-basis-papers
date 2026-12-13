module
public import RotaSeries.P10.Global
public import RotaSeries.P10.Product
public import RotaSeries.P10.Connectivity
public import RotaSeries.P10.Flats

/-! # When removable bases form a matroid

Use the connected-minor description of flacets. No convex geometry
or excluded-minor characterization is assumed in the proof. -/
@[expose] public section
namespace RotaSeries.P10
open Finset Matroid RotaSeries.Common.FinMatroid
universe u v
variable {α : Type u} [DecidableEq α] {M : Matroid α} [M.Finite] {E : Finset α}

/-- A flacet in a component is a nonempty proper flat whose restriction
and contraction are both connected. Singleton splits cause no obstruction. -/
def CompatibleFlacets (M : Matroid α) [M.Finite] : Prop :=
  ∀ D ∈ components M, ∀ A ∈ cuts (M ↾ (D : Set α)) D,
    (M ↾ (D : Set α)).IsFlat (A : Set α) →
      ∀ B ∈ cuts (M ↾ (D : Set α)) D, (M ↾ (D : Set α)).IsFlat (B : Set α) →
        Compatible D A B

theorem coherent_iff : Coherent M ↔ CompatibleFlacets M := by
  refine ⟨fun h D d A a _ B b _ => h D d A a B b, ?_⟩
  intro h D d
  let : (M ↾ (D : Set α)).Finite := finite_restrict _ D.finite_toSet
  exact flat_compatible rfl (h D d)

theorem corners_for_cuts (he : (E : Set α) = M.E) :
    ∀ A ∈ cuts M E, Corners E (fun B => M.IsBase (B : Set α)) A (rk M A) := by
  intro A ha
  obtain ⟨a,_,_,hl,hr⟩ := mem_cuts.mp ha
  let : (M ↾ (A : Set α)).Finite := finite_restrict _ A.finite_toSet
  exact corners_of_minors he a (circuit_of_no_sep hl) (circuit_of_no_sep hr)

/-- Width two needs only two distinguishable labels per element. -/
theorem test_iff (he : (E : Set α) = M.E) :
    WidthTwo E (fun B => M.IsBase (B : Set α)) ↔ CompatibleFlacets M := by
  rw [← coherent_iff]
  constructor
  · intro h D hd
    let : (M ↾ (D : Set α)).Finite := finite_restrict _ D.finite_toSet
    have t := width_two_restrict he (components_isSeparator hd) h
    exact test_implies_compatible (rank_presentation rfl (component_no_sep hd))
      (fun _ a => (mem_cuts.mp a).1) (corners_for_cuts rfl) t
  intro h S hs hp
  obtain ⟨K,hk,rep⟩ := global_presentation he h
  exact all_labels rep hk hs 1 hp

/-- The forward implication works in any universe of labels. -/
theorem removable_bases (he : (E : Set α) = M.E) (h : CompatibleFlacets M)
    {β : Type v} [DecidableEq β] {S : Finset β} {π : β → α} (hs : ∀ x ∈ S, π x ∈ E)
    (m : ℕ) (hp : Packs (Lift S π (fun B => M.IsBase (B : Set α))) (m+1) S) :
    Realized S (Removable (Lift S π (fun B => M.IsBase (B : Set α))) m S) := by
  obtain ⟨K,hk,rep⟩ := global_presentation he (coherent_iff.mpr h)
  exact all_labels rep hk hs m hp

/-- Main criterion. The number of bases is m + 1, so m = 0 is allowed. -/
theorem criterion (he : (E : Set α) = M.E) :
    (∀ (β : Type u) [DecidableEq β] (S : Finset β) (π : β → α), (∀ x ∈ S, π x ∈ E) →
      ∀ m : ℕ, Packs (Lift S π (fun B => M.IsBase (B : Set α))) (m+1) S →
      Realized S (Removable (Lift S π (fun B => M.IsBase (B : Set α))) m S)) ↔
    CompatibleFlacets M := by
  constructor
  · intro h
    exact (test_iff he).mp (fun S hs hp => h (α × Bool) S Prod.fst hs 1 hp)
  intro h β _ S π hs m hp
  exact removable_bases he h hs m hp

/-- Simultaneously balance a second, independently prescribed laminar family. -/
theorem balance (he : (E : Set α) = M.E) (h : CompatibleFlacets M)
    {β : Type v} [DecidableEq β] {S : Finset β} {π : β → α} (hs : ∀ x ∈ S, π x ∈ E)
    {H : Finset (Finset β)} (hH : Nested H) (hHE : ∀ U ∈ H, U ⊆ S)
    (m : ℕ) (hp : Packs (Lift S π (fun B => M.IsBase (B : Set α))) (m+1) S) :
    Packs (fun P => Lift S π (fun B => M.IsBase (B : Set α)) P ∧
      ∀ U ∈ H, U.card / (m+1) ≤ (P ∩ U).card ∧
      (P ∩ U).card ≤ (U.card+m)/(m+1)) (m+1) S := by
  obtain ⟨K,hk,rep⟩ := global_presentation he (coherent_iff.mpr h)
  exact balance_labels rep hk hs hH hHE m hp
end RotaSeries.P10
