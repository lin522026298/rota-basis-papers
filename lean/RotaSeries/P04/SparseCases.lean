module
public import RotaSeries.P04.Alternative
public import RotaSeries.P04.SparseMany
public import RotaSeries.P04.SparseSmall
public import RotaSeries.P04.ThreeColumns
public import RotaSeries.P04.Far

/-! # The three cases for a pair at maximum distance -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}
variable {β : Type*} [DecidableEq β] {v : α → β} {col : α → Fin m}

theorem Peak.three_cases {good : Finset α → Prop} (p : Peak F good C i j)
    (ctx : SparseContext F E good) (hm : r ≤ m) (absent : ∀ x ∈ E, ∃ k, x ∉ C k)
    (full : univ.biUnion C = E) :
    ∃ D, Peak F good D i j ∧ univ.biUnion D = E ∧
      ((∃ k, i ≠ k ∧ j ≠ k ∧ Disjoint (D i) (D j) ∧ D k = D j) ∨
       (∃ k t w, i ≠ k ∧ j ≠ k ∧ D i ∩ D j = {t} ∧
         w ∉ D i ∪ D j ∧ D k = sw (D i) t w) ∨
       (2 ≤ (D i ∩ D j).card ∧ (∀ k, k ≠ i → k ≠ j → (D i \ D k).card = 1) ∧
         ∃ w ∈ E, w ∉ D i ∪ D j)) := by
  by_cases h₀ : (C i ∩ C j).card = 0
  · obtain ⟨D,q,u,h⟩ := p.zero_case ctx hm full h₀
    exact ⟨D,q,u,Or.inl h⟩
  by_cases h₁ : (C i ∩ C j).card = 1
  · obtain ⟨D,q,u,h⟩ := p.one_case ctx absent full h₁
    exact ⟨D,q,u,Or.inr (Or.inl h)⟩
  obtain ⟨D,q,u,h⟩ := p.many_case ctx absent full (by omega)
  exact ⟨D,q,u,Or.inr (Or.inr h)⟩

/-- Exclude a maximal obstruction with the original labelled incidences. -/
theorem no_peak (α β : Type*) [DecidableEq α] [DecidableEq β] (m : ℕ) :
    ExcludePeak α β m := by
  intro E col v r G Z i j o p
  obtain ⟨D,q,_,h⟩ := p.three_cases o.ctx o.hr (o.absent p.solo.ok) (o.full p.solo.ok)
  rcases h with ⟨k,ik,jk,hd,he⟩|⟨k,t,w,ik,jk,ht,hw,hk⟩|⟨_,hn,hg⟩
  · exact ThreeColumns.disjoint_case o.ctx o.hv q.solo q.ne ik jk q.far hd he
  · exact ThreeColumns.single_case o.ctx o.hv q.solo q.ne ik jk q.far ht hw hk
  · exact Mobile.no_mobile o.ctx o.hv q.solo q.ne q.far hn hg

theorem sparse_rainbow (hc : ∀ i, (E.filter (fun x => col x = i)).card = r)
    (hr : r ≤ m) (hv : ∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i)))) :
    SparseGoal (directions E col v r) (E.image v) (rows E col v) :=
  reduce_universal (reduced_of_no_peak (no_peak α β m)) hc hr hv

open Matroid RotaSeries.Common.FinMatroid
attribute [local instance] restrictedFinite

/-- Theorem 1.2. U is the set of labelled occurrences, co is the input
colour, and w assigns to each occurrence its original matroid element.
The map π can in particular choose one representative of each parallel
class. The output columns retain the original labels. -/
theorem repeated_paving {M : Matroid α} [M.Finite] {U : Finset β}
    {co : β → Fin m} {w : β → α} {π : α → α}
    (hr : rank M ≤ m)
    (iw : ∀ i, Set.InjOn w (↑(U.filter (fun z => co z = i))))
    (hb : ∀ i, M.IsBase (↑((U.filter (fun z => co z = i)).image w) : Set α))
    (hπ : ∀ z ∈ U, π (w z) ∈ M.E ∧ M.closure {π (w z)} = M.closure {w z})
    (hp : P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α)) ∨
      P03.IsPaving (M ↾ (↑(U.image (π ∘ w)) : Set α))✶) :
    ∃ C, Layout U co (rank M) C ∧ ∀ j, M.IsBase (↑((C j).image w) : Set α) := by
  rcases repeated_alternative hr iw hb hπ hp with h|⟨E,col,v,r,G,Z,i,j,o,p⟩
  · exact h
  exact False.elim (no_peak β α m o p)

#print axioms no_peak
#print axioms sparse_rainbow
#print axioms repeated_paving

end RotaSeries.P04
