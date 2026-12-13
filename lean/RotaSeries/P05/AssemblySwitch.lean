module

public import RotaSeries.Common.Multigraph
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-! Deterministic assembly of the reserved switches. -/
@[expose] public section
namespace RotaSeries.P05.Assembly

open Finset RotaSeries.Common RotaSeries.Common.FinMultigraph

variable {V E I L : Type*} {m n : ℕ}


/-- Slot zero is the final column. The remaining m slots are switches in
early columns. Extracting q leaves the other entries in their old order. -/
def release (q : Fin (m+1)) : Fin (m+1) → Fin (m+1) :=
  Fin.cons (α := fun _ => Fin (m+1)) q q.succAbove

@[simp] theorem release_zero (q : Fin (m+1)) : release q 0 = q := Fin.cons_zero _ _

@[simp] theorem release_succ (q : Fin (m+1)) (j : Fin m) :
    release q j.succ = q.succAbove j := Fin.cons_succ _ _ _

theorem release_bijective (q : Fin (m+1)) : Function.Bijective (release q) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases with
  | zero => simp [Fin.succAbove_ne]
  | succ j => simp [Ne.symm (Fin.succAbove_ne q j)]

/-- All lists may be reserved independently. No occurrence changes
lists, and each labelled index is used exactly once. -/
theorem all_releases (choice : L → Fin (m+1)) :
    Function.Bijective (fun p : L × Fin (m+1) => (p.1,release (choice p.1) p.2)) := by
  constructor
  · rintro ⟨l,i⟩ ⟨k,j⟩ h
    obtain ⟨rfl,hij⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((release_bijective _).1 hij)
  · rintro ⟨l,i⟩
    obtain ⟨j,hj⟩ := (release_bijective (choice l)).2 i
    exact ⟨(l,j),Prod.ext rfl hj⟩

/-- The first q switches take their predecessor, and all later switches
keep their initial edge. -/
theorem switch_index (q : Fin (m+1)) (j : Fin m) :
    release q j.succ = if j.castSucc < q then j.castSucc else j.succ := by
  rw [release_succ]
  split
  · exact Fin.succAbove_of_castSucc_lt _ _ (by assumption)
  · exact Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt (by assumption))

section
variable (G : FinMultigraph V E)

/-- Each edge in an old connected set can be simulated by a path in
the new set. The simulation need not be injective. -/
theorem lift_walk {S T : Finset E} {u v : V}
    (hs : ∀ e ∈ S, G.Reachable T (G.src e) (G.dst e))
    (h : G.Reachable S u v) : G.Reachable T u v := by
  induction h with
  | refl => exact Reachable.refl G _ _
  | tail _ hstep ih =>
    apply Reachable.trans G ih
    obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hstep
    · exact hs e he
    · exact Reachable.symm G (hs e he)

/-- The two pairs of ends are linked by frozen paths, in either
orientation. An endpoint shared by the two edges needs a trivial path. -/
def Linked (F : Finset E) (e f : E) : Prop :=
  (G.Reachable F (G.src e) (G.src f) ∧ G.Reachable F (G.dst e) (G.dst f)) ∨
  (G.Reachable F (G.src e) (G.dst f) ∧ G.Reachable F (G.dst e) (G.src f))

theorem exchange {F T : Finset E} {e f : E}
    (h : Linked G F e f) (hF : F ⊆ T) (hf : f ∈ T) :
    G.Reachable T (G.src e) (G.dst e) := by
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Reachable.trans G (Reachable.mono G hF hu) (Reachable.trans G
      (Reachable.of_mem G hf) (Reachable.symm G (Reachable.mono G hF hv)))
  · exact Reachable.trans G (Reachable.mono G hF hu) (Reachable.trans G
      (Reachable.symm G (Reachable.of_mem G hf)) (Reachable.symm G (Reachable.mono G hF hv)))

variable [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq E]

theorem tree_of_upper {T : Finset E} (h : G.IsConnected T)
    (hc : T.card ≤ Fintype.card V - 1) : G.IsSpanningTree T := by
  apply (isSpanningTree_iff_isConnected_card G T).mpr
  have hl := card_le_numComp_add_card G T
  rw [(numComp_eq_one_iff_isConnected G T).mpr h] at hl
  exact ⟨h,by omega⟩

/-- A full connected column of rank-many cells is a tree and cannot
repeat an edge label. -/
theorem tree_column [Fintype I] (x : I → E) (hr : Fintype.card I = Fintype.card V - 1)
    (hc : G.IsConnected (univ.image x)) :
    G.IsSpanningTree (univ.image x) ∧ Function.Injective x := by
  have ht := tree_of_upper G hc (card_image_le.trans (by rw [card_univ,hr]))
  have heq := ((isSpanningTree_iff_isConnected_card G _).mp ht).2
  rw [← hr,← card_univ] at heq
  exact ⟨ht,fun _ _ h => card_image_iff.mp heq (mem_univ _) (mem_univ _) h⟩

end

/-- Each cell is fixed, or is the specified switch of the given list. -/
def fill (fixed : I → E) (slot : I → Option (L × Fin m))
    (lists : L → Fin (m+1) → E) (choice : L → Fin (m+1)) (i : I) : E :=
  match slot i with
  | none => fixed i
  | some (l,j) => lists l (release (choice l) j.succ)

/-- Unused switches point at the second edge of their pair. -/
theorem installed {fixed : I → E} {slot : I → Option (L × Fin m)}
    {lists : L → Fin (m+1) → E} {i : I} {l : L} {j : Fin m}
    (h : slot i = some (l,j)) :
    fill fixed slot lists (fun _ => 0) i = lists l j.succ := by
  simp [fill,h]

variable [Fintype I] [DecidableEq E]

def frozen (fixed : I → E) (slot : I → Option (L × Fin m)) : Finset E :=
  (univ.filter (fun i => slot i = none)).image fixed

theorem frozen_subset (fixed : I → E) (slot : I → Option (L × Fin m))
    (lists : L → Fin (m+1) → E) (choice : L → Fin (m+1)) :
    frozen fixed slot ⊆ univ.image (fill fixed slot lists choice) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨i,mem_univ _,by simp [fill,(mem_filter.mp hi).2]⟩

/-- Simultaneous choices for every reserved list preserve the entire
early column. Paths witnessing Linked are required only among the
permanently fixed cells. -/
theorem early_column [Fintype V] [DecidableEq V] [Nonempty V] (G : FinMultigraph V E)
    (fixed : I → E) (slot : I → Option (L × Fin m)) (lists : L → Fin (m+1) → E)
    (hr : Fintype.card I = Fintype.card V - 1)
    (hc : G.IsConnected (univ.image (fill fixed slot lists (fun _ => 0))))
    (hs : ∀ i l j, slot i = some (l,j) →
      Linked G (frozen fixed slot) (lists l j.succ) (lists l j.castSucc))
    (choice : L → Fin (m+1)) :
    G.IsSpanningTree (univ.image (fill fixed slot lists choice)) ∧
    Function.Injective (fill fixed slot lists choice) := by
  apply tree_column G _ hr
  intro u v
  apply lift_walk G _ (hc u v)
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have hm := mem_image_of_mem (fill fixed slot lists choice) (mem_univ i)
  cases hx : slot i with
  | none =>
    apply Reachable.of_mem
    simpa only [fill,hx] using hm
  | some y =>
    obtain ⟨l,j⟩ := y
    rw [installed hx]
    simp only [fill,hx,switch_index] at hm
    split at hm
    · exact exchange G (hs i l j hx) (frozen_subset fixed slot lists choice) hm
    · exact Reachable.of_mem G hm

end RotaSeries.P05.Assembly
