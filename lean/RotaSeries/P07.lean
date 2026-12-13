module
public import RotaSeries.P07.Design
public import RotaSeries.Common.Multigraph
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

/-! Prescribed columns for random bases. Finite graph and occupancy arguments. -/
@[expose] public section
namespace RotaSeries.P07
open Finset RotaSeries.Common
open RotaSeries.Common.FinMultigraph

variable {V E : Type*} (G : FinMultigraph V E) [DecidableEq E]

def Incident (v : V) (e : E) := G.src e = v ∨ G.dst e = v

omit [DecidableEq E] in
private lemma eq_of_isolated {T : Finset E} {v w : V}
    (hiso : ∀ f ∈ T, ¬ Incident G v f) (h : G.Reachable T v w) : v = w := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨f,hf,hf'⟩ := hstep
    exact False.elim (hiso f hf
      (hf'.elim (fun e => Or.inl (e.1.trans ih.symm)) (fun e => Or.inr (e.2.trans ih.symm))))

/-- Extend any forest inside a connected set of edges to a spanning tree
inside the same set. -/
lemma extend_forest {T U : Finset E}
    (hT : G.IsForest T) (hU : G.IsConnected U) (htu : T ⊆ U) :
    ∃ R, T ⊆ R ∧ R ⊆ U ∧ G.IsSpanningTree R := by
  classical
  let D := U.powerset.filter (fun R => T ⊆ R ∧ G.IsForest R)
  obtain ⟨R,hr,hmax⟩ := exists_max_image D card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr htu,Subset.refl _,hT⟩⟩
  obtain ⟨hu,htr,hf⟩ := mem_filter.mp hr
  have hru := mem_powerset.mp hu
  have step : ∀ a ∈ U, G.Reachable R (G.src a) (G.dst a) := by
    intro a ha
    by_contra hn
    have hnot : a ∉ R := fun h => hn (Reachable.of_mem G h)
    have hI : insert a R ∈ D := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ha hru),htr.trans (subset_insert _ _),
       (isForest_insert_iff G hnot).mpr ⟨hf,hn⟩⟩
    have := hmax _ hI
    rw [card_insert_of_notMem hnot] at this
    omega
  refine ⟨R,htr,hru,?_,hf⟩
  intro a b
  have h := hU a b
  induction h with
  | refl => exact Reachable.refl G _ _
  | tail _ hstep ih =>
    refine Reachable.trans G ih ?_
    obtain ⟨f,hf',(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := hstep
    · exact step _ hf'
    · exact Reachable.symm G (step _ hf')

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- Swapping into a tree can always be charged to an incident edge at
either specified endpoint. Including unchanged trees gives a uniform
inverse bound by the degree. -/
theorem insert_incident {T : Finset E} (ht : G.IsSpanningTree T)
    {v : V} {e : E} (he : Incident G v e) :
    ∃ R : Finset E, G.IsSpanningTree R ∧ e ∈ R ∧
      ∃ f : E, Incident G v f ∧ insert f (R.erase e) = T := by
  classical
  by_cases h : e ∈ T
  · exact ⟨T,ht,h,e,he,insert_erase h⟩
  let A := T.filter (fun f => ¬ Incident G v f)
  have has : A ⊆ T := filter_subset _ _
  have hno : e ∉ A := fun ha => h (has ha)
  have hiso : ∀ f ∈ A, ¬ Incident G v f := fun _ hf => (mem_filter.mp hf).2
  have hn : ¬ G.Reachable A (G.src e) (G.dst e) := by
    intro hpath
    apply G.loopless e
    rcases he with rfl | rfl
    · exact eq_of_isolated G hiso hpath
    · exact (eq_of_isolated G hiso (Reachable.symm G hpath)).symm
  have hseed := (isForest_insert_iff G hno).mpr ⟨IsForest.subset G ht.2 has,hn⟩
  have hc : G.IsConnected (insert e T) :=
    fun a b => Reachable.mono G (subset_insert _ _) (ht.1 a b)
  obtain ⟨R,hr,hsub,hrt⟩ := extend_forest G hseed hc (insert_subset_insert e has)
  have her : e ∈ R := hr (mem_insert_self _ _)
  have heq : R.card = T.card := ((isSpanningTree_iff_isForest_card G R).mp hrt).2.trans
    ((isSpanningTree_iff_isForest_card G T).mp ht).2.symm
  have hnT : ¬ T ⊆ R := by
    intro htr
    exact h ((eq_of_subset_of_card_le htr heq.le).symm ▸ her)
  obtain ⟨f,hf,hfr⟩ := not_subset.mp hnT
  have hfv : Incident G v f := by
    by_contra hni
    exact hfr (hr (mem_insert_of_mem (mem_filter.mpr ⟨hf,hni⟩)))
  refine ⟨R,hrt,her,f,hfv,eq_of_subset_of_card_le (insert_subset hf ?_) ?_⟩
  · intro x hx
    obtain ⟨hne,hxr⟩ := mem_erase.mp hx
    exact (mem_insert.mp (hsub hxr)).resolve_left hne
  · rw [card_insert_of_notMem (fun ha => hfr (mem_of_mem_erase ha)),card_erase_add_one her,heq]

open scoped Classical in
/-- In the uniform law on spanning trees, each edge has inclusion
probability at least the reciprocal of the degree at either endpoint.
We state the inequality after clearing denominators. -/
theorem spanning_tree_marginal (H : Finset E) {v : V} {e : E}
    (he : Incident G v e) (heH : e ∈ H) :
    let trees := H.powerset.filter (fun T => G.IsSpanningTree T)
    trees.card ≤ (trees.filter (fun T => e ∈ T)).card *
      (H.filter (fun f => Incident G v f)).card := by
  classical
  intro trees
  let keep := trees.filter (fun T => e ∈ T)
  let edges := H.filter (fun f => Incident G v f)
  let pack := fun p : Finset E × E => insert p.2 (p.1.erase e)
  have sub : trees ⊆ (keep ×ˢ edges).image pack := by
    intro T hT
    have ht := mem_filter.mp hT
    have htH := mem_powerset.mp ht.1
    obtain ⟨R,hR,her,f,hf,eq⟩ := insert_incident G ht.2 he
    have hp : insert f (R.erase e) ⊆ H := eq.symm ▸ htH
    have hrH : R ⊆ H := by
      intro x hx
      by_cases hxe : x = e
      · exact hxe.symm ▸ heH
      exact hp (mem_insert_of_mem (mem_erase.mpr ⟨hxe,hx⟩))
    exact mem_image.mpr ⟨(R,f),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hrH,hR⟩,her⟩,
        mem_filter.mpr ⟨hp (mem_insert_self _ _),hf⟩⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_product _ _).le)


section SingletonObstruction
variable {n : ℕ}

/-- A singleton must occupy the unique intersection of its row with the
column prescribed that row. The entire inequality is deterministic and
holds for every permutation of the prescription. -/
theorem singleton_obstruction (row : Fin n → Finset E)
    (cell : Fin n → Fin n → E)
    (hrow : ∀ i, univ.image (cell i) = row i)
    (σ : Equiv.Perm (Fin n)) (single : Finset E)
    (hunique : ∀ e ∈ single, ∃! i, e ∈ row i) :
    single.card ≤
      ((univ : Finset (Fin n × Fin n)).filter
        (fun p => cell p.1 p.2 ∉ row (σ p.2))).card + n := by
  let bad := (univ : Finset (Fin n × Fin n)).filter
    (fun p => cell p.1 p.2 ∉ row (σ p.2))
  let diag := univ.image (fun j => (σ j,j))
  have hcov : single ⊆ (bad ∪ diag).image (fun p => cell p.1 p.2) := by
    intro e he
    obtain ⟨i,hi,hu⟩ := hunique e he
    rw [← hrow] at hi
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    refine mem_image.mpr ⟨(i,j), mem_union.mpr ?_,hj⟩
    by_cases h : cell i j ∈ row (σ j)
    · have heq : σ j = i := hu (σ j) (hj ▸ h)
      exact Or.inr (mem_image.mpr ⟨j,mem_univ _,Prod.ext heq rfl⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hd : diag.card ≤ n := card_image_le.trans (by simp)
  exact (card_le_card hcov).trans
    (card_image_le.trans ((card_union_le bad diag).trans (Nat.add_le_add_left hd _)))

end SingletonObstruction
end RotaSeries.P07

