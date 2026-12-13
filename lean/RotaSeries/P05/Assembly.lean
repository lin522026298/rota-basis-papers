module

public import RotaSeries.P05.AssemblySwitch

/-! Reassembling a column from its contracted parts. All graph maps keep
edge labels. Only connectivity and the total cell count are used, so a
separate acyclicity claim is unnecessary. -/
@[expose] public section
namespace RotaSeries.P05.Assembly

open Finset RotaSeries.Common RotaSeries.Common.FinMultigraph

variable {V E I P J : Type*}

/-- Each projected edge can be lifted between retained vertices in its
two fibres. The relation R is usually reachability in the actual column.
For local expansions it may include the temporary star edges. -/
def Lifts (D : FinMultigraph P J) (T : Finset J) (π : V → P) (live : V → Prop)
    (R : V → V → Prop) : Prop :=
  ∀ j ∈ T, ∃ u v, live u ∧ live v ∧ π u = D.src j ∧ π v = D.dst j ∧ R u v

/-- Lift any projected walk. Only fibres meeting the walk are needed. -/
theorem lift_projected (D : FinMultigraph P J) (T : Finset J)
    (π : V → P) (live : V → Prop) (R : V → V → Prop)
    (symm : ∀ {x y}, R x y → R y x)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (step : Lifts D T π live R)
    (inside : ∀ x y, live x → live y → π x = π y → R x y)
    {p q : P} (walk : D.Reachable T p q) :
    ∀ x y, live x → live y → π x = p → π y = q → R x y := by
  induction walk with
  | refl => exact fun x y hx hy h1 h2 => inside x y hx hy (h1.trans h2.symm)
  | tail _ hstep ih =>
    intro x y hx hy h1 h2
    obtain ⟨j,hj,h⟩ := hstep
    obtain ⟨u,v,hu,hv,hs,ht,hr⟩ := step j hj
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact trans (ih x u hx hu h1 (hs.trans ha))
        (trans hr (inside v y hv hy ((ht.trans hb).trans h2.symm)))
    · exact trans (ih x v hx hv h1 (ht.trans hb))
        (trans (symm hr) (inside u y hu hy ((hs.trans ha).trans h2.symm)))

/-- Each connector is present in the output with both original endpoints
retained. Endpoints can be named in either order because adjacency is
undirected. -/
def Connectors (G : FinMultigraph V E) (S : Finset E) (D : FinMultigraph P J)
    (T : Finset J) (π : V → P) (live : V → Prop) : Prop :=
  Lifts D T π live (G.Adj S)

theorem lift_connectors (G : FinMultigraph V E) (S : Finset E)
    (D : FinMultigraph P J) (T : Finset J)
    (π : V → P) (live : V → Prop)
    (steps : Connectors G S D T π live)
    (inside : ∀ x y, live x → live y → π x = π y → G.Reachable S x y)
    {x y : V} (hx : live x) (hy : live y)
    (h : D.Reachable T (π x) (π y)) : G.Reachable S x y := by
  have hl : Lifts D T π live (G.Reachable S) := by
    intro j hj
    obtain ⟨u,v,hu,hv,hs,ht,ha⟩ := steps j hj
    exact ⟨u,v,hu,hv,hs,ht,Reachable.single G ha⟩
  exact lift_projected D T π live (G.Reachable S) (Reachable.symm G) (Reachable.trans G)
    hl inside h x y hx hy rfl rfl

section Star

variable (G : FinMultigraph V E) (S : Finset E) (center : V) (leaf : V → Prop)

/-- Temporary local adjacency before replacing the artificial star. -/
def Augmented (x y : V) : Prop :=
  G.Adj S x y ∨ (x = center ∧ leaf y) ∨ (y = center ∧ leaf x)

def LocalPath (x y : V) : Prop := Relation.ReflTransGen (Augmented G S center leaf) x y

theorem local_symm {x y : V} (h : LocalPath G S center leaf x y) :
    LocalPath G S center leaf y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ?_) ih
    rcases hstep with ha|ha|ha
    · exact Or.inl (Adj.symm G ha)
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl ha)

/-- Undo the local contractions. The quotient tree provides paths
between classes, and each class is internally connected by the fixed
matching, the local leftovers, and possibly the artificial star. -/
theorem uncontract {Q F : Type*} (D : FinMultigraph Q F) (T : Finset F)
    (π : V → Q) (localV : V → Prop)
    (tree : D.IsConnected T)
    (steps : Lifts D T π localV (Augmented G S center leaf))
    (classes : ∀ x y, localV x → localV y → π x = π y → LocalPath G S center leaf x y)
    {x y : V} (hx : localV x) (hy : localV y) :
    LocalPath G S center leaf x y := by
  have lifts : Lifts D T π localV (LocalPath G S center leaf) := by
    intro j hj
    obtain ⟨u,v,hu,hv,hs,ht,ha⟩ := steps j hj
    exact ⟨u,v,hu,hv,hs,ht,Relation.ReflTransGen.single ha⟩
  exact lift_projected D T π localV (LocalPath G S center leaf) (local_symm G S center leaf)
    Relation.ReflTransGen.trans lifts classes (tree (π x) (π y)) x y hx hy rfl rfl

theorem substitute_star (paths : ∀ v, leaf v → G.Reachable S center v)
    {x y : V} (h : LocalPath G S center leaf x y) :
    G.Reachable S x y := by
  induction h with
  | refl => exact Reachable.refl G _ _
  | tail _ hstep ih =>
    apply Reachable.trans G ih
    rcases hstep with ha|⟨rfl,hy⟩|⟨rfl,hx⟩
    · exact Reachable.single G ha
    · exact paths _ hy
    · exact Reachable.symm G (paths _ hx)

variable (D : FinMultigraph P J) (T : Finset J) (π : V → P) (live : V → Prop)
    (active : P)

/-- Deleting the active part leaves a forest on the other parts. -/
def outside [DecidableEq P] (D : FinMultigraph P J) (T : Finset J) (active : P) :
    Finset J := T.filter (fun j => D.src j ≠ active ∧ D.dst j ≠ active)

/-- An extra edge ends at a parent in the same exterior component as the
attachment at the star centre. No common attachment is needed when the
star is empty. -/
def Routed [DecidableEq P] : Prop :=
  ∀ v, leaf v → ∃ a b, live a ∧ live b ∧ π a ≠ active ∧ π b ≠ active ∧
    G.Adj S center a ∧ G.Adj S b v ∧ D.Reachable (outside D T active) (π a) (π b)

theorem realize_star [DecidableEq P]
    (steps : Connectors G S D T π live)
    (inactive : ∀ x y, live x → live y → π x = π y → π x ≠ active → G.Reachable S x y)
    (route : Routed G S center leaf D T π live active) :
    ∀ v, leaf v → G.Reachable S center v := by
  let W := fun x => live x ∧ π x ≠ active
  have lift : Connectors G S D (outside D T active) π W := by
    intro j hj
    obtain ⟨ht,hs,hd⟩ := mem_filter.mp hj
    obtain ⟨u,w,hu,hw,h1,h2,ha⟩ := steps j ht
    exact ⟨u,w,⟨hu,fun h => hs (h1.symm.trans h)⟩,⟨hw,fun h => hd (h2.symm.trans h)⟩,
      h1,h2,ha⟩
  have same : ∀ x y, W x → W y → π x = π y → G.Reachable S x y :=
    fun x y hx hy h => inactive x y hx.1 hy.1 h hx.2
  intro v hv
  obtain ⟨a,b,ha,hb,ha',hb',hstart,hend,walk⟩ := route v hv
  exact Reachable.trans G (Reachable.single G hstart)
    (Reachable.trans G (lift_connectors G S D _ π W lift same
      (x := a) (y := b) ⟨ha,ha'⟩ ⟨hb,hb'⟩ walk) (Reachable.single G hend))

/-- Join the inactive parts, realize the star through the exterior
component, then attach the previously omitted children. When there is
no active star, take leaf to be empty and designate any part as active. -/
theorem assembled_connected [DecidableEq P]
    (connected : D.IsConnected T) (steps : Connectors G S D T π live)
    (inactive : ∀ x y, live x → live y → π x = π y → π x ≠ active → G.Reachable S x y)
    (route : Routed G S center leaf D T π live active)
    (localTree : ∀ x y, live x → live y → π x = active → π y = active →
      LocalPath G S center leaf x y)
    (children : ∀ x, ¬live x → ∃ y, live y ∧ G.Adj S x y) : G.IsConnected S := by
  have star := realize_star G S center leaf D T π live active steps inactive route
  have inside : ∀ x y, live x → live y → π x = π y → G.Reachable S x y := by
    intro x y hx hy h
    by_cases hxa : π x = active
    · exact substitute_star G S center leaf star (localTree x y hx hy hxa (h.symm.trans hxa))
    · exact inactive x y hx hy h hxa
  have parent : ∀ x, ∃ y, live y ∧ G.Reachable S x y := by
    intro x
    by_cases hx : live x
    · exact ⟨x,hx,Reachable.refl G S x⟩
    obtain ⟨y,hy,hxy⟩ := children x hx
    exact ⟨y,hy,Reachable.single G hxy⟩
  intro x y
  obtain ⟨u,hu,hxu⟩ := parent x
  obtain ⟨v,hv,hyv⟩ := parent y
  exact Reachable.trans G hxu (Reachable.trans G
    (lift_connectors G S D T π live steps inside hu hv (connected _ _)) (Reachable.symm G hyv))

end Star


/-- Data checked at the end of a column. One part can have temporary
star edges. All remaining parts are assembled internally. -/
structure Plan (G : FinMultigraph V E) (S : Finset E) (P J : Type*) [DecidableEq P] where
  D : FinMultigraph P J
  T : Finset J
  π : V → P
  live : V → Prop
  active : P
  center : V
  leaf : V → Prop
  connected : D.IsConnected T
  steps : Connectors G S D T π live
  inactive : ∀ x y, live x → live y → π x = π y → π x ≠ active → G.Reachable S x y
  route : Routed G S center leaf D T π live active
  localTree : ∀ x y, live x → live y → π x = active → π y = active →
    LocalPath G S center leaf x y
  children : ∀ x, ¬live x → ∃ y, live y ∧ G.Adj S x y

theorem Plan.connected_output [DecidableEq P] {G : FinMultigraph V E} {S : Finset E}
    (w : Plan G S P J) : G.IsConnected S :=
  assembled_connected G S w.center w.leaf w.D w.T w.π w.live w.active
    w.connected w.steps w.inactive w.route w.localTree w.children

variable {n : ℕ} [DecidableEq E]

def column (cell : Fin n → Fin n → E) (j : Fin n) :=
  univ.image (fun i => cell i j)

/-- Slots in a given row and occurrences in its original inventory are
in bijection, even when two distinct labels have equal endpoints. -/
theorem inventory_once (B : Fin n → Finset E) (cell : Fin n → Fin n → E)
    (hsize : ∀ i, (B i).card = n)
    (hrow : ∀ i, univ.image (cell i) = B i) :
    ∀ i e, e ∈ B i ↔ ∃! j, cell i j = e := by
  intro i e
  have hi : Function.Injective (cell i) := by
    have hc : (univ.image (cell i)).card = (univ : Finset (Fin n)).card := by
      rw [hrow,hsize,card_univ,Fintype.card_fin]
    exact fun a b h => card_image_iff.mp hc (mem_univ a) (mem_univ b) h
  rw [← hrow]
  constructor
  · intro he
    obtain ⟨j,_,hj⟩ := mem_image.mp he
    exact ⟨j,hj,fun k hk => hi (hk.trans hj.symm)⟩
  · rintro ⟨j,hj,_⟩
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩

theorem column_partition (B : Fin n → Finset E) (cell : Fin n → Fin n → E)
    (color : E → Fin n) (hcolor : ∀ i e, e ∈ B i → color e = i)
    (hsize : ∀ i, (B i).card = n)
    (hrow : ∀ i, univ.image (cell i) = B i) :
    (∀ j i, ∃! e, e ∈ column cell j ∧ color e = i) ∧
    (∀ e, (∃ i, e ∈ B i) ↔ ∃! j, e ∈ column cell j) := by
  have mem (i j : Fin n) : cell i j ∈ B i := by
    rw [← hrow i]
    exact mem_image_of_mem _ (mem_univ _)
  have hc (i j : Fin n) : color (cell i j) = i := hcolor i _ (mem i j)
  constructor
  · intro j i
    refine ⟨cell i j,⟨mem_image_of_mem _ (mem_univ _),hc _ _⟩,?_⟩
    rintro e ⟨he,h⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp he
    have heq : k = i := (hc k j).symm.trans h
    rw [heq]
  · intro e
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj,hu⟩ := (inventory_once B cell hsize hrow i e).mp hi
      refine ⟨j,mem_image.mpr ⟨i,mem_univ _,hj⟩,?_⟩
      intro k hk
      obtain ⟨a,_,ha⟩ := mem_image.mp hk
      have heq : a = i := (hc a k).symm.trans ((congrArg color ha).trans (hcolor i e hi))
      exact hu k (heq ▸ ha)
    · rintro ⟨j,hj,_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact ⟨i,mem i j⟩

/-- Deterministic conclusion of the column construction. An exact
inventory in each row and the expansion data for each column suffice.
This theorem does not assume that an output column is a tree. -/
theorem finish [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq P]
    (G : FinMultigraph V E) (B : Fin n → Finset E) (cell : Fin n → Fin n → E)
    (color : E → Fin n) (hcolor : ∀ i e, e ∈ B i → color e = i)
    (hr : Fintype.card V = n+1) (hsize : ∀ i, (B i).card = n)
    (hrow : ∀ i, univ.image (cell i) = B i)
    (plans : ∀ j, Plan G (column cell j) P J) :
    (∀ j, G.IsSpanningTree (column cell j)) ∧
    (∀ j i, ∃! e, e ∈ column cell j ∧ color e = i) ∧
    (∀ e, (∃ i, e ∈ B i) ↔ ∃! j, e ∈ column cell j) := by
  refine ⟨?_,column_partition B cell color hcolor hsize hrow⟩
  intro j
  exact (tree_column G (fun i => cell i j) (by simp [hr]) (plans j).connected_output).1

end RotaSeries.P05.Assembly
