module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# Finite Loopless Multigraphs: Forests, Spanning Trees, Contraction, and Common Bridges

Shared foundational API for graphic matroid formalizations in the Rota Series
(`P05`, `P07`, `P08`, `P09`). Parallel edges are represented by distinct elements
of the edge type `E`, so edge labels are preserved faithfully throughout.
-/

@[expose] public section

namespace RotaSeries.Common

/-- A finite (or arbitrary) loopless undirected multigraph with labelled edges `E`
and vertex set `V`. Parallel edges are distinct elements of `E` sharing the same
unordered pair `{src e, dst e}`. -/
structure FinMultigraph (V E : Type*) where
  src : E → V
  dst : E → V
  loopless : ∀ e : E, src e ≠ dst e

namespace FinMultigraph

variable {V E : Type*} (G : FinMultigraph V E)

/-- Undirected adjacency along edges in `S`. -/
def Adj (S : Finset E) (u v : V) : Prop :=
  ∃ e ∈ S, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

lemma Adj.symm {S : Finset E} {u v : V} (h : G.Adj S u v) : G.Adj S v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma Adj.mono {S T : Finset E} (hST : S ⊆ T) {u v : V} (h : G.Adj S u v) : G.Adj T u v := by
  rcases h with ⟨e, he, h'⟩
  exact ⟨e, hST he, h'⟩

/-- Reachability (connectivity) using edges in `S`. -/
def Reachable (S : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (G.Adj S) u v

lemma Reachable.refl (S : Finset E) (u : V) : G.Reachable S u u :=
  Relation.ReflTransGen.refl

lemma Reachable.single {S : Finset E} {u v : V} (h : G.Adj S u v) : G.Reachable S u v :=
  Relation.ReflTransGen.single h

lemma Reachable.of_mem {S : Finset E} {e : E} (he : e ∈ S) :
    G.Reachable S (G.src e) (G.dst e) :=
  Reachable.single G ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma Reachable.trans {S : Finset E} {u v w : V}
    (h1 : G.Reachable S u v) (h2 : G.Reachable S v w) : G.Reachable S u w :=
  Relation.ReflTransGen.trans h1 h2

lemma Reachable.symm {S : Finset E} {u v : V} (h : G.Reachable S u v) : G.Reachable S v u := by
  induction h with
  | refl => exact Reachable.refl G S u
  | tail _ hab ih => exact (Reachable.single G (Adj.symm G hab)).trans G ih

lemma Reachable.mono {S T : Finset E} (hST : S ⊆ T) {u v : V}
    (h : G.Reachable S u v) : G.Reachable T u v := by
  induction h with
  | refl => exact Reachable.refl G T u
  | tail _ hab ih => exact ih.trans G (Reachable.single G (Adj.mono G hST hab))

/-- An edge subset `S` spans `V` (is connected on `V`). -/
def IsConnected (S : Finset E) : Prop :=
  ∀ u v : V, G.Reachable S u v

/-- An edge subset `S` is a forest (acyclic): no edge `e ∈ S` connects two vertices
already connected in `S.erase e`. This correctly forbids loops, parallel edge pairs,
and cycles of any length. -/
def IsForest [DecidableEq E] (S : Finset E) : Prop :=
  ∀ e ∈ S, ¬ G.Reachable (S.erase e) (G.src e) (G.dst e)

/-- A spanning tree is a connected forest. -/
def IsSpanningTree [DecidableEq E] (S : Finset E) : Prop :=
  G.IsConnected S ∧ G.IsForest S

lemma reachable_empty_iff {u v : V} : G.Reachable ∅ u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hab _ =>
      rcases hab with ⟨e, he, _⟩
      exact absurd he (Finset.notMem_empty e)
  · rintro rfl
    exact Reachable.refl G ∅ u

/-- Exact characterization of reachability after inserting one edge `e`. -/
lemma reachable_insert_iff [DecidableEq E] (S : Finset E) (e : E) (u v : V) :
    G.Reachable (insert e S) u v ↔
      G.Reachable S u v ∨
      (G.Reachable S u (G.src e) ∧ G.Reachable S (G.dst e) v) ∨
      (G.Reachable S u (G.dst e) ∧ G.Reachable S (G.src e) v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (Reachable.refl G S u)
    | @tail b c _ hbc ih =>
      have hbc' : G.Adj S b c ∨
          (G.src e = b ∧ G.dst e = c) ∨ (G.src e = c ∧ G.dst e = b) := by
        rcases hbc with ⟨f, hf, hends⟩
        rcases Finset.mem_insert.mp hf with rfl | hfS
        · exact Or.inr hends
        · exact Or.inl ⟨f, hfS, hends⟩
      rcases hbc' with hS | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans G (Reachable.single G hS))
        · exact Or.inr (Or.inl ⟨h1, h2.trans G (Reachable.single G hS)⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans G (Reachable.single G hS)⟩)
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨h1, Reachable.refl G S (G.dst e)⟩)
        · exact Or.inr (Or.inl ⟨h1, Reachable.refl G S (G.dst e)⟩)
        · exact Or.inl h1
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr ⟨h1, Reachable.refl G S (G.src e)⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, Reachable.refl G S (G.src e)⟩)
  · intro h
    have hsub : S ⊆ insert e S := Finset.subset_insert e S
    have he : G.Reachable (insert e S) (G.src e) (G.dst e) :=
      Reachable.of_mem G (Finset.mem_insert_self e S)
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.mono G hsub
    · exact ((h1.mono G hsub).trans G he).trans G (h2.mono G hsub)
    · exact ((h1.mono G hsub).trans G (he.symm G)).trans G (h2.mono G hsub)

lemma isForest_empty [DecidableEq E] : G.IsForest ∅ := by
  intro e he
  exact absurd he (Finset.notMem_empty e)

lemma IsForest.subset [DecidableEq E] {S T : Finset E} (hT : G.IsForest T) (hST : S ⊆ T) :
    G.IsForest S := by
  intro e he hreach
  apply hT e (hST he)
  exact hreach.mono G (Finset.erase_subset_erase e hST)

lemma isForest_insert_iff [DecidableEq E] {S : Finset E} {e : E} (he : e ∉ S) :
    G.IsForest (insert e S) ↔ G.IsForest S ∧ ¬ G.Reachable S (G.src e) (G.dst e) := by
  constructor
  · intro h
    refine ⟨h.subset G (Finset.subset_insert e S), ?_⟩
    have h0 := h e (Finset.mem_insert_self e S)
    rwa [Finset.erase_insert he] at h0
  · rintro ⟨hF, hnr⟩ f hf
    rcases Finset.mem_insert.mp hf with rfl | hfS
    · rwa [Finset.erase_insert he]
    · have hfe : f ≠ e := fun h => he (h ▸ hfS)
      rw [Finset.erase_insert_of_ne hfe.symm]
      intro hreach
      rw [reachable_insert_iff] at hreach
      have hsub : S.erase f ⊆ S := Finset.erase_subset f S
      have hfg : G.Reachable S (G.src f) (G.dst f) := Reachable.of_mem G hfS
      rcases hreach with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hF f hfS h1
      · apply hnr
        exact ((h1.mono G hsub).symm G).trans G (hfg.trans G ((h2.mono G hsub).symm G))
      · apply hnr
        exact ((h2.mono G hsub).trans G (hfg.symm G)).trans G (h1.mono G hsub)

/-- Valid walk predicate: edge list `L` in `S` traverses vertex list `vs`. -/
def IsWalk (S : Finset E) (L : List E) (vs : List V) : Prop :=
  (∀ e ∈ L, e ∈ S) ∧
  vs.length = L.length + 1 ∧
  ∀ i : ℕ, i < L.length →
    ∃ e a b, L[i]? = some e ∧ vs[i]? = some a ∧ vs[i + 1]? = some b ∧
      ((G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a))

/-- Simple-cycle characterization: a closed walk of distinct edges of positive length. -/
def HasSimpleCycle (S : Finset E) : Prop :=
  ∃ (L : List E) (vs : List V),
    L ≠ [] ∧ L.Nodup ∧ G.IsWalk S L vs ∧ vs.head? = vs.getLast?

/-- A walk from `u` to `v` in `S` contains a simple (nodup-edge) walk from `u` to `v`. -/
lemma reachable_exists_nodup_walk {S : Finset E} {u v : V} (h : G.Reachable S u v) :
    ∃ (L : List E) (vs : List V),
      L.Nodup ∧ G.IsWalk S L vs ∧ vs.head? = some u ∧ vs.getLast? = some v := by
  classical
  have hex : ∃ (L : List E) (vs : List V),
      G.IsWalk S L vs ∧ vs.head? = some u ∧ vs.getLast? = some v := by
    induction h with
    | refl =>
      refine ⟨[], [u], ⟨by simp, by simp, ?_⟩, rfl, rfl⟩
      intro i hi; simp at hi
    | @tail b c _ hbc ih =>
      rcases ih with ⟨L, vs, ⟨hLS, hvlen, hstep⟩, hhead, hlast⟩
      rcases hbc with ⟨e, heS, hends⟩
      refine ⟨L ++ [e], vs ++ [c], ⟨?_, by simp [hvlen], ?_⟩, ?_, by simp⟩
      · intro x hx
        rcases List.mem_append.mp hx with hxL | hxe
        · exact hLS x hxL
        · rw [List.mem_singleton.mp hxe]; exact heS
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < L.length
        · rcases hstep i hlt with ⟨e0, a, b0, hL, hv1, hv2, he0⟩
          refine ⟨e0, a, b0, ?_, ?_, ?_, he0⟩
          · rw [List.getElem?_append_left hlt]; exact hL
          · rw [List.getElem?_append_left (by omega)]; exact hv1
          · rw [List.getElem?_append_left (by omega)]; exact hv2
        · have hi_eq : i = L.length := by omega
          subst hi_eq
          refine ⟨e, b, c, ?_, ?_, ?_, hends⟩
          · simp
          · rw [List.getElem?_append_left (by omega)]
            have hvs_ne : vs ≠ [] := by intro hn; rw [hn] at hvlen; simp at hvlen
            rw [List.getLast?_eq_some_getLast hvs_ne, List.getLast_eq_getElem] at hlast
            rw [List.getElem?_eq_getElem (by omega)]
            simpa [hvlen] using hlast
          · rw [List.getElem?_append_right (by omega)]
            have : L.length + 1 - vs.length = 0 := by omega
            simp [this]
      · cases vs with
        | nil => simp at hvlen
        | cons v0 vt => simpa using hhead
  suffices hgen : ∀ k, (∃ (L : List E) (vs : List V),
      L.length = k ∧ G.IsWalk S L vs ∧ vs.head? = some u ∧ vs.getLast? = some v) →
      ∃ (L : List E) (vs : List V),
        L.Nodup ∧ G.IsWalk S L vs ∧ vs.head? = some u ∧ vs.getLast? = some v by
    rcases hex with ⟨L, vs, h1, h2, h3⟩
    exact hgen L.length ⟨L, vs, rfl, h1, h2, h3⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro ⟨L, vs, rfl, ⟨hLS, hvlen, hstep⟩, hhead, hlast⟩
    by_cases hnd : L.Nodup
    · exact ⟨L, vs, hnd, ⟨hLS, hvlen, hstep⟩, hhead, hlast⟩
    · have hdup : ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j] := by
        rw [List.nodup_iff_injective_getElem] at hnd
        unfold Function.Injective at hnd
        push Not at hnd
        rcases hnd with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩
        have hne' : i ≠ j := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact ⟨i, j, hi, hj, hlt, heq⟩
        · exact ⟨j, i, hj, hi, hgt, heq.symm⟩
      rcases hdup with ⟨i, j, hi, hj, hij, hLeq⟩
      rcases hstep i hi with ⟨ei, ai, bi, hLi, hvai, hvbi, hei⟩
      rcases hstep j hj with ⟨ej, aj, bj, hLj, hvaj, hvbj, hej⟩
      have hei_eq : ei = L[i] := Option.some.inj (hLi.symm.trans (List.getElem?_eq_getElem hi))
      have hej_eq : ej = L[j] := Option.some.inj (hLj.symm.trans (List.getElem?_eq_getElem hj))
      have heij : ei = ej := hei_eq.trans (hLeq.trans hej_eq.symm)
      subst heij
      have hcases : vs[i]? = vs[j]? ∨ vs[i]? = vs[j + 1]? := by
        rw [hvai, hvaj, hvbj]
        rcases hei with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hej with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl (congrArg some (h1.symm.trans h3))
        · exact Or.inr (congrArg some (h1.symm.trans h3))
        · exact Or.inr (congrArg some (h2.symm.trans h4))
        · exact Or.inl (congrArg some (h2.symm.trans h4))
      have splice : ∀ m : ℕ, i < m → m ≤ L.length → vs[i]? = vs[m]? →
          ∃ (L' : List E) (vs' : List V),
            L'.Nodup ∧ G.IsWalk S L' vs' ∧ vs'.head? = some u ∧ vs'.getLast? = some v := by
        intro m him hm hveq
        let L' := L.take i ++ L.drop m
        let vs' := vs.take i ++ vs.drop m
        have hti : (L.take i).length = i := by simp [Nat.min_eq_left (by omega : i ≤ L.length)]
        have hvti : (vs.take i).length = i := by simp [hvlen, Nat.min_eq_left (by omega : i ≤ L.length + 1)]
        have hL'len : L'.length = i + (L.length - m) := by simp [L', hti]
        apply ih L'.length (by omega)
        refine ⟨L', vs', rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact hLS e (List.mem_of_mem_take h1)
          · exact hLS e (List.mem_of_mem_drop h2)
        · simp [L', vs', hti, hvti, hvlen]; omega
        · intro t ht
          rw [hL'len] at ht
          by_cases htl : t < i
          · rcases hstep t (by omega) with ⟨e0, a, b0, hLt, hvat, hvbt, he0⟩
            refine ⟨e0, a, b0, ?_, ?_, ?_, he0⟩
            · rw [show L' = L.take i ++ L.drop m from rfl, List.getElem?_append_left (by omega),
                List.getElem?_take_of_lt htl]
              exact hLt
            · rw [show vs' = vs.take i ++ vs.drop m from rfl, List.getElem?_append_left (by omega),
                List.getElem?_take_of_lt htl]
              exact hvat
            · by_cases htl1 : t + 1 < i
              · rw [show vs' = vs.take i ++ vs.drop m from rfl, List.getElem?_append_left (by omega),
                  List.getElem?_take_of_lt htl1]
                exact hvbt
              · have ht1 : t + 1 = i := by omega
                rw [show vs' = vs.take i ++ vs.drop m from rfl, List.getElem?_append_right (by omega),
                  hvti, ht1, Nat.sub_self, List.getElem?_drop, Nat.add_zero, ← hveq]
                simpa [ht1] using hvbt
          · rcases hstep (m + (t - i)) (by omega) with ⟨e0, a, b0, hLt, hvat, hvbt, he0⟩
            refine ⟨e0, a, b0, ?_, ?_, ?_, he0⟩
            · rw [show L' = L.take i ++ L.drop m from rfl, List.getElem?_append_right (by omega),
                hti, List.getElem?_drop]
              exact hLt
            · rw [show vs' = vs.take i ++ vs.drop m from rfl, List.getElem?_append_right (by omega),
                hvti, List.getElem?_drop]
              exact hvat
            · rw [show vs' = vs.take i ++ vs.drop m from rfl, List.getElem?_append_right (by omega),
                hvti, List.getElem?_drop]
              have : m + (t + 1 - i) = m + (t - i) + 1 := by omega
              rw [this]
              exact hvbt
        · by_cases hi0 : i = 0
          · subst hi0
            have hdrop : (vs.drop m).head? = vs[m]? := by rw [List.head?_drop]
            have hv0 : vs.head? = vs[0]? := List.head?_eq_getElem?
            simpa [vs', hdrop, ← hveq, ← hv0] using hhead
          · have hne : vs.take i ≠ [] := by
              intro h; have := congrArg List.length h; rw [hvti] at this; exact hi0 this
            rw [show vs' = vs.take i ++ vs.drop m from rfl, List.head?_append_of_ne_nil _ hne,
              List.head?_take]
            simp [hi0, hhead]
        · have hne : vs.drop m ≠ [] := by
            intro h; have := congrArg List.length h; simp [hvlen] at this; omega
          rw [show vs' = vs.take i ++ vs.drop m from rfl, List.getLast?_append_of_ne_nil _ hne,
            List.getLast?_drop]
          have hnotle : ¬ vs.length ≤ m := by omega
          simp [hnotle, hlast]
      rcases hcases with hEq1 | hEq2
      · exact splice j hij (by omega) hEq1
      · exact splice (j + 1) (by omega) (by omega) hEq2

/-- Equivalence between `IsForest` and having no simple cycle of distinct edges. -/
theorem isForest_iff_not_hasSimpleCycle [DecidableEq E] (S : Finset E) :
    G.IsForest S ↔ ¬ G.HasSimpleCycle S := by
  constructor
  · intro hF ⟨L, vs, hne, hnd, ⟨hLS, hvlen, hstep⟩, hclosed⟩
    cases L with
    | nil => exact hne rfl
    | cons e L' =>
      have heS : e ∈ S := hLS e (by simp)
      have hnd' : e ∉ L' ∧ L'.Nodup := List.nodup_cons.mp hnd
      have hreach_walk : ∀ (k : ℕ), k ≤ L'.length →
          ∃ v1 vk, vs[1]? = some v1 ∧ vs[k + 1]? = some vk ∧
            G.Reachable (S.erase e) v1 vk := by
        intro k
        induction k with
        | zero =>
          intro _
          have hv1 : 1 < vs.length := by simp at hvlen; omega
          exact ⟨vs[1], vs[1], List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem hv1,
            Reachable.refl G (S.erase e) _⟩
        | succ k ih =>
          intro hk
          rcases ih (by omega) with ⟨v1, vk, hv1, hvk, hr⟩
          rcases hstep (k + 1) (by simp; omega) with ⟨f, a, b, hLf, hva, hvb, hfab⟩
          have hka : vk = a := Option.some.inj (hvk.symm.trans hva)
          subst hka
          have hfmem : f ∈ L' := by
            have hf1 : L'[k]? = some f := by simpa using hLf
            exact List.mem_of_getElem? hf1
          have hfne : f ≠ e := fun heq => hnd'.1 (heq ▸ hfmem)
          have hfS : f ∈ S.erase e :=
            Finset.mem_erase.mpr ⟨hfne, hLS f (List.mem_cons_of_mem e hfmem)⟩
          exact ⟨v1, b, hv1, hvb, hr.trans G (Reachable.single G ⟨f, hfS, hfab⟩)⟩
      rcases hreach_walk L'.length (le_refl _) with ⟨v1, vlast, hv1, hvlast, hr⟩
      rcases hstep 0 (by simp) with ⟨e0, v0, v1', hL0, hv0, hv1'', he0⟩
      have he0_eq : e0 = e := by simpa using hL0.symm
      rcases he0_eq with rfl
      have hv1_eq : v1' = v1 := Option.some.inj (hv1''.symm.trans hv1)
      subst hv1_eq
      have hhead : vs.head? = some v0 := by rw [List.head?_eq_getElem?]; exact hv0
      have hlast : vs.getLast? = some vlast := by
        rw [List.getLast?_eq_getElem?]
        have hlen : vs.length - 1 = L'.length + 1 := by simp at hvlen; omega
        rw [hlen]
        exact hvlast
      rw [hhead, hlast] at hclosed
      have h0last : v0 = vlast := Option.some.inj hclosed
      subst h0last
      rcases he0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact hF e0 heS (by simpa [hs, hd] using hr.symm G)
      · exact hF e0 heS (by simpa [hs, hd] using hr)
  · intro hnc e heS hreach
    apply hnc
    rcases reachable_exists_nodup_walk G hreach with
      ⟨L, vs, hnd, ⟨hLS, hvlen, hstep⟩, hhead, hlast⟩
    have henotL : e ∉ L := fun heL => (Finset.mem_erase.mp (hLS e heL)).1 rfl
    refine ⟨e :: L, G.dst e :: vs, List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨henotL, hnd⟩,
      ⟨?_, by simp [hvlen], ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxL
      · exact heS
      · exact (Finset.mem_erase.mp (hLS x hxL)).2
    · intro i hi
      cases i with
      | zero =>
        refine ⟨e, G.dst e, G.src e, rfl, rfl, ?_, Or.inr ⟨rfl, rfl⟩⟩
        rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]
        exact hhead
      | succ k =>
        simpa using hstep k (by simp at hi; omega)
    · have hvs_ne : vs ≠ [] := by intro h; rw [h] at hvlen; simp at hvlen
      rw [List.head?_cons, List.getLast?_cons_of_ne_nil hvs_ne, hlast]

/-- Contraction of a multigraph along a map `q : V → V'`, keeping non-loop edges. -/
def contract {V' : Type*} (q : V → V') :
    FinMultigraph V' {e : E // q (G.src e) ≠ q (G.dst e)} where
  src e := q (G.src e.1)
  dst e := q (G.dst e.1)
  loopless e := e.2

/-- A connected edge set `S` on `V` projects under a surjective map `q : V → V'` to a
connected edge set on `V'` consisting of the non-contracted edges of `S`. -/
lemma isConnected_contract {V' : Type*} [DecidableEq V'] [DecidableEq E]
    (q : V → V') (hq : Function.Surjective q) {S : Finset E} (hconn : G.IsConnected S) :
    (G.contract q).IsConnected (S.subtype (fun e => q (G.src e) ≠ q (G.dst e))) := by
  intro u' v'
  obtain ⟨u, rfl⟩ := hq u'
  obtain ⟨v, rfl⟩ := hq v'
  have h := hconn u v
  induction h with
  | refl => exact Reachable.refl (G.contract q) _ _
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · by_cases heq : q (G.src e) = q (G.dst e)
      · rwa [← heq]
      · refine ih.trans (G.contract q) (Reachable.single (G.contract q) ?_)
        exact ⟨⟨e, heq⟩, Finset.mem_subtype.mpr heS, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases heq : q (G.src e) = q (G.dst e)
      · rwa [heq]
      · refine ih.trans (G.contract q) (Reachable.single (G.contract q) ?_)
        exact ⟨⟨e, heq⟩, Finset.mem_subtype.mpr heS, Or.inr ⟨rfl, rfl⟩⟩

/-- Cardinality of `S.subtype p` equals `(S.filter p).card`. -/
lemma card_subtype_eq_card_filter {p : E → Prop} [DecidablePred p] (S : Finset E) :
    (S.subtype p).card = (S.filter p).card :=
  Finset.card_subtype p S

/-- Common-bridge lemma: given two disconnected edge subsets `F₁, F₂` on `V`,
there exist distinct vertices `u ≠ v` separated in both `F₁` and `F₂`. -/
theorem exists_common_bridge {F₁ F₂ : Finset E}
    (h1 : ¬ G.IsConnected F₁) (h2 : ¬ G.IsConnected F₂) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Reachable F₁ u v ∧ ¬ G.Reachable F₂ u v := by
  by_contra h
  push Not at h
  have h' : ∀ u v, ¬ G.Reachable F₁ u v → G.Reachable F₂ u v := by
    intro u v hnr
    have hne : u ≠ v := fun heq => hnr (heq ▸ Reachable.refl G F₁ u)
    exact h u v hne hnr
  unfold IsConnected at h1
  push Not at h1
  rcases h1 with ⟨a, b, hab⟩
  have hab2 : G.Reachable F₂ a b := h' a b hab
  apply h2
  intro u v
  have hall : ∀ x : V, G.Reachable F₂ a x := by
    intro x
    by_cases hax : G.Reachable F₁ a x
    · have hbx : ¬ G.Reachable F₁ b x := fun hbx => hab (hax.trans G (hbx.symm G))
      exact hab2.trans G (h' b x hbx)
    · exact h' a x hax
  exact ((hall u).symm G).trans G (hall v)

section FiniteComponents

variable [Fintype V]

/-- Connected component of vertex `u` in edge subset `S`. -/
noncomputable def comp (S : Finset E) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.Reachable S u v)

lemma mem_comp_iff (S : Finset E) (u v : V) : v ∈ G.comp S u ↔ G.Reachable S u v := by
  classical
  simp [comp]

lemma mem_comp_self (S : Finset E) (u : V) : u ∈ G.comp S u :=
  (mem_comp_iff G S u u).mpr (Reachable.refl G S u)

lemma comp_eq_of_reachable {S : Finset E} {u v : V} (h : G.Reachable S u v) :
    G.comp S u = G.comp S v := by
  ext w
  simp only [mem_comp_iff]
  exact ⟨fun huw => (h.symm G).trans G huw, fun hvw => h.trans G hvw⟩

lemma comp_eq_iff_reachable (S : Finset E) (u v : V) :
    G.comp S u = G.comp S v ↔ G.Reachable S u v := by
  constructor
  · intro h
    have hv : v ∈ G.comp S u := h ▸ mem_comp_self G S v
    exact (mem_comp_iff G S u v).mp hv
  · exact comp_eq_of_reachable G

variable [DecidableEq V]

/-- The set of connected components of `(V, S)`. -/
noncomputable def comps (S : Finset E) : Finset (Finset V) :=
  Finset.univ.image (G.comp S)

/-- Number of connected components of `(V, S)`. -/
noncomputable def numComp (S : Finset E) : ℕ :=
  (G.comps S).card

lemma numComp_empty : G.numComp ∅ = Fintype.card V := by
  have hcomp : ∀ u : V, G.comp ∅ u = {u} := by
    intro u; ext v
    simp [mem_comp_iff, reachable_empty_iff, eq_comm]
  have hinj : Function.Injective (G.comp ∅) := by
    intro u v h
    have : u ∈ ({v} : Finset V) := by rw [← hcomp v, ← h, hcomp u]; exact Finset.mem_singleton_self u
    exact Finset.mem_singleton.mp this
  rw [numComp, comps, Finset.card_image_of_injective _ hinj, Finset.card_univ]

lemma numComp_insert_of_reachable [DecidableEq E] (S : Finset E) (e : E)
    (h : G.Reachable S (G.src e) (G.dst e)) :
    G.numComp (insert e S) = G.numComp S := by
  have heq : G.comp (insert e S) = G.comp S := by
    funext u; ext v
    simp only [mem_comp_iff, reachable_insert_iff]
    constructor
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1
      · exact (h1.trans G h).trans G h2
      · exact (h1.trans G (h.symm G)).trans G h2
    · exact Or.inl
  rw [numComp, comps, heq, ← comps, ← numComp]

lemma numComp_insert_of_not_reachable [DecidableEq E] (S : Finset E) (e : E)
    (h : ¬ G.Reachable S (G.src e) (G.dst e)) :
    G.numComp (insert e S) + 1 = G.numComp S := by
  classical
  set C1 := G.comp S (G.src e)
  set C2 := G.comp S (G.dst e)
  have hC1_mem : C1 ∈ G.comps S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hC2_mem : C2 ∈ G.comps S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hC12_ne : C1 ≠ C2 := fun heq => h ((comp_eq_iff_reachable G S _ _).mp heq)
  have hU_not_mem : C1 ∪ C2 ∉ (G.comps S) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    have hs : G.src e ∈ G.comp S w := by
      rw [hw]; exact Finset.mem_union_left C2 (mem_comp_self G S _)
    have hd : G.dst e ∈ G.comp S w := by
      rw [hw]; exact Finset.mem_union_right C1 (mem_comp_self G S _)
    exact h (((mem_comp_iff G S w _).mp hs).symm G |>.trans G ((mem_comp_iff G S w _).mp hd))
  have hcomp_eq : ∀ u : V,
      G.comp (insert e S) u =
        if G.Reachable S u (G.src e) ∨ G.Reachable S u (G.dst e) then C1 ∪ C2 else G.comp S u := by
    intro u
    split_ifs with hu
    · ext v
      simp only [mem_comp_iff, Finset.mem_union, C1, C2, reachable_insert_iff]
      constructor
      · rintro (h1 | ⟨_, h2⟩ | ⟨_, h2⟩)
        · rcases hu with hus | hud
          · exact Or.inl ((hus.symm G).trans G h1)
          · exact Or.inr ((hud.symm G).trans G h1)
        · exact Or.inr h2
        · exact Or.inl h2
      · rintro (hv1 | hv2)
        · rcases hu with hus | hud
          · exact Or.inl (hus.trans G hv1)
          · exact Or.inr (Or.inr ⟨hud, hv1⟩)
        · rcases hu with hus | hud
          · exact Or.inr (Or.inl ⟨hus, hv2⟩)
          · exact Or.inl (hud.trans G hv2)
    · push Not at hu
      ext v
      simp only [mem_comp_iff, reachable_insert_iff]
      constructor
      · rintro (h1 | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h1
        · exact absurd h1 hu.1
        · exact absurd h1 hu.2
      · exact Or.inl
  have hcomps_eq : G.comps (insert e S) = insert (C1 ∪ C2) (((G.comps S).erase C1).erase C2) := by
    ext X
    simp only [comps, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨u, rfl⟩
      rw [hcomp_eq u]
      split_ifs with hu
      · exact Or.inl rfl
      · push Not at hu
        refine Or.inr ⟨?_, ?_, ⟨u, rfl⟩⟩
        · intro heq; exact hu.2 ((comp_eq_iff_reachable G S _ _).mp heq)
        · intro heq; exact hu.1 ((comp_eq_iff_reachable G S _ _).mp heq)
    · rintro (rfl | ⟨hX2, hX1, ⟨u, rfl⟩⟩)
      · refine ⟨G.src e, ?_⟩
        rw [hcomp_eq (G.src e)]
        simp [Reachable.refl]
      · refine ⟨u, ?_⟩
        rw [hcomp_eq u]
        have hnot : ¬ (G.Reachable S u (G.src e) ∨ G.Reachable S u (G.dst e)) := by
          rintro (h1 | h2)
          · exact hX1 ((comp_eq_iff_reachable G S _ _).mpr h1)
          · exact hX2 ((comp_eq_iff_reachable G S _ _).mpr h2)
        simp [hnot]
  have hU_not_mem' : C1 ∪ C2 ∉ ((G.comps S).erase C1).erase C2 :=
    fun hm => hU_not_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have hC2_mem' : C2 ∈ (G.comps S).erase C1 := Finset.mem_erase.mpr ⟨hC12_ne.symm, hC2_mem⟩
  rw [numComp, hcomps_eq, Finset.card_insert_of_notMem hU_not_mem',
    Finset.card_erase_of_mem hC2_mem', Finset.card_erase_of_mem hC1_mem, ← numComp]
  have hcard_ge : 2 ≤ G.numComp S := by
    have hsub : ({C1, C2} : Finset (Finset V)) ⊆ G.comps S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hC1_mem
      · rw [Finset.mem_singleton.mp hx2]; exact hC2_mem
    have h2 : ({C1, C2} : Finset (Finset V)).card = 2 := Finset.card_pair hC12_ne
    exact h2 ▸ Finset.card_le_card hsub
  omega

/-- Fundamental rank-nullity inequality for multigraphs: `|V| ≤ c(S) + |S|`. -/
theorem card_le_numComp_add_card [DecidableEq E] (S : Finset E) :
    Fintype.card V ≤ G.numComp S + S.card := by
  induction S using Finset.induction with
  | empty => simp [numComp_empty]
  | @insert e S he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases h : G.Reachable S (G.src e) (G.dst e)
    · rw [numComp_insert_of_reachable G S e h]; omega
    · have := numComp_insert_of_not_reachable G S e h; omega

/-- Equality `c(S) + |S| = |V|` holds if and only if `S` is a forest. -/
theorem numComp_add_card_eq_iff_isForest [DecidableEq E] (S : Finset E) :
    G.numComp S + S.card = Fintype.card V ↔ G.IsForest S := by
  induction S using Finset.induction with
  | empty => simp [numComp_empty, isForest_empty]
  | @insert e S he ih =>
    rw [Finset.card_insert_of_notMem he, isForest_insert_iff G he]
    have hge := card_le_numComp_add_card G S
    by_cases h : G.Reachable S (G.src e) (G.dst e)
    · rw [numComp_insert_of_reachable G S e h]
      constructor
      · intro heq; omega
      · rintro ⟨_, hnr⟩; exact absurd h hnr
    · have hdrop := numComp_insert_of_not_reachable G S e h
      constructor
      · intro heq
        have : G.numComp S + S.card = Fintype.card V := by omega
        exact ⟨ih.mp this, h⟩
      · rintro ⟨hF, _⟩
        have := ih.mpr hF
        omega

lemma numComp_pos [Nonempty V] (S : Finset E) : 0 < G.numComp S := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  exact Finset.card_pos.mpr ⟨G.comp S v0, Finset.mem_image_of_mem _ (Finset.mem_univ v0)⟩

lemma numComp_eq_one_iff_isConnected [Nonempty V] (S : Finset E) :
    G.numComp S = 1 ↔ G.IsConnected S := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  constructor
  · intro h1 u v
    have hcard : (G.comps S).card = 1 := h1
    rcases Finset.card_eq_one.mp hcard with ⟨C, hC⟩
    have hu : G.comp S u = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have hv : G.comp S v = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
    exact (comp_eq_iff_reachable G S u v).mp (hu.trans hv.symm)
  · intro hconn
    have hC : G.comps S = {G.comp S v0} := by
      ext X
      simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩
        exact comp_eq_of_reachable G (hconn u v0)
      · rintro rfl
        exact ⟨v0, rfl⟩
    rw [numComp, hC, Finset.card_singleton]

theorem isForest_card_le [Nonempty V] [DecidableEq E] {S : Finset E} (hF : G.IsForest S) :
    S.card ≤ Fintype.card V - 1 := by
  have heq := (numComp_add_card_eq_iff_isForest G S).mpr hF
  have hpos := numComp_pos G S
  omega

theorem isSpanningTree_iff_isForest_card [Nonempty V] [DecidableEq E] (S : Finset E) :
    G.IsSpanningTree S ↔ G.IsForest S ∧ S.card = Fintype.card V - 1 := by
  constructor
  · rintro ⟨hC, hF⟩
    have heq := (numComp_add_card_eq_iff_isForest G S).mpr hF
    have h1 := (numComp_eq_one_iff_isConnected G S).mpr hC
    exact ⟨hF, by omega⟩
  · rintro ⟨hF, hcard⟩
    refine ⟨?_, hF⟩
    have heq := (numComp_add_card_eq_iff_isForest G S).mpr hF
    have hpos := numComp_pos G S
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos
    exact (numComp_eq_one_iff_isConnected G S).mp (by omega)

theorem isSpanningTree_iff_isConnected_card [Nonempty V] [DecidableEq E] (S : Finset E) :
    G.IsSpanningTree S ↔ G.IsConnected S ∧ S.card = Fintype.card V - 1 := by
  constructor
  · rintro ⟨hC, hF⟩
    exact ⟨hC, ((isSpanningTree_iff_isForest_card G S).mp ⟨hC, hF⟩).2⟩
  · rintro ⟨hC, hcard⟩
    refine ⟨hC, ?_⟩
    have h1 := (numComp_eq_one_iff_isConnected G S).mpr hC
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos
    exact (numComp_add_card_eq_iff_isForest G S).mp (by omega)

/-- Any forest contained in the induced subgraph on a nonempty vertex set `W` has at most
`|W| - 1` edges. -/
theorem isForest_inside_card_le [DecidableEq E] {W : Finset V} (hW : W.Nonempty)
    {S : Finset E} (hF : G.IsForest S) (hsub : ∀ e ∈ S, G.src e ∈ W ∧ G.dst e ∈ W) :
    S.card ≤ W.card - 1 := by
  rcases hW with ⟨w0, hw0⟩
  have hcomp_out : ∀ v ∉ W, G.comp S v = {v} := by
    intro v hv
    ext x
    simp only [mem_comp_iff, Finset.mem_singleton]
    constructor
    · intro hreach
      induction hreach with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rw [ih] at hbc
        rcases hbc with ⟨e, heS, ⟨hs, _⟩ | ⟨_, hd⟩⟩
        · exact absurd (hs ▸ (hsub e heS).1) hv
        · exact absurd (hd ▸ (hsub e heS).2) hv
    · rintro rfl; exact Reachable.refl G S _
  let outComps : Finset (Finset V) := (Finset.univ \ W).image (fun v => ({v} : Finset V))
  have hout_sub : insert (G.comp S w0) outComps ⊆ G.comps S := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ w0)
    · rcases Finset.mem_image.mp hC' with ⟨v, hv, rfl⟩
      have hvnotW : v ∉ W := (Finset.mem_sdiff.mp hv).2
      rw [← hcomp_out v hvnotW]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hw0_not_out : G.comp S w0 ∉ outComps := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨v, hv, heq⟩
    have hvnotW : v ∉ W := (Finset.mem_sdiff.mp hv).2
    have : w0 ∈ ({v} : Finset V) := heq ▸ mem_comp_self G S w0
    rw [Finset.mem_singleton.mp this] at hw0
    exact hvnotW hw0
  have hinj : Function.Injective (fun v : V => ({v} : Finset V)) := fun _ _ h =>
    Finset.singleton_injective h
  have hcard_out : outComps.card = Fintype.card V - W.card := by
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
  have hnum_ge : Fintype.card V - W.card + 1 ≤ G.numComp S := by
    have := Finset.card_le_card hout_sub
    rw [Finset.card_insert_of_notMem hw0_not_out, hcard_out] at this
    exact this
  have heq := (numComp_add_card_eq_iff_isForest G S).mpr hF
  have hWle : W.card ≤ Fintype.card V := Finset.card_le_univ W
  have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨w0, hw0⟩
  omega

end FiniteComponents

end FinMultigraph

end RotaSeries.Common
