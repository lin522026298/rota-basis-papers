module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

/-!
# Bipartite Multigraph Edge Coloring (Kőnig's Theorem), Equitable Coloring, and 1-Factorization

Shared foundational theorems used across Papers 01, 03, 04, 06, and 08:
- `konig_edge_coloring`: every finite bipartite multigraph of maximum degree at most `m`
  admits a proper `m`-edge-coloring (partition into `m` matchings).
- `equitable_bipartite_edge_coloring`: the `m` matchings can be chosen to differ in size
  by at most one (via Kempe alternating-component swaps).
- `regular_bipartite_factorization`: every `d`-regular bipartite multigraph decomposes into
  `d` perfect matchings.
-/

@[expose] public section

namespace RotaSeries.Common

/-- A finite bipartite multigraph with left vertices `L`, right vertices `R`, and edges `E`. -/
structure FinBipartite (L R E : Type*) where
  left : E → L
  right : E → R

namespace FinBipartite

variable {L R E : Type*} (B : FinBipartite L R E)

/-- Degree of a left vertex `u` in an edge subset `S`. -/
def degL [DecidableEq L] (S : Finset E) (u : L) : ℕ :=
  (S.filter (fun e => B.left e = u)).card

/-- Degree of a right vertex `v` in an edge subset `S`. -/
def degR [DecidableEq R] (S : Finset E) (v : R) : ℕ :=
  (S.filter (fun e => B.right e = v)).card

/-- An edge coloring `col : E → Fin m` is proper on `S` if distinct edges in `S` sharing a
left or right endpoint receive distinct colors. -/
def IsProperColoring {m : ℕ} (S : Finset E) (col : E → Fin m) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
    (B.left e₁ = B.left e₂ → col e₁ ≠ col e₂) ∧
    (B.right e₁ = B.right e₂ → col e₁ ≠ col e₂)

/-- Color `c` is present at left vertex `u` in `S`. -/
def HasColorL {m : ℕ} (S : Finset E) (col : E → Fin m) (u : L) (c : Fin m) : Prop :=
  ∃ e ∈ S, B.left e = u ∧ col e = c

/-- Color `c` is present at right vertex `v` in `S`. -/
def HasColorR {m : ℕ} (S : Finset E) (col : E → Fin m) (v : R) (c : Fin m) : Prop :=
  ∃ e ∈ S, B.right e = v ∧ col e = c

lemma exists_missing_colorL [DecidableEq L] {m : ℕ} {S : Finset E} {col : E → Fin m}
    (u : L) (hdeg : B.degL S u < m) :
    ∃ c : Fin m, ¬ B.HasColorL S col u c := by
  let used : Finset (Fin m) := (S.filter (fun e => B.left e = u)).image col
  have hlt : used.card < Fintype.card (Fin m) := by
    calc used.card ≤ (S.filter (fun e => B.left e = u)).card := Finset.card_image_le
      _ = B.degL S u := rfl
      _ < m := hdeg
      _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
  have hne : used ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
  have hsub : ¬ Finset.univ ⊆ used := fun h => hne (Finset.Subset.antisymm (Finset.subset_univ _) h)
  rw [Finset.not_subset] at hsub
  rcases hsub with ⟨c, _, hc⟩
  refine ⟨c, ?_⟩
  rintro ⟨e, heS, hlu, hce⟩
  exact hc (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hlu⟩, hce⟩)

lemma exists_missing_colorR [DecidableEq R] {m : ℕ} {S : Finset E} {col : E → Fin m}
    (v : R) (hdeg : B.degR S v < m) :
    ∃ c : Fin m, ¬ B.HasColorR S col v c := by
  let used : Finset (Fin m) := (S.filter (fun e => B.right e = v)).image col
  have hlt : used.card < Fintype.card (Fin m) := by
    calc used.card ≤ (S.filter (fun e => B.right e = v)).card := Finset.card_image_le
      _ = B.degR S v := rfl
      _ < m := hdeg
      _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
  have hne : used ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
  have hsub : ¬ Finset.univ ⊆ used := fun h => hne (Finset.Subset.antisymm (Finset.subset_univ _) h)
  rw [Finset.not_subset] at hsub
  rcases hsub with ⟨c, _, hc⟩
  refine ⟨c, ?_⟩
  rintro ⟨e, heS, hrv, hce⟩
  exact hc (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hrv⟩, hce⟩)

/-- Two-color Kempe adjacency on `L ⊕ R` using edges of `S` colored `α` or `β`. -/
def KempeAdj {m : ℕ} (S : Finset E) (col : E → Fin m) (α β : Fin m) (x y : L ⊕ R) : Prop :=
  ∃ e ∈ S, (col e = α ∨ col e = β) ∧
    ((x = Sum.inl (B.left e) ∧ y = Sum.inr (B.right e)) ∨
     (x = Sum.inr (B.right e) ∧ y = Sum.inl (B.left e)))

lemma KempeAdj.symm {m : ℕ} {S : Finset E} {col : E → Fin m} {α β : Fin m} {x y : L ⊕ R}
    (h : B.KempeAdj S col α β x y) : B.KempeAdj S col α β y x := by
  rcases h with ⟨e, he, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, he, hc, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, he, hc, Or.inl ⟨h2, h1⟩⟩

/-- Reachability in the `(α, β)`-Kempe subgraph. -/
def KempeReach {m : ℕ} (S : Finset E) (col : E → Fin m) (α β : Fin m) : L ⊕ R → L ⊕ R → Prop :=
  Relation.ReflTransGen (B.KempeAdj S col α β)

lemma KempeReach.symm {m : ℕ} {S : Finset E} {col : E → Fin m} {α β : Fin m} {x y : L ⊕ R}
    (h : B.KempeReach S col α β x y) : B.KempeReach S col α β y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (KempeAdj.symm B hab)) ih

/-- Swap colors `α` and `β` on all edges in the `(α, β)`-Kempe component of vertex `x0`. -/
noncomputable def kempeSwap {m : ℕ} (S : Finset E) (col : E → Fin m) (α β : Fin m) (x0 : L ⊕ R)
    (e : E) : Fin m := by
  classical
  exact if B.KempeReach S col α β x0 (Sum.inl (B.left e)) then
    if col e = α then β else if col e = β then α else col e
  else col e

lemma kempeSwap_eq_right {m : ℕ} {S : Finset E} {col : E → Fin m} (α β : Fin m) (x0 : L ⊕ R)
    {e : E} (he : e ∈ S) [Decidable (B.KempeReach S col α β x0 (Sum.inr (B.right e)))] :
    B.kempeSwap S col α β x0 e =
      if B.KempeReach S col α β x0 (Sum.inr (B.right e)) then
        if col e = α then β else if col e = β then α else col e
      else col e := by
  classical
  unfold kempeSwap
  by_cases hc : col e = α ∨ col e = β
  · have hiff : B.KempeReach S col α β x0 (Sum.inl (B.left e)) ↔
        B.KempeReach S col α β x0 (Sum.inr (B.right e)) :=
      ⟨fun h => Relation.ReflTransGen.tail h ⟨e, he, hc, Or.inl ⟨rfl, rfl⟩⟩,
       fun h => Relation.ReflTransGen.tail h ⟨e, he, hc, Or.inr ⟨rfl, rfl⟩⟩⟩
    by_cases hr : B.KempeReach S col α β x0 (Sum.inr (B.right e))
    · have hl : B.KempeReach S col α β x0 (Sum.inl (B.left e)) := hiff.mpr hr
      simp [hl, hr]
    · have hl : ¬ B.KempeReach S col α β x0 (Sum.inl (B.left e)) := fun h => hr (hiff.mp h)
      simp [hl, hr]
  · push Not at hc
    simp [hc.1, hc.2]

/-- Swapping colors `α` and `β` on a Kempe component preserves properness of the coloring. -/
lemma isProperColoring_kempeSwap {m : ℕ} {S : Finset E} {col : E → Fin m}
    (hprop : B.IsProperColoring S col) (α β : Fin m) (x0 : L ⊕ R) :
    B.IsProperColoring S (B.kempeSwap S col α β x0) := by
  classical
  have hswap_inj : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ →
      (if c₁ = α then β else if c₁ = β then α else c₁) ≠
      (if c₂ = α then β else if c₂ = β then α else c₂) := by
    intro c₁ c₂ hne
    split_ifs <;> simp_all [ne_comm]
  intro e₁ he₁ e₂ he₂ hne
  have hp := hprop e₁ he₁ e₂ he₂ hne
  constructor
  · intro hl
    have hne_c := hp.1 hl
    simp only [kempeSwap, hl]
    by_cases hreach : B.KempeReach S col α β x0 (Sum.inl (B.left e₂))
    · simp only [hreach, ↓reduceIte]; exact hswap_inj _ _ hne_c
    · simp only [hreach, ↓reduceIte]; exact hne_c
  · intro hr
    have hne_c := hp.2 hr
    rw [kempeSwap_eq_right B α β x0 he₁, kempeSwap_eq_right B α β x0 he₂, hr]
    by_cases hreach : B.KempeReach S col α β x0 (Sum.inr (B.right e₂))
    · simp only [hreach, ↓reduceIte]; exact hswap_inj _ _ hne_c
    · simp only [hreach, ↓reduceIte]; exact hne_c

/-- Shortest (edge-nodup) walk in the `(α, β)`-Kempe subgraph between any two reachable vertices. -/
private lemma kempeReach_exists_nodup_walk {m : ℕ} {S : Finset E} {col : E → Fin m}
    {α β : Fin m} {x0 x1 : L ⊕ R} (hreach : B.KempeReach S col α β x0 x1) :
    ∃ (k : ℕ) (es : List E) (xs : List (L ⊕ R)),
      es.length = k ∧ es.Nodup ∧ (∀ e ∈ es, e ∈ S ∧ (col e = α ∨ col e = β)) ∧
      xs.length = k + 1 ∧ xs.head? = some x0 ∧ xs.getLast? = some x1 ∧
      ∀ i < k, ∃ e a b, es[i]? = some e ∧ xs[i]? = some a ∧ xs[i + 1]? = some b ∧
        ((a = Sum.inl (B.left e) ∧ b = Sum.inr (B.right e)) ∨
         (a = Sum.inr (B.right e) ∧ b = Sum.inl (B.left e))) := by
  classical
  have hex : ∃ k : ℕ, ∃ (es : List E) (xs : List (L ⊕ R)),
      es.length = k ∧ (∀ e ∈ es, e ∈ S ∧ (col e = α ∨ col e = β)) ∧
      xs.length = k + 1 ∧ xs.head? = some x0 ∧ xs.getLast? = some x1 ∧
      ∀ i < k, ∃ e a b, es[i]? = some e ∧ xs[i]? = some a ∧ xs[i + 1]? = some b ∧
        ((a = Sum.inl (B.left e) ∧ b = Sum.inr (B.right e)) ∨
         (a = Sum.inr (B.right e) ∧ b = Sum.inl (B.left e))) := by
    suffices hgen : ∀ x, B.KempeReach S col α β x0 x →
        ∃ k : ℕ, ∃ (es : List E) (xs : List (L ⊕ R)),
          es.length = k ∧ (∀ e ∈ es, e ∈ S ∧ (col e = α ∨ col e = β)) ∧
          xs.length = k + 1 ∧ xs.head? = some x0 ∧ xs.getLast? = some x ∧
          ∀ i < k, ∃ e a b, es[i]? = some e ∧ xs[i]? = some a ∧ xs[i + 1]? = some b ∧
            ((a = Sum.inl (B.left e) ∧ b = Sum.inr (B.right e)) ∨
             (a = Sum.inr (B.right e) ∧ b = Sum.inl (B.left e))) from hgen x1 hreach
    intro x hx
    induction hx with
    | refl => exact ⟨0, [], [x0], rfl, by simp, rfl, rfl, rfl, fun i hi => by omega⟩
    | @tail y z _ hyz ih =>
      rcases ih with ⟨k, es, xs, hlen_es, hes, hlen_xs, hhead, hlast, hstep⟩
      rcases hyz with ⟨e, heS, hcol, hends⟩
      refine ⟨k + 1, es ++ [e], xs ++ [z], by simp [hlen_es], ?_, by simp [hlen_xs], ?_, by simp, ?_⟩
      · intro f hf
        rcases List.mem_append.mp hf with h1 | h2
        · exact hes f h1
        · rw [List.mem_singleton.mp h2]; exact ⟨heS, hcol⟩
      · cases xs with
        | nil => simp at hlen_xs
        | cons a t => simpa using hhead
      · intro i hi
        by_cases hlt : i < k
        · rcases hstep i hlt with ⟨e0, a, b, h1, h2, h3, h4⟩
          refine ⟨e0, a, b, ?_, ?_, ?_, h4⟩
          · rw [List.getElem?_append_left (by omega)]; exact h1
          · rw [List.getElem?_append_left (by omega)]; exact h2
          · rw [List.getElem?_append_left (by omega)]; exact h3
        · have hi_eq : i = k := by omega
          subst hi_eq
          refine ⟨e, y, z, ?_, ?_, ?_, hends⟩
          · rw [List.getElem?_append_right (by omega), hlen_es, Nat.sub_self]; rfl
          · rw [List.getElem?_append_left (by omega)]
            have hlast' : xs[xs.length - 1]? = some y := by rw [← List.getLast?_eq_getElem?]; exact hlast
            rwa [hlen_xs, Nat.add_sub_cancel] at hlast'
          · rw [List.getElem?_append_right (by omega), hlen_xs, Nat.sub_self]; rfl
  rcases Nat.find_spec hex with ⟨es, xs, hlen_es, hes, hlen_xs, hhead, hlast, hstep⟩
  set k0 := Nat.find hex
  have hnodup : es.Nodup := by
    by_contra hnd
    rw [List.nodup_iff_injective_getElem] at hnd
    unfold Function.Injective at hnd
    push Not at hnd
    rcases hnd with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    wlog hij : i < j generalizing i j
    · exact this j hj i hi heq.symm hne.symm hne'.symm (by omega)
    rcases hstep i (by omega) with ⟨ei, ai, bi, hEi, hAi, hBi, hEndsI⟩
    rcases hstep j (by omega) with ⟨ej, aj, bj, hEj, hAj, hBj, hEndsJ⟩
    have hei_eq : ei = es[i] := Option.some.inj (hEi.symm.trans (List.getElem?_eq_getElem hi))
    have hej_eq : ej = es[j] := Option.some.inj (hEj.symm.trans (List.getElem?_eq_getElem hj))
    have heij : ei = ej := hei_eq.trans (heq.trans hej_eq.symm)
    subst heij
    have hcases : xs[i]? = xs[j]? ∨ xs[i]? = xs[j + 1]? := by
      rw [hAi, hAj, hBj]
      rcases hEndsI with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hEndsJ with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl (congrArg some (h1.trans h3.symm))
      · exact Or.inr (congrArg some (h1.trans h4.symm))
      · exact Or.inr (congrArg some (h1.trans h4.symm))
      · exact Or.inl (congrArg some (h1.trans h3.symm))
    have splice : ∀ p : ℕ, i < p → p ≤ k0 → xs[i]? = xs[p]? → False := by
      intro p hip hp hveq
      let es' := es.take i ++ es.drop p
      let xs' := xs.take i ++ xs.drop p
      have hti : (es.take i).length = i := by simp [hlen_es]; omega
      have hxti : (xs.take i).length = i := by simp [hlen_xs]; omega
      have hlen' : es'.length = i + (k0 - p) := by simp [es', hti, hlen_es]
      have hlt_k0 : es'.length < k0 := by omega
      apply Nat.find_min hex hlt_k0
      refine ⟨es', xs', rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hes e (List.mem_of_mem_take h1)
        · exact hes e (List.mem_of_mem_drop h2)
      · simp [es', xs', hti, hxti, hlen_es, hlen_xs]; omega
      · by_cases hi0 : i = 0
        · subst hi0
          have hdrop : (xs.drop p).head? = xs[p]? := by rw [List.head?_drop]
          have hv0 : xs.head? = xs[0]? := List.head?_eq_getElem?
          simpa [xs', hdrop, ← hveq, ← hv0] using hhead
        · have hne : xs.take i ≠ [] := by
            intro h; have := congrArg List.length h; rw [hxti] at this; exact hi0 this
          rw [show xs' = xs.take i ++ xs.drop p from rfl, List.head?_append_of_ne_nil _ hne,
            List.head?_take]
          simp [hi0, hhead]
      · have hne : xs.drop p ≠ [] := by
          intro h; have := congrArg List.length h; simp [hlen_xs] at this; omega
        rw [show xs' = xs.take i ++ xs.drop p from rfl, List.getLast?_append_of_ne_nil _ hne,
          List.getLast?_drop]
        have hnotle : ¬ xs.length ≤ p := by omega
        simp [hnotle, hlast]
      · intro t ht
        rw [hlen'] at ht
        by_cases htl : t < i
        · rcases hstep t (by omega) with ⟨e0, a, b0, hLt, hvat, hvbt, he0⟩
          refine ⟨e0, a, b0, ?_, ?_, ?_, he0⟩
          · rw [show es' = es.take i ++ es.drop p from rfl, List.getElem?_append_left (by omega),
              List.getElem?_take_of_lt htl]; exact hLt
          · rw [show xs' = xs.take i ++ xs.drop p from rfl, List.getElem?_append_left (by omega),
              List.getElem?_take_of_lt htl]; exact hvat
          · by_cases htl1 : t + 1 < i
            · rw [show xs' = xs.take i ++ xs.drop p from rfl, List.getElem?_append_left (by omega),
                List.getElem?_take_of_lt htl1]; exact hvbt
            · have ht1 : t + 1 = i := by omega
              rw [show xs' = xs.take i ++ xs.drop p from rfl, List.getElem?_append_right (by omega),
                hxti, ht1, Nat.sub_self, List.getElem?_drop, Nat.add_zero, ← hveq]
              simpa [ht1] using hvbt
        · rcases hstep (p + (t - i)) (by omega) with ⟨e0, a, b0, hLt, hvat, hvbt, he0⟩
          refine ⟨e0, a, b0, ?_, ?_, ?_, he0⟩
          · rw [show es' = es.take i ++ es.drop p from rfl, List.getElem?_append_right (by omega),
              hti, List.getElem?_drop]; exact hLt
          · rw [show xs' = xs.take i ++ xs.drop p from rfl, List.getElem?_append_right (by omega),
              hxti, List.getElem?_drop]; exact hvat
          · rw [show xs' = xs.take i ++ xs.drop p from rfl, List.getElem?_append_right (by omega),
              hxti, List.getElem?_drop]
            have : p + (t + 1 - i) = p + (t - i) + 1 := by omega
            rw [this]; exact hvbt
    rcases hcases with hEq1 | hEq2
    · exact splice j hij (by omega) hEq1
    · exact splice (j + 1) (by omega) (by omega) hEq2
  exact ⟨k0, es, xs, hlen_es, hnodup, hes, hlen_xs, hhead, hlast, hstep⟩

/-- Helper: along any edge-nodup `(α, β)`-Kempe walk starting with an edge of color `α`,
edges at even indices have color `α` and edges at odd indices have color `β`. -/
private lemma nodup_kempe_walk_colors {m : ℕ} {S : Finset E} {col : E → Fin m}
    (hprop : B.IsProperColoring S col) {α β : Fin m} {k : ℕ} {es : List E} {xs : List (L ⊕ R)}
    (hlen_es : es.length = k) (hnodup : es.Nodup)
    (hes : ∀ e ∈ es, e ∈ S ∧ (col e = α ∨ col e = β))
    (hstep : ∀ i < k, ∃ e a b, es[i]? = some e ∧ xs[i]? = some a ∧ xs[i + 1]? = some b ∧
      ((a = Sum.inl (B.left e) ∧ b = Sum.inr (B.right e)) ∨
       (a = Sum.inr (B.right e) ∧ b = Sum.inl (B.left e))))
    (hfirst : ∀ f0, es[0]? = some f0 → col f0 = α) :
    ∀ t < k, ∃ f, es[t]? = some f ∧ (if t % 2 = 0 then col f = α else col f = β) := by
  intro t
  induction t with
  | zero =>
    intro ht
    rcases hstep 0 ht with ⟨f0, _, _, hE0, _, _, _⟩
    exact ⟨f0, hE0, by simp [hfirst f0 hE0]⟩
  | succ t iht =>
    intro ht
    rcases iht (by omega) with ⟨f1, hE1, hC1⟩
    rcases hstep t (by omega) with ⟨f1', a1, b1, hE1', _, hB1, hEnds1⟩
    rcases hstep (t + 1) ht with ⟨f2, a2, b2, hE2, hA2, _, hEnds2⟩
    have hf1eq : f1' = f1 := Option.some.inj (hE1'.symm.trans hE1)
    rcases hf1eq with rfl
    have hab : b1 = a2 := Option.some.inj (hB1.symm.trans hA2)
    rcases hab with rfl
    have hf1_mem := hes f1' (List.mem_of_getElem? hE1)
    have hf2_mem := hes f2 (List.mem_of_getElem? hE2)
    have hne12 : f1' ≠ f2 := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have h1 : es[t]'(by omega) = f1' := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hE1)
      have h2 : es[t + 1]'(by omega) = f2 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hE2)
      have hfin := hinj (a₁ := ⟨t, by omega⟩) (a₂ := ⟨t + 1, by omega⟩) (by dsimp only; rw [h1, h2, heq])
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hcol_ne : col f1' ≠ col f2 := by
      rcases hEnds1 with ⟨_, hb1⟩ | ⟨_, hb1⟩ <;> rcases hEnds2 with ⟨ha2, _⟩ | ⟨ha2, _⟩
      · rw [hb1] at ha2; cases ha2
      · rw [hb1] at ha2; exact (hprop f1' hf1_mem.1 f2 hf2_mem.1 hne12).2 (Sum.inr.inj ha2)
      · rw [hb1] at ha2; exact (hprop f1' hf1_mem.1 f2 hf2_mem.1 hne12).1 (Sum.inl.inj ha2)
      · rw [hb1] at ha2; cases ha2
    refine ⟨f2, hE2, ?_⟩
    by_cases ht2 : t % 2 = 0
    · simp only [ht2, ↓reduceIte] at hC1
      have ht1 : (t + 1) % 2 ≠ 0 := by omega
      simp only [ht1, ↓reduceIte]
      rcases hf2_mem.2 with hα | hβ
      · exact absurd (hC1.trans hα.symm) hcol_ne
      · exact hβ
    · simp only [ht2, ↓reduceIte] at hC1
      have ht1 : (t + 1) % 2 = 0 := by omega
      simp only [ht1, ↓reduceIte]
      rcases hf2_mem.2 with hα | hβ
      · exact hα
      · exact absurd (hC1.trans hβ.symm) hcol_ne

/-- Key bipartite Kempe parity lemma (R to L): if `v ∈ R` misses color `β`, then every
`u ∈ L` reachable from `Sum.inr v` in the `(α, β)`-Kempe subgraph has color `α`. -/
lemma kempeReach_right_missing_beta_has_alpha {m : ℕ} {S : Finset E} {col : E → Fin m}
    (hprop : B.IsProperColoring S col) {α β : Fin m}
    {v : R} (hmissR : ¬ B.HasColorR S col v β)
    {u : L} (hreach : B.KempeReach S col α β (Sum.inr v) (Sum.inl u)) :
    B.HasColorL S col u α := by
  rcases kempeReach_exists_nodup_walk B hreach with
    ⟨k0, es, xs, hlen_es, hnodup, hes, hlen_xs, hhead, hlast, hstep⟩
  have hside : ∀ t ≤ k0, (t % 2 = 0 → ∃ w, xs[t]? = some (Sum.inr w)) ∧
      (t % 2 = 1 → ∃ w, xs[t]? = some (Sum.inl w)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨v, List.head?_eq_getElem?.symm.trans hhead⟩, fun h => by omega⟩
    | succ t iht =>
      intro ht
      have hprev := iht (by omega)
      rcases hstep t (by omega) with ⟨ft, at_, bt, _, hAt, hBt, hEndst⟩
      constructor
      · intro hev
        rcases hprev.2 (by omega) with ⟨w, hw⟩
        have ha : at_ = Sum.inl w := Option.some.inj (hAt.symm.trans hw)
        rcases hEndst with ⟨_, hbt⟩ | ⟨hbad, _⟩
        · exact ⟨B.right ft, hbt ▸ hBt⟩
        · rw [ha] at hbad; cases hbad
      · intro hodd
        rcases hprev.1 (by omega) with ⟨w, hw⟩
        have ha : at_ = Sum.inr w := Option.some.inj (hAt.symm.trans hw)
        rcases hEndst with ⟨hbad, _⟩ | ⟨_, hbt⟩
        · rw [ha] at hbad; cases hbad
        · exact ⟨B.left ft, hbt ▸ hBt⟩
  have hlast_idx : xs[k0]? = some (Sum.inl u) := by
    have := List.getLast?_eq_getElem? (l := xs)
    rw [hlen_xs, Nat.add_sub_cancel] at this
    exact this.symm.trans hlast
  have hk0_odd : k0 % 2 = 1 := by
    by_contra hne
    rcases (hside k0 (le_refl k0)).1 (by omega) with ⟨w, hw⟩
    have := Option.some.inj (hlast_idx.symm.trans hw)
    cases this
  have hk0_pos : 0 < k0 := by omega
  have hfirst : ∀ f0, es[0]? = some f0 → col f0 = α := by
    intro f0 hE0
    rcases hstep 0 hk0_pos with ⟨f0', a0, _, hE0', hA0, _, hEnds0⟩
    have hf0eq : f0' = f0 := Option.some.inj (hE0'.symm.trans hE0)
    rcases hf0eq with rfl
    have ha0 : a0 = Sum.inr v := Option.some.inj (hA0.symm.trans (List.head?_eq_getElem?.symm.trans hhead))
    rcases ha0 with rfl
    rcases hEnds0 with ⟨hbad, _⟩ | ⟨hr0, _⟩
    · cases hbad
    · rcases (hes f0' (List.mem_of_getElem? hE0)).2 with hα | hβ
      · exact hα
      · exact absurd ⟨f0', (hes f0' (List.mem_of_getElem? hE0)).1, (Sum.inr.inj hr0).symm, hβ⟩ hmissR
  rcases nodup_kempe_walk_colors B hprop hlen_es hnodup hes hstep hfirst (k0 - 1) (by omega) with
    ⟨e, hEe, hCe⟩
  rcases hstep (k0 - 1) (by omega) with ⟨e', a, b, hEe', _, hBb, hEndsb⟩
  have hee' : e' = e := Option.some.inj (hEe'.symm.trans hEe)
  rcases hee' with rfl
  have hb_eq : b = Sum.inl u := by
    have hk_eq : k0 - 1 + 1 = k0 := by omega
    rw [hk_eq] at hBb
    exact Option.some.inj (hBb.symm.trans hlast_idx)
  rcases hb_eq with rfl
  rcases hEndsb with ⟨_, hbad⟩ | ⟨_, hlu⟩
  · cases hbad
  · have heven : (k0 - 1) % 2 = 0 := by omega
    simp only [heven, ↓reduceIte] at hCe
    exact ⟨e', (hes e' (List.mem_of_getElem? hEe)).1, (Sum.inl.inj hlu).symm, hCe⟩

/-- Key bipartite Kempe parity lemma (L to L): if `u₁ ∈ L` misses color `β`, then every
distinct `u₂ ∈ L` reachable from `Sum.inl u₁` in the `(α, β)`-Kempe subgraph has color `β`. -/
lemma kempeReach_left_missing_beta_has_beta {m : ℕ} {S : Finset E} {col : E → Fin m}
    (hprop : B.IsProperColoring S col) {α β : Fin m}
    {u₁ u₂ : L} (hne : u₁ ≠ u₂) (hmissL : ¬ B.HasColorL S col u₁ β)
    (hreach : B.KempeReach S col α β (Sum.inl u₁) (Sum.inl u₂)) :
    B.HasColorL S col u₂ β := by
  rcases kempeReach_exists_nodup_walk B hreach with
    ⟨k0, es, xs, hlen_es, hnodup, hes, hlen_xs, hhead, hlast, hstep⟩
  have hside : ∀ t ≤ k0, (t % 2 = 0 → ∃ w, xs[t]? = some (Sum.inl w)) ∧
      (t % 2 = 1 → ∃ w, xs[t]? = some (Sum.inr w)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨u₁, List.head?_eq_getElem?.symm.trans hhead⟩, fun h => by omega⟩
    | succ t iht =>
      intro ht
      have hprev := iht (by omega)
      rcases hstep t (by omega) with ⟨ft, at_, bt, _, hAt, hBt, hEndst⟩
      constructor
      · intro hev
        rcases hprev.2 (by omega) with ⟨w, hw⟩
        have ha : at_ = Sum.inr w := Option.some.inj (hAt.symm.trans hw)
        rcases hEndst with ⟨hbad, _⟩ | ⟨_, hbt⟩
        · rw [ha] at hbad; cases hbad
        · exact ⟨B.left ft, hbt ▸ hBt⟩
      · intro hodd
        rcases hprev.1 (by omega) with ⟨w, hw⟩
        have ha : at_ = Sum.inl w := Option.some.inj (hAt.symm.trans hw)
        rcases hEndst with ⟨_, hbt⟩ | ⟨hbad, _⟩
        · exact ⟨B.right ft, hbt ▸ hBt⟩
        · rw [ha] at hbad; cases hbad
  have hlast_idx : xs[k0]? = some (Sum.inl u₂) := by
    have := List.getLast?_eq_getElem? (l := xs)
    rw [hlen_xs, Nat.add_sub_cancel] at this
    exact this.symm.trans hlast
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk : k0 = 0 := by omega
    rw [hk] at hlast_idx
    have h0' : xs[0]? = some (Sum.inl u₁) := List.head?_eq_getElem?.symm.trans hhead
    exact hne (Sum.inl.inj (Option.some.inj (h0'.symm.trans hlast_idx)))
  have hk0_even : k0 % 2 = 0 := by
    by_contra hne_mod
    rcases (hside k0 (le_refl k0)).2 (by omega) with ⟨w, hw⟩
    have := Option.some.inj (hlast_idx.symm.trans hw)
    cases this
  have hfirst : ∀ f0, es[0]? = some f0 → col f0 = α := by
    intro f0 hE0
    rcases hstep 0 hk0_pos with ⟨f0', a0, _, hE0', hA0, _, hEnds0⟩
    have hf0eq : f0' = f0 := Option.some.inj (hE0'.symm.trans hE0)
    rcases hf0eq with rfl
    have ha0 : a0 = Sum.inl u₁ := Option.some.inj (hA0.symm.trans (List.head?_eq_getElem?.symm.trans hhead))
    rcases ha0 with rfl
    rcases hEnds0 with ⟨hl0, _⟩ | ⟨hbad, _⟩
    · rcases (hes f0' (List.mem_of_getElem? hE0)).2 with hα | hβ
      · exact hα
      · exact absurd ⟨f0', (hes f0' (List.mem_of_getElem? hE0)).1, (Sum.inl.inj hl0).symm, hβ⟩ hmissL
    · cases hbad
  rcases nodup_kempe_walk_colors B hprop hlen_es hnodup hes hstep hfirst (k0 - 1) (by omega) with
    ⟨e, hEe, hCe⟩
  rcases hstep (k0 - 1) (by omega) with ⟨e', a, b, hEe', _, hBb, hEndsb⟩
  have hee' : e' = e := Option.some.inj (hEe'.symm.trans hEe)
  rcases hee' with rfl
  have hb_eq : b = Sum.inl u₂ := by
    have hk_eq : k0 - 1 + 1 = k0 := by omega
    rw [hk_eq] at hBb
    exact Option.some.inj (hBb.symm.trans hlast_idx)
  rcases hb_eq with rfl
  rcases hEndsb with ⟨_, hbad⟩ | ⟨_, hlu⟩
  · cases hbad
  · have hodd : (k0 - 1) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte] at hCe
    exact ⟨e', (hes e' (List.mem_of_getElem? hEe)).1, (Sum.inl.inj hlu).symm, hCe⟩

variable [DecidableEq L] [DecidableEq R] [DecidableEq E]

/-- **Kőnig's Edge Coloring Theorem** (for `m > 0`):
Every finite bipartite multigraph of maximum degree at most `m` admits a proper `m`-edge-coloring. -/
theorem konig_edge_coloring {m : ℕ} (hm : 0 < m) (S : Finset E)
    (hL : ∀ u : L, B.degL S u ≤ m) (hR : ∀ v : R, B.degR S v ≤ m) :
    ∃ col : E → Fin m, B.IsProperColoring S col := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨fun _ => ⟨0, hm⟩, fun e he => absurd he (Finset.notMem_empty e)⟩
  | @insert e0 S he0 ih =>
    have hL' : ∀ u : L, B.degL S u ≤ m := fun u =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e0 S))) (hL u)
    have hR' : ∀ v : R, B.degR S v ≤ m := fun v =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e0 S))) (hR v)
    rcases ih hL' hR' with ⟨col, hprop⟩
    have hdegL_lt : B.degL S (B.left e0) < m := by
      have hle := hL (B.left e0)
      have hcard : B.degL (insert e0 S) (B.left e0) = B.degL S (B.left e0) + 1 := by
        unfold degL
        rw [Finset.filter_insert]
        simp only [↓reduceIte, Finset.card_insert_of_notMem (by simp [he0] : e0 ∉ S.filter _)]
      omega
    have hdegR_lt : B.degR S (B.right e0) < m := by
      have hle := hR (B.right e0)
      have hcard : B.degR (insert e0 S) (B.right e0) = B.degR S (B.right e0) + 1 := by
        unfold degR
        rw [Finset.filter_insert]
        simp only [↓reduceIte, Finset.card_insert_of_notMem (by simp [he0] : e0 ∉ S.filter _)]
      omega
    rcases exists_missing_colorL B (B.left e0) hdegL_lt with ⟨α, hmissL⟩
    rcases exists_missing_colorR B (B.right e0) hdegR_lt with ⟨β, hmissR⟩
    have extend_with : ∀ (col' : E → Fin m) (γ : Fin m),
        B.IsProperColoring S col' →
        ¬ B.HasColorL S col' (B.left e0) γ →
        ¬ B.HasColorR S col' (B.right e0) γ →
        ∃ col'' : E → Fin m, B.IsProperColoring (insert e0 S) col'' := by
      intro col' γ hprop' hml hmr
      refine ⟨fun e => if e = e0 then γ else col' e, ?_⟩
      intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_insert.mp he₁ with rfl | h1S <;> rcases Finset.mem_insert.mp he₂ with rfl | h2S
      · exact absurd rfl hne
      · simp only [↓reduceIte, hne.symm]
        exact ⟨fun hl heq => hml ⟨e₂, h2S, hl.symm, heq.symm⟩,
               fun hr heq => hmr ⟨e₂, h2S, hr.symm, heq.symm⟩⟩
      · simp only [↓reduceIte, hne]
        exact ⟨fun hl heq => hml ⟨e₁, h1S, hl, heq⟩,
               fun hr heq => hmr ⟨e₁, h1S, hr, heq⟩⟩
      · have h1ne : e₁ ≠ e0 := fun h => he0 (h ▸ h1S)
        have h2ne : e₂ ≠ e0 := fun h => he0 (h ▸ h2S)
        simp only [h1ne, h2ne, ↓reduceIte]
        exact hprop' e₁ h1S e₂ h2S hne
    by_cases hαβ : α = β
    · subst hαβ; exact extend_with col α hprop hmissL hmissR
    · let col' := B.kempeSwap S col α β (Sum.inr (B.right e0))
      have hprop' : B.IsProperColoring S col' := isProperColoring_kempeSwap B hprop α β _
      have hnotreach : ¬ B.KempeReach S col α β (Sum.inr (B.right e0)) (Sum.inl (B.left e0)) :=
        fun hr => hmissL (kempeReach_right_missing_beta_has_alpha B hprop hmissR hr)
      have hmissL' : ¬ B.HasColorL S col' (B.left e0) α := by
        rintro ⟨e, heS, hl, hce⟩
        simp only [col', kempeSwap, hl, hnotreach, ↓reduceIte] at hce
        exact hmissL ⟨e, heS, hl, hce⟩
      have hmissR' : ¬ B.HasColorR S col' (B.right e0) α := by
        rintro ⟨e, heS, hr, hce⟩
        rw [show col' e = _ from kempeSwap_eq_right B α β _ heS, hr] at hce
        simp only [KempeReach, Relation.ReflTransGen.refl, ↓reduceIte] at hce
        split_ifs at hce with h1 h2
        · exact hαβ hce.symm
        · exact hmissR ⟨e, heS, hr, h2⟩
        · exact h1 hce
      exact extend_with col' α hprop' hmissL' hmissR'

/-- **Equitable Bipartite Edge Coloring** (for `m > 0`):
Every finite bipartite multigraph of maximum degree at most `m` admits a proper `m`-edge-coloring
whose color classes differ in size by at most `1`. -/
theorem equitable_bipartite_edge_coloring {m : ℕ} (hm : 0 < m) (S : Finset E)
    (hL : ∀ u : L, B.degL S u ≤ m) (hR : ∀ v : R, B.degR S v ≤ m) :
    ∃ col : E → Fin m, B.IsProperColoring S col ∧
      ∀ c₁ c₂ : Fin m, (S.filter (fun e => col e = c₁)).card ≤ (S.filter (fun e => col e = c₂)).card + 1 := by
  classical
  let energy (col : E → Fin m) : ℕ :=
    ∑ c : Fin m, ((S.filter (fun e => col e = c)).card) ^ 2
  have hex : ∃ k, ∃ col : E → Fin m, B.IsProperColoring S col ∧ energy col = k := by
    rcases konig_edge_coloring B hm S hL hR with ⟨col, hprop⟩
    exact ⟨energy col, col, hprop, rfl⟩
  rcases Nat.find_spec hex with ⟨col, hprop, hEeq⟩
  refine ⟨col, hprop, ?_⟩
  intro α β
  by_contra hgt
  have hge : (S.filter (fun e => col e = β)).card + 2 ≤ (S.filter (fun e => col e = α)).card := by omega
  have hαβ : α ≠ β := by intro h; subst h; omega
  let Eα := S.filter (fun e => col e = α)
  let Eβ := S.filter (fun e => col e = β)
  let compL (x0 : L ⊕ R) : Finset E := S.filter (fun e =>
    (col e = α ∨ col e = β) ∧ B.KempeReach S col α β x0 (Sum.inl (B.left e)))
  let compα (x0 : L ⊕ R) : Finset E := Eα.filter (fun e => B.KempeReach S col α β x0 (Sum.inl (B.left e)))
  let compβ (x0 : L ⊕ R) : Finset E := Eβ.filter (fun e => B.KempeReach S col α β x0 (Sum.inl (B.left e)))
  have hex_comp : ∃ x0 : L ⊕ R, (compβ x0).card < (compα x0).card := by
    by_contra hno
    push Not at hno
    let reps : Finset (Finset E) := (Eα ∪ Eβ).image (fun e => compL (Sum.inl (B.left e)))
    have hcomp_eq : ∀ e₁ ∈ Eα ∪ Eβ, ∀ e₂ ∈ Eα ∪ Eβ,
        compL (Sum.inl (B.left e₁)) = compL (Sum.inl (B.left e₂)) ↔
          B.KempeReach S col α β (Sum.inl (B.left e₁)) (Sum.inl (B.left e₂)) := by
      intro e₁ he₁ e₂ he₂
      have he₁' : e₁ ∈ S ∧ (col e₁ = α ∨ col e₁ = β) := by
        rcases Finset.mem_union.mp he₁ with h | h <;>
          [exact ⟨(Finset.mem_filter.mp h).1, Or.inl (Finset.mem_filter.mp h).2⟩;
           exact ⟨(Finset.mem_filter.mp h).1, Or.inr (Finset.mem_filter.mp h).2⟩]
      have he₂' : e₂ ∈ S ∧ (col e₂ = α ∨ col e₂ = β) := by
        rcases Finset.mem_union.mp he₂ with h | h <;>
          [exact ⟨(Finset.mem_filter.mp h).1, Or.inl (Finset.mem_filter.mp h).2⟩;
           exact ⟨(Finset.mem_filter.mp h).1, Or.inr (Finset.mem_filter.mp h).2⟩]
      constructor
      · intro h
        have hm : e₂ ∈ compL (Sum.inl (B.left e₁)) := by
          rw [h]; exact Finset.mem_filter.mpr ⟨he₂'.1, he₂'.2, Relation.ReflTransGen.refl⟩
        exact (Finset.mem_filter.mp hm).2.2
      · intro hr
        ext f
        simp only [compL, Finset.mem_filter]
        exact ⟨fun ⟨hfS, hfc, h1⟩ => ⟨hfS, hfc, (KempeReach.symm B hr).trans h1⟩,
               fun ⟨hfS, hfc, h2⟩ => ⟨hfS, hfc, hr.trans h2⟩⟩
    have hcard_le : ∀ C ∈ reps, (C.filter (fun e => col e = α)).card ≤ (C.filter (fun e => col e = β)).card := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨e0, _, rfl⟩
      have h1 : (compL (Sum.inl (B.left e0))).filter (fun e => col e = α) = compα (Sum.inl (B.left e0)) := by
        ext e; simp only [compL, compα, Eα, Finset.mem_filter]; tauto
      have h2 : (compL (Sum.inl (B.left e0))).filter (fun e => col e = β) = compβ (Sum.inl (B.left e0)) := by
        ext e; simp only [compL, compβ, Eβ, Finset.mem_filter]; tauto
      rw [h1, h2]; exact hno (Sum.inl (B.left e0))
    have hdisj : Set.PairwiseDisjoint (reps : Set (Finset E)) (fun C => C) := by
      intro C₁ hC₁ C₂ hC₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro f hf1 hf2
      rcases Finset.mem_image.mp hC₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨e₂, he₂, rfl⟩
      have hr1 := (Finset.mem_filter.mp hf1).2.2
      have hr2 := (Finset.mem_filter.mp hf2).2.2
      exact hne ((hcomp_eq e₁ he₁ e₂ he₂).mpr (hr1.trans (KempeReach.symm B hr2)))
    have hbiα : reps.biUnion (fun C => C.filter (fun e => col e = α)) = Eα := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, reps, Finset.mem_image]
      constructor
      · rintro ⟨C, ⟨e0, _, rfl⟩, hf, hcol⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hcol⟩
      · intro heα
        rcases Finset.mem_filter.mp heα with ⟨heS, hcol⟩
        refine ⟨compL (Sum.inl (B.left e)), ⟨e, Finset.mem_union_left _ heα, rfl⟩, ?_, hcol⟩
        exact Finset.mem_filter.mpr ⟨heS, Or.inl hcol, Relation.ReflTransGen.refl⟩
    have hbiβ : reps.biUnion (fun C => C.filter (fun e => col e = β)) = Eβ := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, reps, Finset.mem_image]
      constructor
      · rintro ⟨C, ⟨e0, _, rfl⟩, hf, hcol⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hcol⟩
      · intro heβ
        rcases Finset.mem_filter.mp heβ with ⟨heS, hcol⟩
        refine ⟨compL (Sum.inl (B.left e)), ⟨e, Finset.mem_union_right _ heβ, rfl⟩, ?_, hcol⟩
        exact Finset.mem_filter.mpr ⟨heS, Or.inr hcol, Relation.ReflTransGen.refl⟩
    have hdisjα : Set.PairwiseDisjoint (reps : Set (Finset E)) (fun C => C.filter (fun e => col e = α)) :=
      fun C₁ h1 C₂ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisjβ : Set.PairwiseDisjoint (reps : Set (Finset E)) (fun C => C.filter (fun e => col e = β)) :=
      fun C₁ h1 C₂ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have htot : Eα.card ≤ Eβ.card := by
      rw [← hbiα, ← hbiβ, Finset.card_biUnion hdisjα, Finset.card_biUnion hdisjβ]
      exact Finset.sum_le_sum hcard_le
    dsimp only [Eα, Eβ] at htot
    omega
  rcases hex_comp with ⟨x0, hlt_comp⟩
  have hcomp_diff : (compα x0).card ≤ (compβ x0).card + 1 := by
    have hat_most_one : ∀ e₁ ∈ compα x0, ∀ e₂ ∈ compα x0,
        (¬ B.HasColorL S col (B.left e₁) β) → (¬ B.HasColorL S col (B.left e₂) β) → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hm1 hm2
      by_contra hne
      have he₁S : e₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
      have he₂S : e₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
      have hc₁ : col e₁ = α := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
      have hc₂ : col e₂ = α := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
      have hlne : B.left e₁ ≠ B.left e₂ := fun hl => (hprop e₁ he₁S e₂ he₂S hne).1 hl (hc₁.trans hc₂.symm)
      have hreach12 : B.KempeReach S col α β (Sum.inl (B.left e₁)) (Sum.inl (B.left e₂)) :=
        (KempeReach.symm B (Finset.mem_filter.mp he₁).2).trans (Finset.mem_filter.mp he₂).2
      exact hm2 (kempeReach_left_missing_beta_has_beta B hprop hlne hm1 hreach12)
    let withβ := (compα x0).filter (fun e => B.HasColorL S col (B.left e) β)
    let withoutβ := (compα x0).filter (fun e => ¬ B.HasColorL S col (B.left e) β)
    have hcard_wo : withoutβ.card ≤ 1 := Finset.card_le_one.mpr fun e₁ h1 e₂ h2 =>
      hat_most_one e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hcard_w : withβ.card ≤ (compβ x0).card := by
      have hsub : withβ.image B.left ⊆ (compβ x0).image B.left := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heα, ⟨f, hfS, hfl, hfβ⟩⟩
        refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfS, hfβ⟩, ?_⟩, hfl⟩
        rw [hfl]; exact (Finset.mem_filter.mp heα).2
      have hinjα : Set.InjOn B.left (withβ : Set E) := by
        intro e₁ h1 e₂ h2 hl
        by_contra hne
        have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        have h2' := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        exact (hprop e₁ h1'.1 e₂ h2'.1 hne).1 hl (h1'.2.trans h2'.2.symm)
      calc withβ.card = (withβ.image B.left).card := (Finset.card_image_of_injOn hinjα).symm
        _ ≤ ((compβ x0).image B.left).card := Finset.card_le_card hsub
        _ ≤ (compβ x0).card := Finset.card_image_le
    have hsum_card : withβ.card + withoutβ.card = (compα x0).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [withβ, withoutβ, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    omega
  have hcomp_exact : (compα x0).card = (compβ x0).card + 1 := by omega
  let col' := B.kempeSwap S col α β x0
  have hprop' : B.IsProperColoring S col' := isProperColoring_kempeSwap B hprop α β x0
  have hcard_α' : (S.filter (fun e => col' e = α)).card + 1 = Eα.card := by
    have heq : S.filter (fun e => col' e = α) = (Eα \ compα x0) ∪ compβ x0 := by
      ext e
      simp only [col', kempeSwap, Eα, Eβ, compα, compβ, Finset.mem_filter, Finset.mem_union,
        Finset.mem_sdiff]
      by_cases hr : B.KempeReach S col α β x0 (Sum.inl (B.left e))
      · simp only [hr, ↓reduceIte, and_true]
        split_ifs with h1 h2
        · constructor
          · intro h; exact absurd h.2 hαβ.symm
          · rintro (⟨⟨heS, _⟩, hn⟩ | ⟨_, hβ⟩)
            · exact absurd ⟨heS, h1⟩ hn
            · exact absurd (h1.symm.trans hβ) hαβ
        · constructor
          · intro ⟨heS, _⟩; exact Or.inr ⟨heS, h2⟩
          · rintro (⟨⟨_, hα⟩, _⟩ | ⟨heS, _⟩)
            · exact absurd hα h1
            · exact ⟨heS, rfl⟩
        · constructor
          · intro ⟨_, hα⟩; exact absurd hα h1
          · rintro (⟨⟨_, hα⟩, _⟩ | ⟨_, hβ⟩)
            · exact absurd hα h1
            · exact absurd hβ h2
      · simp only [hr, ↓reduceIte, and_false, or_false]
        tauto
    have hdisj : Disjoint (Eα \ compα x0) (compβ x0) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hα := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have hβ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      exact hαβ (hα.symm.trans hβ)
    have hsub : compα x0 ⊆ Eα := Finset.filter_subset _ _
    have hle : (compα x0).card ≤ Eα.card := Finset.card_le_card hsub
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]
    omega
  have hcard_β' : (S.filter (fun e => col' e = β)).card = Eβ.card + 1 := by
    have heq : S.filter (fun e => col' e = β) = (Eβ \ compβ x0) ∪ compα x0 := by
      ext e
      simp only [col', kempeSwap, Eα, Eβ, compα, compβ, Finset.mem_filter, Finset.mem_union,
        Finset.mem_sdiff]
      by_cases hr : B.KempeReach S col α β x0 (Sum.inl (B.left e))
      · simp only [hr, ↓reduceIte, and_true]
        split_ifs with h1 h2
        · constructor
          · intro ⟨heS, _⟩; exact Or.inr ⟨heS, h1⟩
          · rintro (⟨⟨_, hβ⟩, _⟩ | ⟨heS, _⟩)
            · exact absurd (h1.symm.trans hβ) hαβ
            · exact ⟨heS, rfl⟩
        · constructor
          · intro h; exact absurd h.2 hαβ
          · rintro (⟨⟨heS, _⟩, hn⟩ | ⟨_, hα⟩)
            · exact absurd ⟨heS, h2⟩ hn
            · exact absurd hα h1
        · constructor
          · intro ⟨_, hβ⟩; exact absurd hβ h2
          · rintro (⟨⟨_, hβ⟩, _⟩ | ⟨_, hα⟩)
            · exact absurd hβ h2
            · exact absurd hα h1
      · simp only [hr, ↓reduceIte, and_false, or_false]
        tauto
    have hdisj : Disjoint (Eβ \ compβ x0) (compα x0) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hβ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have hα := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      exact hαβ (hα.symm.trans hβ)
    have hsub : compβ x0 ⊆ Eβ := Finset.filter_subset _ _
    have hle : (compβ x0).card ≤ Eβ.card := Finset.card_le_card hsub
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]
    omega
  have hcard_other : ∀ c : Fin m, c ≠ α → c ≠ β →
      (S.filter (fun e => col' e = c)).card = (S.filter (fun e => col e = c)).card := by
    intro c hcα hcβ
    congr 1; ext e
    simp only [col', kempeSwap, Finset.mem_filter, and_congr_right_iff]
    intro _
    split_ifs with hr h1 h2
    · exact ⟨fun h => absurd h.symm hcβ, fun h => absurd (h1.symm.trans h) hcα.symm⟩
    · exact ⟨fun h => absurd h.symm hcα, fun h => absurd (h2.symm.trans h) hcβ.symm⟩
    · rfl
    · rfl
  have hdrop : energy col' < energy col := by
    let rest := (Finset.univ.erase α).erase β
    have hsplit : ∀ f : Fin m → ℕ,
        (∑ c : Fin m, f c) = f α + f β + ∑ c ∈ rest, f c := by
      intro f
      have hβmem : β ∈ (Finset.univ : Finset (Fin m)).erase α :=
        Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α),
        ← Finset.add_sum_erase _ _ hβmem, add_assoc]
    dsimp only [energy]
    rw [hsplit, hsplit]
    have hrest_eq : (∑ c ∈ rest, (S.filter (fun e => col' e = c)).card ^ 2) =
        ∑ c ∈ rest, (S.filter (fun e => col e = c)).card ^ 2 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcβ : c ≠ β := (Finset.mem_erase.mp hc).1
      have hcα : c ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      rw [hcard_other c hcα hcβ]
    rw [hrest_eq]
    set a := (S.filter (fun e => col' e = α)).card
    set b := (S.filter (fun e => col e = β)).card
    have hEα_def : (S.filter (fun e => col e = α)).card = a + 1 := hcard_α'.symm
    have hβ'_eq : (S.filter (fun e => col' e = β)).card = b + 1 := hcard_β'
    rw [hβ'_eq, hEα_def]
    have hab : b + 1 ≤ a := by omega
    have hsq1 : a ^ 2 = a * a := sq a
    have hsq2 : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
      rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hsq3 : (a + 1) ^ 2 = a * a + 2 * a + 1 := by
      rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hsq4 : b ^ 2 = b * b := sq b
    omega
  exact Nat.find_min hex (hEeq ▸ hdrop) ⟨col', hprop', rfl⟩

/-- **Regular Bipartite Multigraph 1-Factorization**:
If every left vertex and every right vertex has degree `d` (`d > 0`), the edges partition
into `d` perfect matchings. -/
theorem regular_bipartite_factorization {d : ℕ} (hd : 0 < d) (S : Finset E)
    (hL : ∀ u : L, B.degL S u = d) (hR : ∀ v : R, B.degR S v = d) :
    ∃ col : E → Fin d,
      (∀ u : L, ∀ c : Fin d, (S.filter (fun e => B.left e = u ∧ col e = c)).card = 1) ∧
      (∀ v : R, ∀ c : Fin d, (S.filter (fun e => B.right e = v ∧ col e = c)).card = 1) := by
  classical
  rcases konig_edge_coloring B hd S (fun u => le_of_eq (hL u)) (fun v => le_of_eq (hR v)) with
    ⟨col, hprop⟩
  refine ⟨col, ?_, ?_⟩
  · intro u c
    have hle : ∀ c' : Fin d, (S.filter (fun e => B.left e = u ∧ col e = c')).card ≤ 1 := by
      intro c'
      refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
      by_contra hne
      rcases Finset.mem_filter.mp h1 with ⟨he₁, hl1, hc1⟩
      rcases Finset.mem_filter.mp h2 with ⟨he₂, hl2, hc2⟩
      exact (hprop e₁ he₁ e₂ he₂ hne).1 (hl1.trans hl2.symm) (hc1.trans hc2.symm)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d))
        (fun c' => S.filter (fun e => B.left e = u ∧ col e = c')) := by
      intro c1 _ c2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hbi : Finset.univ.biUnion (fun c' : Fin d => S.filter (fun e => B.left e = u ∧ col e = c')) =
        S.filter (fun e => B.left e = u) := by
      ext e; simp
    have hsum : (∑ c' : Fin d, (S.filter (fun e => B.left e = u ∧ col e = c')).card) = d := by
      rw [← Finset.card_biUnion hdisj, hbi]; exact hL u
    by_contra hne
    have hlt : (S.filter (fun e => B.left e = u ∧ col e = c)).card < 1 :=
      Nat.lt_of_le_of_ne (hle c) hne
    have hsum_lt : (∑ c' : Fin d, (S.filter (fun e => B.left e = u ∧ col e = c')).card) <
        ∑ _c' : Fin d, 1 :=
      Finset.sum_lt_sum (fun c' _ => hle c') ⟨c, Finset.mem_univ c, hlt⟩
    simp at hsum_lt
    omega
  · intro v c
    have hle : ∀ c' : Fin d, (S.filter (fun e => B.right e = v ∧ col e = c')).card ≤ 1 := by
      intro c'
      refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
      by_contra hne
      rcases Finset.mem_filter.mp h1 with ⟨he₁, hr1, hc1⟩
      rcases Finset.mem_filter.mp h2 with ⟨he₂, hr2, hc2⟩
      exact (hprop e₁ he₁ e₂ he₂ hne).2 (hr1.trans hr2.symm) (hc1.trans hc2.symm)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d))
        (fun c' => S.filter (fun e => B.right e = v ∧ col e = c')) := by
      intro c1 _ c2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hbi : Finset.univ.biUnion (fun c' : Fin d => S.filter (fun e => B.right e = v ∧ col e = c')) =
        S.filter (fun e => B.right e = v) := by
      ext e; simp
    have hsum : (∑ c' : Fin d, (S.filter (fun e => B.right e = v ∧ col e = c')).card) = d := by
      rw [← Finset.card_biUnion hdisj, hbi]; exact hR v
    by_contra hne
    have hlt : (S.filter (fun e => B.right e = v ∧ col e = c)).card < 1 :=
      Nat.lt_of_le_of_ne (hle c) hne
    have hsum_lt : (∑ c' : Fin d, (S.filter (fun e => B.right e = v ∧ col e = c')).card) <
        ∑ _c' : Fin d, 1 :=
      Finset.sum_lt_sum (fun c' _ => hle c') ⟨c, Finset.mem_univ c, hlt⟩
    simp at hsum_lt
    omega

end FinBipartite

end RotaSeries.Common
