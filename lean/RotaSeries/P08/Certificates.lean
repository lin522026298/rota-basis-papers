module

public import RotaSeries.P08.RowProblem
public import RotaSeries.P08.ColumnInstance
public import Mathlib.Data.Finset.Max

/-!
# Certificates for rooted connectedness in finite labelled graphs

Each vertex records a level strictly below the number of vertices and
one optional edge label. A nonroot vertex must give an incident edge
leading to a lower level. Labels need not have distinct endpoints.
-/

@[expose] public section

namespace RotaSeries.P08.Cert

open Finset

variable {V E : Type}

abbrev Spans (g : E → V × V) := Rows.crossesAll g

def Rooted (g : E → V × V) (r : V) :=
  ∀ c : V → Bool, c r = false → (∀ e, c (g e).1 = c (g e).2) → ∀ v, c v = false

theorem rooted_iff (g : E → V × V) (r : V) : Rooted g r ↔ Spans g := by
  constructor
  · intro h c hc x y
    cases hr : c r with
    | false =>
      exact (h c hr hc x).trans (h c hr hc y).symm
    | true =>
      have h' := h (fun v => !c v) (by simp [hr])
        (fun e => congrArg Bool.not (hc e))
      have hx : c x = true := by simpa using h' x
      have hy : c y = true := by simpa using h' y
      exact hx.trans hy.symm
  · exact fun h c hr hc v => (h c hc v r).trans hr

variable [Fintype V]

structure Witness (V E : Type) [Fintype V] where
  level : V → Fin (Fintype.card V)
  parent : V → Option E

def Down (g : E → V × V) (d : V → ℕ) (x : V) (e : E) :=
  ((g e).1 = x ∧ d (g e).2 < d x) ∨ ((g e).2 = x ∧ d (g e).1 < d x)

def Valid (g : E → V × V) (r : V) (w : Witness V E) :=
  (w.level r).val = 0 ∧ w.parent r = none ∧
  ∀ x, x ≠ r → ∃ e, w.parent x = some e ∧ Down g (fun v => (w.level v).val) x e

/-- A finite verifier. At each vertex it reads at most one edge label.
The level type enforces the size bound. -/
def verify [DecidableEq V] (g : E → V × V) (r : V) (w : Witness V E) : Bool :=
  decide (∀ x, (
    if x = r then (w.level x).val == 0 && (w.parent x).isNone
    else match w.parent x with
      | none => false
      | some e =>
        decide (((g e).1 = x ∧ (w.level (g e).2).val < (w.level x).val) ∨
          ((g e).2 = x ∧ (w.level (g e).1).val < (w.level x).val))) = true)

theorem verify_iff [DecidableEq V] (g : E → V × V) (r : V) (w : Witness V E) :
    verify g r w = true ↔ Valid g r w := by
  unfold verify
  rw [decide_eq_true_eq]
  constructor
  · intro h
    have hr := h r
    simp at hr
    refine ⟨hr.1,hr.2,?_⟩
    intro x hx
    have he := h x
    cases hp : w.parent x with
    | none => simp [hx,hp] at he
    | some e =>
      refine ⟨e,rfl,?_⟩
      simpa [hx,hp,Down] using he
  · rintro ⟨hr,hp,hw⟩ x
    by_cases hx : x = r
    · subst x; simp [hr,hp]
    · obtain ⟨e,he,hd⟩ := hw x hx
      simpa [hx,he,Down] using hd

theorem Valid.spans {g : E → V × V} {r : V} {w : Witness V E}
    (h : Valid g r w) : Spans g := by
  classical
  intro b hb
  have all (x) : b x = b r := by
    by_contra hbad
    let S := univ.filter (fun y => b y ≠ b r)
    have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,hbad⟩
    obtain ⟨y,hy,hmin⟩ := exists_min_image S (fun t => (w.level t).val) ⟨x,hx⟩
    have hyn := (mem_filter.mp hy).2
    obtain ⟨e,_,h₁|h₂⟩ := h.2.2 y (fun he => hyn (congrArg b he))
    · have he : b (g e).2 = b y := (hb e).symm.trans (congrArg b h₁.1)
      exact (Nat.not_lt_of_ge (hmin _ (mem_filter.mpr
        ⟨mem_univ _,fun ht => hyn (he.symm.trans ht)⟩))) h₁.2
    · have he : b (g e).1 = b y := (hb e).trans (congrArg b h₂.1)
      exact (Nat.not_lt_of_ge (hmin _ (mem_filter.mpr
        ⟨mem_univ _,fun ht => hyn (he.symm.trans ht)⟩))) h₂.2
  exact fun x y => (all x).trans (all y).symm

omit [Fintype V] in
private theorem crosses {g : E → V × V} (h : Spans g) {r : V} {S : Finset V}
    (hr : r ∈ S) {y : V} (hy : y ∉ S) :
    ∃ e, ((g e).1 ∉ S ∧ (g e).2 ∈ S) ∨ ((g e).2 ∉ S ∧ (g e).1 ∈ S) := by
  classical
  by_contra hn
  let c := fun x => decide (x ∈ S)
  have he (e) : Rows.joins c (g e) := by
    unfold Rows.joins c
    by_cases hu : (g e).1 ∈ S
    · have hv : (g e).2 ∈ S := by
        by_contra hv
        exact hn ⟨e,Or.inr ⟨hv,hu⟩⟩
      simp [hu,hv]
    · have hv : (g e).2 ∉ S := by
        intro hv
        exact hn ⟨e,Or.inl ⟨hu,hv⟩⟩
      simp [hu,hv]
  have hz := h c he r y
  simp [c,hr,hy] at hz

private def Growing (g : E → V × V) (r : V) (S : Finset V) :=
  r ∈ S ∧ ∃ d : V → ℕ, d r = 0 ∧
    ∀ x ∈ S, d x < S.card ∧ (x ≠ r → ∃ e,
      (g e).1 ∈ S ∧ (g e).2 ∈ S ∧ Down g d x e)

omit [Fintype V] in
private theorem grow [DecidableEq V] {g : E → V × V} {r : V} {S : Finset V}
    (h : Growing g r S) {x : V} (hx : x ∉ S) {e : E}
    (he : ((g e).1 = x ∧ (g e).2 ∈ S) ∨ ((g e).2 = x ∧ (g e).1 ∈ S)) :
    Growing g r (insert x S) := by
  obtain ⟨hr,d,h0,hd⟩ := h
  let d' := fun y => if y = x then S.card else d y
  have keep (y) (hy : y ∈ S) : d' y = d y := by
    have hne : y ≠ x := fun eq => hx (eq ▸ hy)
    simp [d',hne]
  refine ⟨mem_insert_of_mem hr,d',(keep _ hr).trans h0,?_⟩
  intro y hy
  rw [card_insert_of_notMem hx]
  rcases mem_insert.mp hy with rfl|hy
  · refine ⟨by simp [d'],fun _ => ⟨e,?_⟩⟩
    rcases he with ⟨he,hv⟩|⟨he,hu⟩
    · exact ⟨mem_insert.mpr (Or.inl he),mem_insert_of_mem hv,Or.inl
        ⟨he,by rw [keep _ hv];simpa [d'] using (hd _ hv).1⟩⟩
    · exact ⟨mem_insert_of_mem hu,mem_insert.mpr (Or.inl he),Or.inr
        ⟨he,by rw [keep _ hu];simpa [d'] using (hd _ hu).1⟩⟩
  · refine ⟨by rw [keep _ hy]; exact Nat.lt_succ_of_lt (hd _ hy).1,?_⟩
    intro hn
    obtain ⟨k,hu,hv,hk⟩ := (hd _ hy).2 hn
    refine ⟨k,mem_insert_of_mem hu,mem_insert_of_mem hv,?_⟩
    unfold Down
    rw [keep _ hu,keep _ hv,keep _ hy]
    exact hk

theorem witness_of_spans {g : E → V × V} (h : Spans g) (r : V) :
    ∃ w : Witness V E, Valid g r w := by
  classical
  let P := (univ : Finset V).powerset.filter (Growing g r)
  have seed : Growing g r {r} := by
    exact ⟨mem_singleton_self _,fun _ => 0,rfl,by simp⟩
  have hseed : ({r} : Finset V) ∈ P :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),seed⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image P Finset.card ⟨_,hseed⟩
  have hS := (mem_filter.mp hs).2
  have all (x) : x ∈ S := by
    by_contra hx
    have more (y) (hy : y ∉ S) (hg : Growing g r (insert y S)) : False := by
      have hle := hmax (insert y S) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hg⟩)
      rw [card_insert_of_notMem hy] at hle
      exact Nat.not_succ_le_self _ hle
    obtain ⟨e,⟨hu,hv⟩|⟨hu,hv⟩⟩ := crosses h hS.1 hx
    · exact more _ hu (grow hS hu (e := e) (Or.inl ⟨rfl,hv⟩))
    · exact more _ hu (grow hS hu (e := e) (Or.inr ⟨rfl,hv⟩))
  obtain ⟨_,d,h0,hd⟩ := hS
  let level := fun x => (⟨d x,(hd x (all x)).1.trans_le (card_le_univ _)⟩ : Fin (Fintype.card V))
  have each (x : V) : ∃ p : Option E, (x = r → p = none) ∧
      (x ≠ r → ∃ e, p = some e ∧ Down g d x e) := by
    by_cases hx : x = r
    · exact ⟨none,fun _ => rfl,fun hn => (hn hx).elim⟩
    obtain ⟨e,_,_,he⟩ := (hd x (all x)).2 hx
    exact ⟨some e,fun h' => (hx h').elim,fun _ => ⟨e,rfl,he⟩⟩
  choose p hp using each
  exact ⟨⟨level,p⟩,h0,(hp r).1 rfl,fun x => (hp x).2⟩

theorem spans_iff (g : E → V × V) (r : V) :
    Spans g ↔ ∃ w : Witness V E, Valid g r w :=
  ⟨fun h => witness_of_spans h r,fun ⟨_,h⟩ => h.spans⟩

theorem spans_iff_verify [DecidableEq V] (g : E → V × V) (r : V) :
    Spans g ↔ ∃ w : Witness V E, verify g r w = true := by
  simp only [verify_iff,spans_iff g r]


/-- One-hot storage, with a separate bit for the absence of a parent.
This deliberately coarse bound does not assume a word-RAM encoding. -/
abbrev BitIndex (V E : Type) [Fintype V] :=
  V × (Fin (Fintype.card V) ⊕ Option E)

def code [DecidableEq E] (w : Witness V E) : BitIndex V E → Bool
  | (v,.inl i) => decide (w.level v = i)
  | (v,.inr e) => decide (w.parent v = e)

theorem code_injective [DecidableEq E] : Function.Injective (code (V:=V) (E:=E)) := by
  intro u w h
  have hl : u.level = w.level := by
    funext v
    have he := congrFun h (v,.inl (w.level v))
    simpa [code] using he
  have hp : u.parent = w.parent := by
    funext v
    have he := congrFun h (v,.inr (w.parent v))
    simpa [code] using he
  cases u
  cases w
  congr

theorem bits [Fintype E] :
    Fintype.card (BitIndex V E) = Fintype.card V * (Fintype.card V + (Fintype.card E + 1)) := by
  simp [BitIndex,Fintype.card_prod,Fintype.card_sum]

/-- Every graph supplied with a root and the required number of edges
has a spanning-tree test by certificates on its labelled edges. -/
theorem tree_iff_verify [Fintype E] [DecidableEq V] (g : E → V × V) (r : V) :
    (Fintype.card E + 1 = Fintype.card V ∧ Spans g) ↔
    ∃ w : Witness V E, Fintype.card E + 1 = Fintype.card V ∧ verify g r w = true := by
  rw [spans_iff_verify g r]
  exact ⟨fun ⟨h,_,hw⟩ => ⟨_,h,hw⟩,fun ⟨_,h,hw⟩ => ⟨h,_,hw⟩⟩

/-- Checks a labelled permutation by pairwise comparisons. -/
def permutation {D : Type} [Fintype D] [DecidableEq D] (f : D → D) :=
  decide (∀ i j, f i = f j → i = j)

theorem permutation_iff {D : Type} [Fintype D] [DecidableEq D] (f : D → D) :
    permutation f = true ↔ Function.Bijective f := by
  rw [permutation,decide_eq_true_eq,← Finite.injective_iff_bijective]
  rfl

end RotaSeries.P08.Cert

namespace RotaSeries.P08.Rows

open Cert

variable {L V : Type}

def pairEdges (H : L → Arc V) (a b : Arc V) : L ⊕ Bool → Arc V
  | .inl i => H i
  | .inr false => a
  | .inr true => b

theorem pair_spans (H : L → Arc V) (a b : Arc V) :
    TreePair H a b ↔ Spans (pairEdges H a b) := by
  constructor
  · exact fun h c he => h c (fun i => he (.inl i)) (he (.inr false)) (he (.inr true))
  · intro h c hf ha hb
    apply h c
    rintro (i|(_|_))
    · exact hf i
    · exact ha
    · exact hb

theorem treePair_iff_verify [Fintype V] [DecidableEq V] (H : L → Arc V)
    (a b : Arc V) (r : V) :
    TreePair H a b ↔ ∃ w, verify (pairEdges H a b) r w = true := by
  rw [pair_spans,spans_iff_verify _ r]

namespace Instance

variable [Fintype V] [Fintype L]

structure Certificate (L V : Type) [Fintype V] where
  first : L ⊕ Bool → L ⊕ Bool
  second : L ⊕ Bool → L ⊕ Bool
  trees : L ⊕ Bool → Cert.Witness V (L ⊕ Bool)

def check [DecidableEq L] [DecidableEq V] (I : Instance L V) (r : V) (p : Certificate L V) :=
  permutation p.first && permutation p.second &&
    decide (∀ t, verify (pairEdges (I.fixed t) (I.A (p.first t)) (I.B (p.second t))) r
      (p.trees t) = true)

theorem complete_iff_check [DecidableEq L] [DecidableEq V] (I : Instance L V) (r : V) :
    I.Complete ↔ ∃ p : Certificate L V, I.check r p = true := by
  constructor
  · rintro ⟨σ,τ,h⟩
    choose w hw using (fun t => (treePair_iff_verify _ _ _ r).mp (h t))
    refine ⟨⟨σ,τ,w⟩,?_⟩
    simp only [check,Bool.and_eq_true,permutation_iff,decide_eq_true_eq]
    exact ⟨⟨σ.bijective,τ.bijective⟩,hw⟩
  · rintro ⟨p,h⟩
    simp only [check,Bool.and_eq_true,permutation_iff,decide_eq_true_eq] at h
    exact ⟨Equiv.ofBijective _ h.1.1,Equiv.ofBijective _ h.1.2,
      fun t => (treePair_iff_verify _ _ _ r).mpr ⟨_,h.2 t⟩⟩

end Instance
end RotaSeries.P08.Rows

namespace RotaSeries.P08.Columns.Padded.Instance

open Cert
variable {H J : Type} [Fintype H]

def columnEdges (I : Instance H J) (f : H → H) (a : H) : Option H × Option H :=
  (some (f a),I.tail a (f a))

theorem column_iff_verify [DecidableEq H] (I : Instance H J) (f : H → H) :
    I.Tree (column f) ↔ ∃ w, verify (I.columnEdges f) none w = true := by
  rw [tree_col_iff,← spans_iff_verify,← rooted_iff _ (none : Option H)]
  constructor
  · intro h b h0 he x
    cases x
    · exact h0
    · exact h b h0 he _
  · exact fun h b h0 he x => h b h0 he (some x)

structure Certificate (H J : Type) [Fintype H] where
  entries : J ⊕ Bool → H → H
  trees : J ⊕ Bool → Cert.Witness (Option H) H

variable [Fintype J] [DecidableEq H] [DecidableEq J]

/-- Row coverage and uniqueness, all prescribed entries, and one
connectedness witness for every proposed column. -/
def check (I : Instance H J) (p : Certificate H J) :=
  decide (∀ a : H, ∀ i j, p.entries i a = p.entries j a → i = j) &&
  decide (∀ a x : H, ∃ i, p.entries i a = x) &&
  decide (∀ j a, p.entries (.inl j) a = I.fixed j a) &&
  decide (∀ j, verify (I.columnEdges (p.entries j)) none (p.trees j) = true)

theorem completion_iff_check (I : Instance H J) :
    I.Completion ↔ ∃ p : Certificate H J, I.check p = true := by
  constructor
  · rintro ⟨b,⟨hr,ht⟩,hf⟩
    choose w hw using (fun j => (column_iff_verify I _).mp (ht j))
    refine ⟨⟨b,w⟩,?_⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨fun a _ _ e => (hr a).1 e,fun a => (hr a).2⟩,hf⟩,hw⟩
  · rintro ⟨p,h⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨p.entries,⟨fun a => ⟨fun {i j} => h.1.1.1 a i j,h.1.1.2 a⟩,
      fun j => (column_iff_verify I _).mpr ⟨_,h.2 j⟩⟩,h.1.2⟩

end RotaSeries.P08.Columns.Padded.Instance

namespace RotaSeries.P08.Rows.Instance

open Cert

variable {L V : Type} [Fintype L] [Fintype V]

/-- One-hot encodings of two permutation tables and one labelled
connectivity certificate per column. -/
abbrev Bits (L V : Type) [Fintype V] :=
  (L ⊕ Bool) × ((Bool × (L ⊕ Bool)) ⊕ BitIndex V (L ⊕ Bool))

def encode [DecidableEq L] (p : Certificate L V) : Bits L V → Bool
  | (j,.inl (false,k)) => decide (p.first j = k)
  | (j,.inl (true,k)) => decide (p.second j = k)
  | (j,.inr b) => code (p.trees j) b

omit [Fintype L] in
theorem encode_injective [DecidableEq L] :
    Function.Injective (encode (L:=L) (V:=V)) := by
  intro p q h
  have hf : p.first = q.first := by
    funext j
    simpa [encode] using congrFun h (j,.inl (false,q.first j))
  have hg : p.second = q.second := by
    funext j
    simpa [encode] using congrFun h (j,.inl (true,q.second j))
  have ht : p.trees = q.trees := by
    funext j
    apply code_injective
    funext b
    exact congrFun h (j,.inr b)
  cases p
  cases q
  congr

theorem certificate_length (h : Fintype.card V = Fintype.card L + 3) :
    let n := Fintype.card (L ⊕ Bool)
    Fintype.card (Bits L V) = n * (2 * n + (n+1) * ((n+1)+(n+1))) := by
  intro n
  have hv : Fintype.card V = n + 1 := by simp [n,Fintype.card_sum,h]
  rw [Fintype.card_prod,Fintype.card_sum (α := Bool × (L ⊕ Bool)),Fintype.card_prod,Fintype.card_bool,Cert.bits,hv]

/-- Possible index tuples tested by the two permutation checks and the
n connectedness checks. -/
abbrev Queries (L V : Type) :=
  (Bool × (L ⊕ Bool) × (L ⊕ Bool)) ⊕ ((L ⊕ Bool) × V)

theorem query_count (h : Fintype.card V = Fintype.card L + 3) :
    let n := Fintype.card (L ⊕ Bool)
    Fintype.card (Queries L V) = 2 * (n * n) + n * (n+1) := by
  intro n
  have hv : Fintype.card V = n + 1 := by simp [n,Fintype.card_sum,h]
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_bool,hv]

end RotaSeries.P08.Rows.Instance

namespace RotaSeries.P08.Columns.Padded.Instance

open Cert

variable {H J : Type} [Fintype H] [Fintype J]

abbrev Bits (H J : Type) [Fintype H] :=
  (J ⊕ Bool) × ((H × H) ⊕ BitIndex (Option H) H)

def encode [DecidableEq H] (p : Certificate H J) : Bits H J → Bool
  | (j,.inl (a,x)) => decide (p.entries j a = x)
  | (j,.inr b) => code (p.trees j) b

omit [Fintype J] in
theorem encode_injective [DecidableEq H] :
    Function.Injective (encode (H:=H) (J:=J)) := by
  intro p q h
  have he : p.entries = q.entries := by
    funext j a
    simpa [encode] using congrFun h (j,.inl (a,q.entries j a))
  have ht : p.trees = q.trees := by
    funext j
    apply code_injective
    funext b
    exact congrFun h (j,.inr b)
  cases p
  cases q
  congr

theorem certificate_length (h : Fintype.card J + 2 = Fintype.card H) :
    let n := Fintype.card H
    Fintype.card (Bits H J) = n * (n * n + (n+1) * ((n+1)+(n+1))) := by
  intro n
  have hc : Fintype.card (J ⊕ Bool) = n := by simpa [n,Fintype.card_sum] using h
  rw [Fintype.card_prod,hc,Fintype.card_sum,Fintype.card_prod,Cert.bits,Fintype.card_option]

/-- Possible atomic comparison indices in check. A vertex test uses a
bounded number of endpoint and level reads. -/
abbrev Queries (H J : Type) :=
  (H × (J ⊕ Bool) × (J ⊕ Bool)) ⊕ (H × H × (J ⊕ Bool)) ⊕
  (J × H) ⊕ ((J ⊕ Bool) × Option H)

theorem query_count (h : Fintype.card J + 2 = Fintype.card H) :
    let n := Fintype.card H
    Fintype.card (Queries H J) =
      n * (n * n) + (n * (n * n) + ((n-2) * n + n * (n+1))) := by
  intro n
  have hc : Fintype.card (J ⊕ Bool) = n := by simpa [n,Fintype.card_sum] using h
  have hj : Fintype.card J = n - 2 := by unfold n; omega
  unfold Queries
  rw [Fintype.card_sum,Fintype.card_sum (α := H × H × (J ⊕ Bool)),
    Fintype.card_sum (α := J × H)]
  simp only [Fintype.card_prod,hc,hj,Fintype.card_option]
  rfl

end RotaSeries.P08.Columns.Padded.Instance
