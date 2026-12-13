module
public import RotaSeries.P07.Positive

/-!
# Deleting a sparse family of preassigned triangles

An ordered pair of vertices in different parts of a tripartite graph
determines at most one frozen triangle. The six projections of such a
family express the same three load caps (one for each part) in both
orientations. The surviving graph need not have identical row-element
and column-element neighbourhoods.
-/
@[expose] public section
namespace RotaSeries.P07.Positive.Holes
open Finset
open scoped Classical
open RotaSeries.P07.Design
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E A : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [Fintype A] [DecidableEq A]

def occupied {X : Type*} [Fintype X] (P : X → Prop) : Finset X :=
  univ.filter P

@[simp] lemma mem_occupied {X : Type*} [Fintype X] {P : X → Prop} {x : X} :
    x ∈ occupied P ↔ P x := by simp [occupied]

def rowCell (F : I → I → E → Prop) (i : I) := occupied (fun j => ∃ e, F i j e)
def colCell (F : I → I → E → Prop) (j : I) := occupied (fun i => ∃ e, F i j e)
def rowElem (F : I → I → E → Prop) (i : I) := occupied (fun e => ∃ j, F i j e)
def colElem (F : I → I → E → Prop) (j : I) := occupied (fun e => ∃ i, F i j e)
def elemRow (F : I → I → E → Prop) (e : E) := occupied (fun i => ∃ j, F i j e)
def elemCol (F : I → I → E → Prop) (e : E) := occupied (fun j => ∃ i, F i j e)

structure Sparse (F : I → I → E → Prop) (P : ℕ) : Prop where
  rc : ∀ i, (rowCell F i).card ≤ P
  cc : ∀ j, (colCell F j).card ≤ P
  re : ∀ i, (rowElem F i).card ≤ P
  ce : ∀ j, (colElem F j).card ≤ P
  er : ∀ e, (elemRow F e).card ≤ P
  ec : ∀ e, (elemCol F e).card ≤ P

structure Valid (U : I → I → Prop) (V : I → Finset E)
    (F : I → I → E → Prop) : Prop where
  sub : ∀ i j e, F i j e → U i j ∧ e ∈ V i ∧ e ∈ V j
  cell : ∀ i j e t, F i j e → F i j t → e = t
  row : ∀ i j k e, F i j e → F i k e → j = k
  col : ∀ i j k e, F i j e → F k j e → i = k

variable {U : I → I → Prop} {V : I → Finset E} {F G : I → I → E → Prop}
    {S : Finset E} {P K L : ℕ}

lemma occ_mono {X : Type*} [Fintype X] {p q : X → Prop} {m : ℕ}
    (h : (occupied q).card ≤ m) (h' : ∀ x, p x → q x) :
    (occupied p).card ≤ m :=
  (card_le_card fun x hx => mem_occupied.mpr (h' x (mem_occupied.mp hx))).trans h

lemma Sparse.mono (h : Sparse F P) (hs : ∀ i j e, G i j e → F i j e) :
    Sparse G P := by
  constructor
  · exact fun i => occ_mono (h.rc i) fun j => Exists.imp (hs i j)
  · exact fun j => occ_mono (h.cc j) fun i => Exists.imp (hs i j)
  · exact fun i => occ_mono (h.re i) fun e => Exists.imp fun j => hs i j e
  · exact fun j => occ_mono (h.ce j) fun e => Exists.imp fun i => hs i j e
  · exact fun e => occ_mono (h.er e) fun i => Exists.imp fun j => hs i j e
  · exact fun e => occ_mono (h.ec e) fun j => Exists.imp fun i => hs i j e

def openCell (U : I → I → Prop) (F : I → I → E → Prop) (i j : I) :=
  U i j ∧ ¬ ∃ e, F i j e
def openRow (V : I → Finset E) (F : I → I → E → Prop) (i : I) :=
  V i \ rowElem F i
def openCol (V : I → Finset E) (F : I → I → E → Prop) (j : I) :=
  V j \ colElem F j

@[simp] lemma mem_openRow {i : I} {e : E} :
    e ∈ openRow V F i ↔ e ∈ V i ∧ ¬ ∃ j, F i j e := by
  simp [openRow,rowElem]
@[simp] lemma mem_openCol {j : I} {e : E} :
    e ∈ openCol V F j ↔ e ∈ V j ∧ ¬ ∃ i, F i j e := by
  simp [openCol,colElem]

/-- The common-neighbour conditions for unequal incidence masks. -/
structure Thick3 (S : Finset E) (U : I → I → Prop) (V W : I → Finset E)
    (K L : ℕ) : Prop where
  rows : ∀ (J : Finset I) (H : Finset E), H ⊆ S → J.card + H.card ≤ K →
    L ≤ (nbr U V J H).card
  cols : ∀ (J : Finset I) (H : Finset E), H ⊆ S → J.card + H.card ≤ K →
    L ≤ (nbr (flip U) W J H).card
  elems : ∀ (J H : Finset I), J.card + H.card ≤ K →
    L ≤ (S.filter (fun e => (∀ j ∈ J, e ∈ V j) ∧ (∀ j ∈ H, e ∈ W j))).card

lemma bound {X : Type*} [DecidableEq X] {Y : Type*} (J : Finset Y) (D : Y → Finset X) (hd : ∀ j, (D j).card ≤ P) :
      (J.biUnion D).card ≤ J.card * P := calc
    _ ≤ ∑ j ∈ J, (D j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, P := sum_le_sum (fun i _ => hd i)
    _ = _ := by simp

lemma keep_common {X Y Z : Type*} [DecidableEq X]
    (A B : Finset X) (J : Finset Y) (H : Finset Z)
    (D : Y → Finset X) (D' : Z → Finset X) (h : J.card + H.card ≤ K)
    (hc : L + K * P ≤ A.card)
    (hD : ∀ j, (D j).card ≤ P) (hD' : ∀ j, (D' j).card ≤ P)
    (hkeep : ∀ x ∈ A, (∀ j ∈ J, x ∉ D j) → (∀ j ∈ H, x ∉ D' j) → x ∈ B) :
    L ≤ B.card := by
  have sub : A ⊆ B ∪ (J.biUnion D ∪ H.biUnion D') := by
    intro x hx
    by_cases hu : x ∈ J.biUnion D ∪ H.biUnion D'
    · exact mem_union_right _ hu
    refine mem_union_left _ (hkeep x hx ?_ ?_)
    · intro j hj he
      exact hu (mem_union_left _ (mem_biUnion.mpr ⟨j,hj,he⟩))
    · intro j hj he
      exact hu (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,he⟩))
  have h1 := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add (bound J D hD) (bound H D' hD'))) _))
  rw [← Nat.add_mul] at h1
  exact Nat.le_of_add_le_add_right (hc.trans (h1.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right P h) _)))

theorem delete_thick (ht : Thick S U V K (L + K * P)) (hp : Sparse F P) :
    Thick3 S (openCell U F) (openRow V F) (openCol V F) K L := by
  constructor
  · intro J H hh hk
    apply keep_common _ _ J H (colCell F) (elemRow F) hk (ht.rows J H hh hk) hp.cc hp.er
    intro i hi h1 h2
    obtain ⟨hg,hv⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro j hj
      exact ⟨hg j hj,fun he => h1 j hj (mem_occupied.mpr he)⟩
    · intro e he
      exact mem_openRow.mpr ⟨hv he,fun ha => h2 e he (mem_occupied.mpr ha)⟩
  · intro J H hh hk
    apply keep_common _ _ J H (rowCell F) (elemCol F) hk (ht.cols J H hh hk) hp.rc hp.ec
    intro i hi h1 h2
    obtain ⟨hg,hv⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro j hj
      exact ⟨hg j hj,fun he => h1 j hj (mem_occupied.mpr he)⟩
    · intro e he
      exact mem_openCol.mpr ⟨hv he,fun ha => h2 e he (mem_occupied.mpr ha)⟩
  · intro J H hk
    apply keep_common _ _ J H (rowElem F) (colElem F) hk
      (ht.elems (J ∪ H) ((card_union_le _ _).trans hk)) hp.re hp.ce
    intro e he h1 h2
    obtain ⟨heS,hv⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨heS,?_,?_⟩
    · intro j hj
      exact mem_sdiff.mpr ⟨hv j (mem_union_left _ hj),h1 j hj⟩
    · intro j hj
      exact mem_sdiff.mpr ⟨hv j (mem_union_right _ hj),h2 j hj⟩

structure Loads3 (U : I → I → Prop) (V W : I → Finset E) (lo hi η : ℝ)
    (w : I → I → E → ℝ) : Prop where
  range : ∀ i j e, U i j → e ∈ V i → e ∈ W j → lo ≤ w i j e ∧ w i j e ≤ hi
  cell : ∀ i j, U i j → |(∑ e ∈ V i ∩ W j, w i j e) - 1| ≤ η
  row : ∀ i e, e ∈ V i → |(∑ j ∈ line (U i) W e, w i j e) - 1| ≤ η
  col : ∀ j e, e ∈ W j → |(∑ i ∈ line (fun i => U i j) V e, w i j e) - 1| ≤ η

variable {lo hi η : ℝ} {w : I → I → E → ℝ}

lemma keep_load {X : Type*} [DecidableEq X] (A B : Finset X)
    {D D' : Finset X} {v : X → ℝ}
    (h : |(∑ x ∈ A, v x) - 1| ≤ η) (hv : ∀ x ∈ A, lo ≤ v x ∧ v x ≤ hi)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi) (hD : D.card ≤ P) (hD' : D'.card ≤ P)
    (hs : B ⊆ A) (hkeep : ∀ x ∈ A, x ∉ D → x ∉ D' → x ∈ B) :
    |(∑ x ∈ B, v x) - 1| ≤ η + 2 * P * hi := by
  have sub : A \ B ⊆ D ∪ D' := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    rw [mem_union]
    exact or_iff_not_imp_left.mpr (fun hd => by by_contra hd'; exact hb (hkeep x ha hd hd'))
  have hc : ((A \ B).card:ℝ) ≤ 2 * (P:ℝ) := by
    have hcard := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hD hD'))
    rw [← two_mul] at hcard
    exact_mod_cast hcard
  have h1 : 0 ≤ ∑ x ∈ A \ B, v x := sum_nonneg fun x hx =>
    hl.trans (hv x (mem_sdiff.mp hx).1).1
  have h2 : ∑ x ∈ A \ B, v x ≤ 2 * P * hi := calc
    _ ≤ ∑ _x ∈ A \ B, hi := sum_le_sum fun x hx => (hv x (mem_sdiff.mp hx).1).2
    _ = ((A \ B).card : ℝ) * hi := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hh
  have h3 := sum_sdiff (f:=v) hs
  obtain ⟨h4,h5⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem delete_loads (ha : Loads U V lo hi η w) (hp : Sparse F P)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi) :
    Loads3 (openCell U F) (openRow V F) (openCol V F) lo hi (η + 2 * P * hi) w := by
  constructor
  · intro i j e hu hr hc
    exact ha.range i j e hu.1 (mem_openRow.mp hr).1 (mem_openCol.mp hc).1
  · intro i j hu
    apply keep_load _ _ (ha.cell i j hu.1) (fun e h => ha.range _ _ e hu.1
      (mem_inter.mp h).1 (mem_inter.mp h).2) hl hh (hp.re i) (hp.ce j)
    · intro e he
      obtain ⟨h1,h2⟩ := mem_inter.mp he
      exact mem_inter.mpr ⟨(mem_openRow.mp h1).1,(mem_openCol.mp h2).1⟩
    · intro e he h1 h2
      obtain ⟨h3,h4⟩ := mem_inter.mp he
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨h3,h1⟩,mem_sdiff.mpr ⟨h4,h2⟩⟩
  · intro i e hr
    have he := (mem_openRow.mp hr).1
    apply keep_load _ _ (ha.row i e he) (fun j hj =>
      ha.range i j e (mem_line.mp hj).1 he (mem_line.mp hj).2) hl hh (hp.rc i) (hp.ec e)
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_line.mp hj
      exact mem_line.mpr ⟨h1.1,(mem_openCol.mp h2).1⟩
    · intro j hj h1 h2
      obtain ⟨h3,h4⟩ := mem_line.mp hj
      exact mem_line.mpr ⟨⟨h3,fun hn => h1 (mem_occupied.mpr hn)⟩,
        mem_openCol.mpr ⟨h4,fun hn => h2 (mem_occupied.mpr hn)⟩⟩
  · intro j e hc
    have he := (mem_openCol.mp hc).1
    apply keep_load _ _ (ha.col j e he) (fun i hi' =>
      ha.range i j e (mem_line.mp hi').1 (mem_line.mp hi').2 he) hl hh (hp.cc j) (hp.er e)
    · intro i hi'
      obtain ⟨h1,h2⟩ := mem_line.mp hi'
      exact mem_line.mpr ⟨h1.1,(mem_openRow.mp h2).1⟩
    · intro i hi' h1 h2
      obtain ⟨h3,h4⟩ := mem_line.mp hi'
      exact mem_line.mpr ⟨⟨h3,fun hn => h1 (mem_occupied.mpr hn)⟩,
        mem_openRow.mpr ⟨h4,fun hn => h2 (mem_occupied.mpr hn)⟩⟩

def Integral3 (S : Finset E) (U : I → I → Prop) (V W : I → Finset E) :=
  ∃ M : I → I → E → ℤ, Margins (edge U) (member V) (member W) M ∧
    ∀ i j e, e ∉ S → M i j e = 0

lemma subtract_one {X : Type*} [Fintype X] (p q : Prop) [Decidable p] [Decidable q]
    (H : X → Prop) (u : X → ℤ) (hu : ∑ x, u x = if p then 1 else 0)
    (hp : ∀ x, H x → p) (huniq : ∀ x y, H x → H y → x = y)
    (hq : q ↔ p ∧ ¬ ∃ x, H x) :
    (∑ x, (u x - if H x then 1 else 0)) = if q then 1 else 0 := by
  rw [sum_sub_distrib,hu]
  by_cases h : ∃ x, H x
  · obtain ⟨x,hx⟩ := h
    have hz : ∑ y, (if H y then (1:ℤ) else 0) = 1 := by
      have ht (y : X) (_ : y ∈ (univ : Finset X)) :
          (if H y then (1:ℤ) else 0) = if y = x then 1 else 0 := by
        by_cases he : y = x
        · simp [he,hx]
        · simp [he,show ¬ H y from fun hy => he (huniq _ _ hy hx)]
      rw [sum_congr rfl ht]
      simp
    have hn : ¬ q := fun hq' => (hq.mp hq').2 ⟨x,hx⟩
    simp [hz,hn,hp x hx]
  · have he : ∀ x, ¬ H x := not_exists.mp h
    have eq : q ↔ p := by simp [hq,h]
    simp [he,eq]

theorem delete_integral (h : Integral S U V) (hs : ∀ i, V i ⊆ S)
    (hv : Valid U V F) :
    Integral3 S (openCell U F) (openRow V F) (openCol V F) := by
  obtain ⟨M,⟨h1,h2,h3⟩,hzero⟩ := h
  refine ⟨fun i j e => M i j e - if F i j e then 1 else 0,⟨?_,?_,?_⟩,?_⟩
  · intro i j
    exact subtract_one (U i j) (openCell U F i j) (F i j) (M i j) (h1 i j)
      (fun e he => (hv.sub i j e he).1) (hv.cell i j) Iff.rfl
  · intro i e
    exact subtract_one (e ∈ V i) (e ∈ openRow V F i) (fun j => F i j e)
      (fun j => M i j e) (h2 i e) (fun j hj => (hv.sub i j e hj).2.1)
      (fun j k => hv.row i j k e) mem_openRow
  · intro j e
    exact subtract_one (e ∈ V j) (e ∈ openCol V F j) (fun i => F i j e)
      (fun i => M i j e) (h3 j e) (fun i hi' => (hv.sub i j e hi').2.2)
      (fun i k => hv.col i j k e) mem_openCol
  · intro i j e he
    have hn : ¬ F i j e := fun h' => he (hs i (hv.sub i j e h').2.1)
    simp [hn,hzero i j e he]

lemma unique_glue {X : Type*} (T H : X → Prop) (hu : ∀ x y, H x → H y → x = y)
    (hd : ∀ x, T x → ¬ ∃ y, H y) (ht : (¬ ∃ y, H y) → ∃! x, T x) :
    ∃! x, H x ∨ T x := by
  by_cases h : ∃ y, H y
  · obtain ⟨x,hx⟩ := h
    refine ⟨x,Or.inl hx,?_⟩
    rintro y (hy|hy)
    · exact hu y x hy hx
    · exact False.elim (hd y hy ⟨x,hx⟩)
  · simpa [not_exists.mp h] using ht h

theorem glue (hv : Valid U V F)
    (ht : Decomposes (openCell U F) (fun i e => e ∈ openRow V F i)
      (fun j e => e ∈ openCol V F j) G) :
    Decomposes U (fun i e => e ∈ V i) (fun j e => e ∈ V j) (fun i j e => F i j e ∨ G i j e) := by
  constructor
  · rintro i j e (h|h)
    · exact hv.sub i j e h
    · obtain ⟨h1,h2,h3⟩ := ht.support i j e h
      exact ⟨h1.1,(mem_openRow.mp h2).1,(mem_openCol.mp h3).1⟩
  · intro i j hu
    exact unique_glue (G i j) (F i j) (hv.cell i j)
      (fun e he => (ht.support i j e he).1.2) (fun hn => ht.cell i j ⟨hu,hn⟩)
  · intro i e he
    exact unique_glue (fun j => G i j e) (fun j => F i j e) (fun j k => hv.row i j k e)
      (fun j hj => (mem_openRow.mp (ht.support i j e hj).2.1).2)
      (fun hn => ht.row i e (mem_openRow.mpr ⟨he,hn⟩))
  · intro j e he
    exact unique_glue (fun i => G i j e) (fun i => F i j e) (fun i k => hv.col i j k e)
      (fun i hi' => (mem_openCol.mp (ht.support i j e hi').2.2).2)
      (fun hn => ht.col j e (mem_openCol.mpr ⟨he,hn⟩))

/-- The finite triangle input of Section 2 with two independent incidence
relations, used only on the residual graph. -/
def DesignInput3 (I E : Type*) [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (K L M : ℕ) (lo hi η : ℝ) : Prop :=
  ∀ (S : Finset E) (U : I → I → Prop) (V W : I → Finset E),
    S.card ≤ M → (∀ i, V i ⊆ S) → (∀ j, W j ⊆ S) →
    Thick3 S U V W K L → Integral3 S U V W →
    (∃ w, Loads3 U V W lo hi η w) →
    ∃ T, Decomposes U (fun i e => e ∈ V i) (fun j e => e ∈ W j) T

/-- Sparse valid triangles can be required in the design. -/
theorem extend_design {M : ℕ}
    (input : DesignInput3 I E K L M lo hi (η + 2 * P * hi))
    (hs : S.card ≤ M) (hsub : ∀ i, V i ⊆ S)
    (ht : Thick S U V K (L + K * P)) (hint : Integral S U V)
    (ha : Loads U V lo hi η w) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (hv : Valid U V F) (hp : Sparse F P) :
    ∃ T, Decomposes U (fun i e => e ∈ V i) (fun j e => e ∈ V j) T ∧
      ∀ i j e, F i j e → T i j e := by
  obtain ⟨T,hT⟩ := input S _ _ _ hs
    (fun i => (sdiff_subset : openRow V F i ⊆ V i).trans (hsub i))
    (fun j => (sdiff_subset : openCol V F j ⊆ V j).trans (hsub j))
    (delete_thick ht hp) (delete_integral hint hsub hv)
    ⟨_,delete_loads ha hp hl hh⟩
  exact ⟨_,glue hv hT,fun _ _ _ h => Or.inl h⟩

end
end RotaSeries.P07.Positive.Holes
