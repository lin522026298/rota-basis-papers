module
public import RotaSeries.P07.Design
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
namespace RotaSeries.P07.Positive
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-!
A buffer colour suffices to repair a random row-exact table. For each
other colour move it directly from a surplus to a deficit column, swapping
with the buffer in a row chosen to control the row load. The potential
at a column counts the remaining non-buffer discrepancies there.
-/

def count (f : I → A) (a : A) := (univ.filter (fun i => f i = a)).card

def dist (f g : I → A) := (univ.filter (fun i => f i ≠ g i)).card

def col (f : I → I → A) (j i : I) := f i j

/-- Non-buffer discrepancy of a pair of histograms. -/
def err (b : A) (f g : I → A) :=
  ∑ a ∈ univ.erase b, ((count f a - count g a) + (count g a - count f a))

def pairs (f : I → I → A) (j k : I) (a b : A) :=
  univ.filter (fun i => f i j = a ∧ f i k = b)

lemma count_sum (f : I → A) : ∑ a, count f a = Fintype.card I := by
  simpa [count] using (sum_fiberwise (univ : Finset I) f (fun _ => (1 : ℕ)))

lemma columns_sum (f : I → I → A) (a : A) :
    ∑ j, count (col f j) a = ∑ i, count (f i) a := by
  simp only [count,card_filter]
  exact sum_comm (f:=fun j i => if f i j = a then (1 : ℕ) else 0)

lemma count_complete (f g : I → A) (b : A)
    (h : ∀ a, a ≠ b → count f a = count g a) :
    ∀ a, count f a = count g a := by
  intro a
  by_cases ha : a = b
  · subst a
    have hx := add_sum_erase univ (count f) (mem_univ b)
    have hy := add_sum_erase univ (count g) (mem_univ b)
    have he : ∑ a ∈ univ.erase b, count f a = ∑ a ∈ univ.erase b, count g a :=
      sum_congr rfl fun a ha' => h a (mem_erase.mp ha').1
    rw [he,count_sum] at hx
    rw [count_sum] at hy
    exact Nat.add_right_cancel (hx.trans hy.symm)
  · exact h _ ha

lemma transfer {f g : I → I → A}
    (hrow : ∀ i a, count (g i) a = count (f i) a)
    {a : A} (h : ∃ j, count (col g j) a ≠ count (f j) a) :
    ∃ j k, j ≠ k ∧ count (f j) a < count (col g j) a ∧
      count (col g k) a < count (f k) a := by
  obtain ⟨i,hi⟩ := h
  have eq : ∑ j, count (col g j) a = ∑ i, count (f i) a := by
    rw [columns_sum]
    exact sum_congr rfl (fun i _ => hrow i a)
  have hs : ∃ j, count (f j) a < count (col g j) a := by
    by_contra! hn
    exact (lt_irrefl _) ((sum_lt_sum (fun j _ => hn j)
      ⟨i,mem_univ _,lt_of_le_of_ne (hn i) hi⟩).trans_eq eq.symm)
  have ht : ∃ k, count (col g k) a < count (f k) a := by
    by_contra! hn
    exact (lt_irrefl _) ((sum_lt_sum (fun j _ => hn j)
      ⟨i,mem_univ _,lt_of_le_of_ne (hn i) (Ne.symm hi)⟩).trans_eq eq)
  obtain ⟨j,hj⟩ := hs
  obtain ⟨k,hk⟩ := ht
  exact ⟨j,k,by intro he; subst k; omega,hj,hk⟩

def freePairs (L : I → Finset I) (f : I → I → A) (j k : I) (a b : A) :=
  (pairs f j k a b).filter (fun i => i ∉ L j ∧ i ∉ L k)

lemma room {L : I → Finset I} {f g : I → I → A} {D R : ℕ} {a b : A} {j k : I}
    (hc : ∀ t, dist (col f t) (col g t) ≤ D)
    (h : Fintype.card I * D < ((freePairs L f j k a b).card - D - D) * R) :
    ∃ i, dist (f i) (g i) < R ∧ g i j = a ∧ g i k = b ∧ i ∉ L j ∧ i ∉ L k := by
  let S := freePairs L g j k a b
  let U := fun t => univ.filter (fun i => f i t ≠ g i t)
  have hu (t : I) : (U t).card ≤ D := hc t
  have sub : freePairs L f j k a b ⊆ S ∪ U j ∪ U k := by
    intro i hi
    obtain ⟨hij,hik⟩ := (mem_filter.mp (mem_filter.mp hi).1).2
    by_cases hj : f i j = g i j
    · by_cases hk : f i k = g i k
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj.symm.trans hij,hk.symm.trans hik⟩,(mem_filter.mp hi).2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hk⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have lo : (freePairs L f j k a b).card - D - D ≤ S.card := by
    have hs := card_le_card sub
    have h1 := card_union_le S (U j)
    have h2 := card_union_le (S ∪ U j) (U k)
    have h3 := hu j
    have h4 := hu k
    omega
  by_contra! hn
  apply h.not_ge
  calc
    _ ≤ S.card * R := Nat.mul_le_mul_right _ lo
    _ = ∑ _i ∈ S, R := by simp
    _ ≤ ∑ i ∈ S, dist (f i) (g i) := sum_le_sum fun i hi =>
      le_of_not_gt fun hlt => by
        obtain ⟨hp,hj,hk⟩ := mem_filter.mp hi
        obtain ⟨ha,hb⟩ := (mem_filter.mp hp).2
        exact hk (hn i hlt ha hb hj)
    _ ≤ ∑ i, dist (f i) (g i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ t, dist (col f t) (col g t) := by
      simp only [dist,card_filter]
      exact sum_comm (f:=fun i t => if f i t ≠ g i t then (1 : ℕ) else 0)
    _ ≤ ∑ _t : I, D := sum_le_sum (fun _ _ => hc _)
    _ = _ := by simp

/-- Swap columns j,k within row i. -/
def turn (g : I → I → A) (i j k : I) (r t : I) :=
  if r = i then g r (Equiv.swap j k t) else g r t

lemma turn_count (g : I → I → A) (i j k r : I) (a : A) :
    count (turn g i j k r) a = count (g r) a := by
  by_cases he : r = i
  · simp only [count,card_filter,turn,ite_eq_left he]
    exact sum_equiv (Equiv.swap j k) (fun x => by simp) (fun _ _ => rfl)
  · simp [count,turn,he]

lemma turn_row (f g : I → I → A) (i j k : I) :
    dist (f i) (turn g i j k i) ≤ dist (f i) (g i) + 2 := by
  let X := univ.filter (fun t => f i t ≠ g i t)
  have hs : univ.filter (fun t => f i t ≠ turn g i j k i t) ⊆ insert j (insert k X) := by
    intro t ht
    by_cases h : t = j
    · exact h.symm ▸ mem_insert_self _ _
    by_cases h' : t = k
    · exact mem_insert_of_mem (h'.symm ▸ mem_insert_self _ _)
    have hmm := (mem_filter.mp ht).2
    simp only [turn,Equiv.swap_apply_of_ne_of_ne h h'] at hmm
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hmm⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) _))

lemma turn_col (f g : I → I → A) (i j k t : I) :
    dist (col f t) (col (turn g i j k) t) ≤ dist (col f t) (col g t) + 1 := by
  apply le_trans (card_le_card (t:=insert i (univ.filter (fun r => f r t ≠ g r t))) ?_)
    (card_insert_le _ _)
  intro r hr
  by_cases h : r = i
  · exact h.symm ▸ mem_insert_self _ _
  · have hmm := (mem_filter.mp hr).2
    simp only [col,turn,ite_eq_right h] at hmm
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hmm⟩)

lemma turn_other (g : I → I → A) (i j k : I) {t : I} (hj : t ≠ j) (hk : t ≠ k) :
    col (turn g i j k) t = col g t := by
  funext r
  simp [col,turn,Equiv.swap_apply_of_ne_of_ne hj hk]

lemma turn_diff (g : I → I → A) (i j k t : I) (c : A) :
    count (col (turn g i j k) t) c + (if g i t = c then 1 else 0) =
      count (col g t) c + (if g i (Equiv.swap j k t) = c then 1 else 0) := by
  let G := turn g i j k
  have eq : (∑ r ∈ univ.erase i, if G r t = c then (1:ℕ) else 0) =
            (∑ r ∈ univ.erase i, if g r t = c then (1:ℕ) else 0) := by
    apply sum_congr rfl
    intro r hr
    simp [G,turn,(mem_erase.mp hr).1]
  have hx := add_sum_erase univ (fun r => if G r t = c then (1:ℕ) else 0) (mem_univ i)
  have hy := add_sum_erase univ (fun r => if g r t = c then (1:ℕ) else 0) (mem_univ i)
  have hh : G i t = g i (Equiv.swap j k t) := by simp [G,turn]
  simp only [count,card_filter]
  change (∑ r, if G r t = c then 1 else 0) + _ = (∑ r, if g r t = c then 1 else 0) + _
  rw [← hx,← hy,hh,eq]
  omega

lemma err_drop {g g' y : I → A} {a b : A} (hab : a ≠ b)
    (h : ∀ c, c ≠ a → c ≠ b → count g' c = count g c)
    (h' : (count g' a + 1 = count g a ∧ count y a < count g a) ∨
      (count g' a = count g a + 1 ∧ count g a < count y a)) :
    err b g' y + 1 = err b g y := by
  let d (x : I → A) (c : A) := (count x c - count y c) + (count y c - count x c)
  let S := (univ.erase b).erase a
  have ha : a ∈ univ.erase b := mem_erase.mpr ⟨hab,mem_univ _⟩
  have heq : ∑ c ∈ S, d g' c = ∑ c ∈ S, d g c := by
    refine sum_congr rfl (fun c hc => ?_)
    obtain ⟨hc1,hc2⟩ := mem_erase.mp hc
    simp only [d,h c hc1 (mem_erase.mp hc2).1]
  have hda : d g' a + 1 = d g a := by unfold d; omega
  change (∑ c ∈ univ.erase b, d g' c) + 1 = ∑ c ∈ univ.erase b, d g c
  unfold S at heq
  rw [← add_sum_erase _ (d g') ha,← add_sum_erase _ (d g) ha,heq,← hda]
  omega

lemma turn_drop {f g : I → I → A} {a b : A} {i j k : I}
    (hab : a ≠ b) (hj : count (f j) a < count (col g j) a)
    (hk : count (col g k) a < count (f k) a) (ha : g i j = a) (hb : g i k = b) :
    err b (col (turn g i j k) j) (f j) + 1 = err b (col g j) (f j) ∧
    err b (col (turn g i j k) k) (f k) + 1 = err b (col g k) (f k) := by
  constructor
  · apply err_drop hab
    · intro c hca hcb
      simpa [ha,hb,Ne.symm hca,Ne.symm hcb] using turn_diff g i j k j c
    · exact Or.inl ⟨by simpa [ha,hb,Ne.symm hab] using turn_diff g i j k j a,hj⟩
  · apply err_drop hab
    · intro c hca hcb
      simpa [ha,hb,Ne.symm hca,Ne.symm hcb] using turn_diff g i j k k c
    · exact Or.inr ⟨by simpa [ha,hb,Ne.symm hab] using turn_diff g i j k k a,hk⟩

/-- Finite buffer correction. Pair abundance is only required for ordered
pairs whose second symbol is the fixed buffer b. -/
theorem correct_protected (L : I → Finset I) (f : I → I → A) (b : A) (D R : ℕ)
    (hD : ∀ j, err b (col f j) (f j) ≤ D)
    (hroom : ∀ j k, j ≠ k → ∀ a, a ≠ b →
      Fintype.card I * D < ((freePairs L f j k a b).card - D - D) * R) :
    ∃ g : I → I → A, (∀ i a, count (g i) a = count (f i) a) ∧
      (∀ j a, count (col g j) a = count (f j) a) ∧
      (∀ i, dist (f i) (g i) ≤ R + 1) ∧
      (∀ j, dist (col f j) (col g j) ≤ D) ∧ (∀ t, ∀ r ∈ L t, g r t = f r t) := by
  let ok (g : I → I → A) := (∀ i a, count (g i) a = count (f i) a) ∧
    (∀ i, dist (f i) (g i) ≤ R + 1) ∧
    (∀ j, dist (col f j) (col g j) + err b (col g j) (f j) ≤ D) ∧ (∀ t, ∀ r ∈ L t, g r t = f r t)
  let P (g : I → I → A) := ∑ j, err b (col g j) (f j)
  have hf : ok f :=
    ⟨fun _ _ => rfl,fun i => by simp [dist],fun j => by simpa [dist] using hD j,fun _ _ _ => rfl⟩
  obtain ⟨g,hg,hmin⟩ := exists_min_image (univ.filter ok) P
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨hrow,hr,hc,hl⟩ := (mem_filter.mp hg).2
  have hcl : ∀ j, dist (col f j) (col g j) ≤ D :=
    fun j => (Nat.le_add_right _ _).trans (hc j)
  refine ⟨g,hrow,?_,hr,hcl,hl⟩
  intro l
  apply count_complete _ _ b
  intro a hab
  by_contra hn
  obtain ⟨j,k,hjk,hj,hk⟩ := transfer hrow (a:=a) ⟨l,hn⟩
  obtain ⟨i,hi,ha,hb,hnj,hnk⟩ := room hcl (hroom j k hjk a hab)
  obtain ⟨hj',hk'⟩ := turn_drop hab hj hk ha hb
  let G := turn g i j k
  have hOK : ok G := by
    refine ⟨fun r c => (turn_count g i j k r c).trans (hrow r c),?_,?_,?_⟩
    · intro r
      by_cases hh : r = i
      · subst r
        exact (turn_row f g i j k).trans (by omega)
      · have hx : G r = g r := by funext u; simp [G,turn,hh]
        rw [hx]; exact hr r
    · intro t
      unfold G
      have hcol := hc t
      have hm := turn_col f g i j k t
      by_cases ht : t = j
      · subst t; omega
      by_cases hu : t = k
      · subst t; omega
      rw [turn_other g i j k ht hu]
      exact hcol
    · intro t r hr'
      rw [← hl t r hr']
      by_cases hh : r = i
      · subst r
        have htj : t ≠ j := by rintro rfl; exact hnj hr'
        have htk : t ≠ k := by rintro rfl; exact hnk hr'
        simp [G,turn,Equiv.swap_apply_of_ne_of_ne htj htk]
      · simp [G,turn,hh]
  have hdecr : P G < P g := by
    unfold P G
    apply sum_lt_sum
    · intro t _
      by_cases ht : t = j
      · subst t; omega
      by_cases hu : t = k
      · subst t; omega
      rw [turn_other g i j k ht hu]
    · exact ⟨j,mem_univ _,by omega⟩
  exact hdecr.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,hOK⟩))

/-- The unprotected specialization. -/
theorem correct (f : I → I → A) (b : A) (D R : ℕ)
    (hD : ∀ j, err b (col f j) (f j) ≤ D)
    (hroom : ∀ j k, j ≠ k → ∀ a, a ≠ b →
      Fintype.card I * D < ((pairs f j k a b).card - D - D) * R) :
    ∃ g : I → I → A, (∀ i a, count (g i) a = count (f i) a) ∧
      (∀ j a, count (col g j) a = count (f j) a) ∧
      (∀ i, dist (f i) (g i) ≤ R + 1) ∧
      (∀ j, dist (col f j) (col g j) ≤ D) := by
  obtain ⟨g,h₁,h₂,h₃,h₄,_⟩ := correct_protected (fun _ => ∅) f b D R hD
    (by simpa [freePairs] using hroom)
  exact ⟨g,h₁,h₂,h₃,h₄⟩

end
end RotaSeries.P07.Positive
