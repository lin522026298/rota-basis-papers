module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The three-column recolouring for one common direction.
Index none is the special position in each column. The proof covers
three ordinary indices (rank four) without a separate case. -/
@[expose] public section
namespace RotaSeries.P04.Triple
open Finset
open scoped Classical
variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq γ]
variable {A B C : Option ι → γ}

/-- An exchange is feasible by colour if the two colours coincide or
if each is missing in the other column. -/
def Direct (B A : Option ι → γ) (i j : ι) : Prop :=
  B (some i) = A (some j) ∨ (B (some i) ∉ Set.range A ∧ A (some j) ∉ Set.range B)

structure Colours (A B C : Option ι → γ) : Prop where
  ca : Function.Injective A
  cb : Function.Injective B
  cc : Function.Injective C
  distinct : ∀ i, A (some i) ≠ C (some i)
  special : ∀ i, B (some i) ≠ C none
  noAB : ∀ i j, i ≠ j → ¬ Direct B A i j
  noBC : ∀ i j, i ≠ j → ¬ Direct B C i j

lemma at_most_one (x : Function.Injective A) (y : Function.Injective B)
    (no : ∀ i j, i ≠ j → ¬ Direct B A i j) {i j : ι}
    (a : B (some i) ∉ Set.range A) (b : B (some j) ∉ Set.range A) : i=j := by
  classical
  by_contra ij
  have inc : ∀ k, A (some k) ∈ Set.range B := by
    intro k
    by_contra n
    by_cases h : i=k
    · exact no j k (fun e => ij (h.trans e.symm)) (Or.inr ⟨b,n⟩)
    exact no i k h (Or.inr ⟨a,n⟩)
  let T := (univ : Finset (Option ι)).erase (some i)
  have sub : univ.image (fun k => A (some k)) ⊆ (T.erase (some j)).image B := by
    intro v h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    obtain ⟨u,e⟩ := inc k
    have ni : u ≠ some i := fun w => a ⟨some k,by rw [← w,e]⟩
    have nj : u ≠ some j := fun w => b ⟨some k,by rw [← w,e]⟩
    exact mem_image.mpr ⟨u,by simp [T,ni,nj],e⟩
  have small := card_le_card sub
  have jt : some j ∈ T := by simp [T,Ne.symm ij]
  rw [card_image_of_injective _ (show Function.Injective (fun k : ι => A (some k)) from x.comp (Option.some_injective ι)),card_univ,
     card_image_of_injective _ y,card_erase_of_mem jt] at small
  have eq : T.card = Fintype.card ι := by simp [T]
  have pos := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  omega

omit [Fintype ι] [DecidableEq γ] in
lemma aligned (h : Colours A B C) (k : ι)
    (t : B (some k) ∈ Set.range A) (n : B (some k) ≠ A none) :
    B (some k) = A (some k) := by
  obtain ⟨_|j,e⟩ := t
  · exact False.elim (n e.symm)
  by_cases z : k=j
  · exact e.symm.trans (by rw [z])
  exact False.elim (h.noAB _ _ z (Or.inl e.symm))

omit [Fintype ι] [DecidableEq γ] in
lemma right (h : Colours A B C) (k : ι) (t : B (some k) ∈ Set.range C) :
    B (some k) = C (some k) := by
  obtain ⟨_|j,e⟩ := t
  · exact False.elim (h.special _ e.symm)
  by_cases z : k=j
  · exact e.symm.trans (by rw [z])
  exact False.elim (h.noBC _ _ z (Or.inl e.symm))

theorem choose_two (h : Colours A B C) (size : 3 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧ B (some i) = A (some i) ∧ B (some j) = C (some j) ∧
      B (some i) ∉ Set.range C ∧ B (some j) ∉ Set.range A := by
  classical
  let M := univ.filter (fun k => B (some k) ∉ Set.range A)
  let S := univ.filter (fun k => B (some k) = A none)
  have cm : M.card ≤ 1 := card_le_one.mpr fun _ a _ b =>
    at_most_one h.ca h.cb h.noAB (mem_filter.mp a).2 (mem_filter.mp b).2
  have cs : S.card ≤ 1 := card_le_one.mpr fun i a j b =>
    Option.some.inj (h.cb (((mem_filter.mp a).2).trans (mem_filter.mp b).2.symm))
  have pick (T : Finset ι) (ct : T.card ≤ 1) : ∃ i, i ∉ T ∧ i ∉ S := by
    have ne : ¬(univ : Finset ι) ⊆ T ∪ S := by
      intro f
      have z := (card_le_card f).trans (card_union_le T S)
      rw [card_univ] at z
      omega
    obtain ⟨i,_,w⟩ := not_subset.mp ne
    exact ⟨i,not_or.mp (mt mem_union.mpr w)⟩
  obtain ⟨i,ai,si⟩ := pick M cm
  have eq := aligned h i (by simpa [M] using ai) (by simpa [S] using si)
  have ni : B (some i) ∉ Set.range C :=
    fun z => h.distinct i (eq.symm.trans (right h i z))
  obtain ⟨j,nj,sj⟩ := pick {i} (by simp)
  have ij : i ≠ j := fun e => nj (mem_singleton.mpr e.symm)
  have r := right h j (by
    by_contra n
    exact ij (at_most_one h.cc h.cb h.noBC ni n))
  exact ⟨i,j,ij,eq,r,ni,fun z => h.distinct j
    ((aligned h j z (by simpa [S] using sj)).symm.trans r)⟩

/-- The two incoming colours at B agree position by position with the
old ones. Each new colour in A and C was absent from its receiving column. -/
theorem recolour (h : Colours A B C) (size : 3 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧
      Function.Injective (Function.update A (some i) (B (some j))) ∧
      Function.Injective (Function.update (Function.update B (some i) (A (some i)))
        (some j) (C (some j))) ∧
      Function.Injective (Function.update C (some j) (B (some i))) := by
  classical
  obtain ⟨i,j,ne,a,c,mi,mj⟩ := choose_two h size
  have aux {f : Option ι → γ} (inj : Function.Injective f) (x : Option ι)
      (y : γ) (hy : y ∉ Set.range f) : Function.Injective (Function.update f x y) := by
    intro u v e
    by_cases p : u=x <;> by_cases q : v=x
    · exact p.trans q.symm
    · simp [p,q] at e
      exact False.elim (hy ⟨v,e.symm⟩)
    · simp [p,q] at e
      exact False.elim (hy ⟨u,e⟩)
    apply inj
    simpa [p,q] using e
  refine ⟨i,j,ne,aux h.ca _ _ mj,?_,aux h.cc _ _ mi⟩
  rw [← a,← c,Function.update_eq_self,Function.update_eq_self]
  exact h.cb
end RotaSeries.P04.Triple
