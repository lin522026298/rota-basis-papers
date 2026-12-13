module
public import RotaSeries.P04.Supports
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The near-decomposition lemma for paving direction supports -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

variable {F : Switching α m r}

/-- The hyperplanes of a paving matroid give cuts of capacity r-1. -/
def PavingCuts (A : Cuts α r) : Prop := ∀ H ∈ A.sets, A.cap H + 1 = r

/-- Input bases supply at least m occurrences outside each hyperplane. -/
def Supply (F : Switching α m r) (A : Cuts α r) : Prop :=
  ∀ {C}, F.legal C → ∀ H ∈ A.sets, (∑ j, (C j ∩ H).card) ≤ m * A.cap H

lemma Cuts.Bad.contained (hi : A.Bad X H) (hp : PavingCuts A) (hx : X.card = r) :
    X ⊆ H := by
  have h₁ := hp H hi.mem
  have h₂ := hi.high
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))

namespace MinSupport
lemma same (l : MinSupport F A C) (hp : PavingCuts A)
    (hi : A.Bad (C i) H) (hj : A.Bad (C j) K) : H = K := by
  by_contra hn
  have hij : i ≠ j := by
    rintro rfl
    exact (not_lt_of_ge hj.high.le) (hi.slack (F.size l.ok _) hj.mem hn)
  obtain ⟨e,hs⟩ := F.switch l.ok hij
  have hx := hi.contained hp (F.size l.ok _)
  have hy := hj.contained hp (F.size l.ok _)
  have hlt : (H ∩ K).card < (C i).card := by
    have h₁ := A.link H hi.mem K hj.mem hn
    have h₂ := A.lt _ hi.mem
    have h₃ := A.lt _ hj.mem
    rw [F.size l.ok]
    omega
  obtain ⟨x,hxk,hyh⟩ := crossing_pair e hx hy hlt
  obtain ⟨D,hd,dk,di,dj⟩ := hs x
  obtain ⟨_,J,hJ,_⟩ := l.transfer hij hi x.property (e x).property
    (hx (mem_sdiff.mp x.property).1) hyh hd dk di dj
  by_cases he : K = J
  · subst J;exact hxk hJ.enter
  exact (not_lt_of_ge hJ.high) (hj.slack (F.size l.ok _) hJ.mem he)

lemma slack (l : MinSupport F A C) (supply : Supply F A)
    (hi : A.Bad (C i) H) : ∃ j, (C j ∩ H).card < A.cap H := by
  by_contra! h
  have hs := supply l.ok _ hi.mem
  have ht : ∑ _ : Fin m, A.cap H < ∑ j, (C j ∩ H).card :=
    sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,hi.high⟩
  simp at ht
  omega

lemma away (l : MinSupport F A C) (hp : PavingCuts A) (hi : A.Bad (C i) H)
    (hs : (C j ∩ H).card < A.cap H) :
    2 ≤ (C j \ H).card ∧ C j \ H ⊆ C j \ C i := by
  have h₁ := hp _ hi.mem
  have h₂ := card_sdiff_add_card_inter (C j) H
  rw [F.size l.ok] at h₂
  exact ⟨by omega,sdiff_subset_sdiff (Subset.refl _) (hi.contained hp (F.size l.ok _))⟩

/-- A second bad column would survive a transfer from the first to a
different cut. Minimality rules this out. -/
theorem near (l : MinSupport F A C) (hp : PavingCuts A) (supply : Supply F A)
    (hi : A.Bad (C i) H) (k) (hki : k ≠ i) : A.Good (C k) := by
  apply Cuts.good_of_not_bad
  rintro ⟨K,hK⟩
  have h := l.same hp hi hK
  subst K
  obtain ⟨j,hs⟩ := l.slack supply hi
  have hij : i ≠ j := by rintro rfl;have := hi.high;omega
  have hkj : k ≠ j := by rintro rfl;have := hK.high;omega
  obtain ⟨ha,hb⟩ := l.away hp hi hs
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C j \ H).card by omega)
  obtain ⟨e,hm⟩ := F.switch l.ok hij
  obtain ⟨x,hx⟩ := e.surjective ⟨y,hb hy⟩
  obtain ⟨D,hd,dk,di,dj⟩ := hm x
  have h₁ := (hi.contained hp (F.size l.ok _)) (mem_sdiff.mp x.property).1
  have h₂ : (e x).val ∉ H := by rw [hx]; exact (mem_sdiff.mp hy).2
  obtain ⟨ld,J,hJ,bad⟩ := l.transfer hij hi x.property (e x).property h₁ h₂ hd dk di dj
  rw [← dk k hki hkj] at hK
  have he := ld.same hp hK bad
  subst J
  exact (not_lt_of_ge hJ.high) hs

/-- Every minimum either solves the problem or contains exactly one
bad support and a donor with at least two directions outside its flat. -/
theorem near_dichotomy (l : MinSupport F A C) (hp : PavingCuts A) (supply : Supply F A) :
    (∀ i, A.Good (C i)) ∨
      ∃ i H, A.Bad (C i) H ∧ (∀ k, k ≠ i → A.Good (C k)) ∧
        ∃ j, i ≠ j ∧ 2 ≤ (C j \ H).card ∧ C j \ H ⊆ C j \ C i := by
  by_cases h : ∃ i H, A.Bad (C i) H
  · obtain ⟨i,H,hi⟩ := h
    obtain ⟨j,hs⟩ := l.slack supply hi
    exact Or.inr ⟨i,H,hi,l.near hp supply hi,j,
      by rintro rfl;have := hi.high;omega,l.away hp hi hs⟩
  exact Or.inl (fun i => Cuts.good_of_not_bad (fun hh => h ⟨i,hh⟩))

end MinSupport
end RotaSeries.P04
