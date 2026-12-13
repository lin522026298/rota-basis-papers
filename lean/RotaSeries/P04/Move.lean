module
public import RotaSeries.P04.Match
public import RotaSeries.P04.Penalty

/-! # Minimal layouts and the transfer of excess -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {m r : ℕ} {col : α → Fin m} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j : Fin m} {a b : α} {A : Cuts α r}

lemma Allowed.rainbow (h : Allowed col X Y a b) (hi : Set.InjOn col (X : Set α))
    (ha : a ∈ X) : Set.InjOn col (sw X a b : Set α) := by
  have miss : ∀ x ∈ X.erase a, col x ≠ col b := by
    intro x hx he
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    exact h.elim (fun k => hn (hi hx ha (he.trans k.symm)))
      (fun k => k.2 (mem_image.mpr ⟨x,hx,he⟩))
  intro x hx y hy he
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · rfl
  · exact False.elim (miss y hy' he.symm)
  · exact False.elim (miss x hx' he)
  · exact hi (mem_erase.mp hx').2 (mem_erase.mp hy').2 he

lemma sw_pair (hd : Disjoint X Y) (ha : a ∈ X) (hb : b ∈ Y) :
    Disjoint (sw X a b) (sw Y b a) ∧ sw X a b ∪ sw Y b a = X ∪ Y := by
  constructor
  · refine disjoint_left.mpr ?_
    intro z hx hy
    have hz : z ∈ X → z ∉ Y := fun h => disjoint_left.mp hd h
    have hab : a ≠ b := fun h => disjoint_left.mp hd ha (h.symm ▸ hb)
    simp only [sw,mem_insert,mem_erase] at hx hy
    grind
  · ext z
    simp only [sw,mem_union,mem_insert,mem_erase]
    grind

theorem Layout.move (l : Layout E col r C) (hij : i ≠ j)
    (ha : a ∈ C i) (hb : b ∈ C j) (h : Allowed col (C i) (C j) a b) :
    ∃ D, Layout E col r D ∧ D i = sw (C i) a b ∧ D j = sw (C j) b a ∧
      ∀ k, k ≠ i → k ≠ j → D k = C k := by
  have d := l.disj hij
  let D := fun k => if k = i then sw (C i) a b else if k = j then sw (C j) b a else C k
  have di : D i = sw (C i) a b := by simp [D]
  have dj : D j = sw (C j) b a := by simp [D,hij.symm]
  have dk (k) (ki : k ≠ i) (kj : k ≠ j) : D k = C k := by simp [D,ki,kj]
  obtain ⟨dx,du⟩ := sw_pair d ha hb
  have dU : D i ∪ D j = C i ∪ C j := by rw [di,dj,du]
  have dn (k) (ki : k ≠ i) (kj : k ≠ j) : Disjoint (D k) (D i) ∧ Disjoint (D k) (D j) := by
    rw [← disjoint_union_right,dU,dk k ki kj,disjoint_union_right]
    exact ⟨l.disj ki,l.disj kj⟩
  refine ⟨D,⟨?_,?_,?_,?_⟩,di,dj,dk⟩
  · intro k
    by_cases ki : k=i
    · rw [ki,di,Cuts.sw_size ha (disjoint_left.mp d.symm hb),l.size]
    by_cases kj : k=j
    · rw [kj,dj,Cuts.sw_size hb (disjoint_left.mp d ha),l.size]
    rw [dk k ki kj,l.size]
  · intro k
    by_cases ki : k=i
    · rw [ki,di];exact h.rainbow (l.rainbow i) ha
    by_cases kj : k=j
    · rw [kj,dj];exact h.symm.rainbow (l.rainbow j) hb
    rw [dk k ki kj];exact l.rainbow k
  · intro k w kw
    have dx' : Disjoint (D i) (D j) := by rwa [di,dj]
    by_cases ki : k=i
    · subst k
      by_cases wj : w=j
      · subst w;exact dx'
      exact (dn w kw.symm wj).1.symm
    by_cases kj : k=j
    · subst k
      by_cases wi : w=i
      · subst w;exact dx'.symm
      exact (dn w wi kw.symm).2.symm
    by_cases wi : w=i
    · subst w;exact (dn k ki kj).1
    by_cases wj : w=j
    · subst w;exact (dn k ki kj).2
    rw [dk k ki kj,dk w wi wj];exact l.disj kw
  · rw [← l.cover]
    ext z
    simp only [mem_biUnion,mem_univ,true_and]
    have hd (B : Fin m → Finset α) :
        (∃ k, z ∈ B k) ↔ z ∈ B i ∪ B j ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ z ∈ B k := by
      rw [mem_union]
      grind
    rw [hd D,hd C,dU]
    apply or_congr_right
    exact exists_congr (fun k => by by_cases ki : k = i <;> by_cases kj : k = j <;>
      simp [ki,kj,D])

namespace Cuts
def total (A : Cuts α r) (C : Fin m → Finset α) := ∑ k, A.debt (C k)

structure Best (A : Cuts α r) (E : Finset α) (col : α → Fin m) (C : Fin m → Finset α)
    : Prop extends Layout E col r C where
  least : ∀ D, Layout E col r D → A.total C ≤ A.total D

lemma total_pair {D : Fin m → Finset α} (hij : i ≠ j)
    (hk : ∀ k, k ≠ i → k ≠ j → D k = C k) :
    A.total D + A.debt (C i) + A.debt (C j) =
      A.total C + A.debt (D i) + A.debt (D j) := by
  let S := (univ.erase i).erase j
  have e (B : Fin m → Finset α) :
      A.total B = (∑ k ∈ S, A.debt (B k)) + A.debt (B j) + A.debt (B i) := by
    unfold total S
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),sum_erase_add _ _ (mem_univ i)]
  have hs : (∑ k ∈ S, A.debt (D k)) = ∑ k ∈ S, A.debt (C k) :=
    sum_congr rfl fun k h => congrArg A.debt (hk k (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1)
  rw [e D,e C,hs];omega

/-- At a minimum every possible repair transfers exactly one unit of
excess. If it did not, the total would decrease. -/
theorem Best.transfer (l : A.Best E col C) (hij : i ≠ j)
    (hi : A.Bad (C i) H) (ha : a ∈ C i) (hb : b ∈ C j) (h₁ : a ∈ H) (h₂ : b ∉ H)
    (h : Allowed col (C i) (C j) a b) :
    (∃ K, A.Blocks (C j) K a b) ∧
    ∃ D, A.Best E col D ∧ D i = sw (C i) a b ∧ D j = sw (C j) b a ∧
      ∀ k, k ≠ i → k ≠ j → D k = C k := by
  obtain ⟨D,ld,di,dj,dk⟩ := l.toLayout.move hij ha hb h
  have he := total_pair (A := A) hij dk
  rw [di,dj] at he
  have hl := l.least D ld
  have na := disjoint_left.mp (l.disj hij) ha
  have nb := disjoint_left.mp (l.disj hij.symm) hb
  have hf := hi.repair (l.size i) ha nb h₁ h₂
  have hbl : ∃ K, A.Blocks (C j) K a b := by
    by_contra hno
    have := no_block hb na hno
    omega
  obtain ⟨K,hK⟩ := hbl
  have hg := hK.cost (l.size j) hb na
  exact ⟨⟨K,hK⟩,D,⟨ld,fun F hF => by have := l.least F hF; omega⟩,di,dj,dk⟩

end Cuts
end RotaSeries.P04
