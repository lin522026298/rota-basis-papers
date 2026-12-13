module

public import RotaSeries.P08.SAT
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Variable occurrences, with one independently chosen cycle per variable. -/

@[expose] public section

namespace RotaSeries.P08

abbrev Pos (C : Type) := C × Fin 3

variable {P X C : Type}

def Repeated (label : P → X) : Prop :=
  ∀ i, ∃ j, label j = label i ∧ i ≠ j

structure Cycles (label : P → X) where
  perm : X → Equiv.Perm P
  cyc : ∀ x, (perm x).IsCycleOn {i | label i = x}
  repeated : Repeated label

namespace Cycles

variable {label : P → X} (S : Cycles label)

theorem exists_of_repeated [Finite P] (h : Repeated label) : Nonempty (Cycles label) := by
  classical
  letI := Fintype.ofFinite P
  have hx (x : X) : ∃ f : Equiv.Perm P, f.IsCycleOn {i | label i = x} := by
    obtain ⟨f,hf,_⟩ := Finset.exists_cycleOn (Finset.univ.filter (fun i => label i = x))
    exact ⟨f, by simpa using hf⟩
  choose f hf using hx
  exact ⟨⟨f,hf,h⟩⟩

def next (i : P) := S.perm (label i) i

theorem keep (i : P) : label (S.next i) = label i :=
  (S.cyc (label i)).1.mapsTo (show i ∈ {j | label j = label i} from rfl)

theorem moves (i : P) : S.next i ≠ i := by
  obtain ⟨j,he,hne⟩ := S.repeated i
  exact (S.cyc (label i)).apply_ne ⟨i,rfl,j,he,hne⟩ rfl

theorem injective : Function.Injective S.next := by
  intro i j h
  have e : label i = label j := (S.keep i).symm.trans ((congrArg label h).trans (S.keep j))
  unfold next at h
  rw [e] at h
  exact (S.perm (label j)).injective h

theorem propagate [Finite P] (A : P → Prop) (step : ∀ i, A i → A (S.next i))
    {i j} (e : label i = label j) (hi : A i) : A j := by
  obtain ⟨n,hn⟩ := ((S.cyc (label j)).2 (x := i) e (y := j) rfl).exists_nat_pow_eq
  have aux (k : ℕ) : ∀ w, (S.perm (label j) ^ k) i = w → label w = label j ∧ A w := by
    induction k with
    | zero =>
      rintro w rfl
      simpa using And.intro e hi
    | succ k ih =>
      rintro w rfl
      obtain ⟨he,ha⟩ := ih _ rfl
      rw [pow_succ', Equiv.Perm.mul_apply]
      have h := And.intro (S.keep ((S.perm (label j) ^ k) i)) (step _ ha)
      unfold next at h
      rw [he] at h
      exact h
  exact (aux n j hn).2

/-- Every injective allowed choice comes from a truth assignment. -/
theorem matching [Finite P] (A : P → P) (ha : Function.Injective A)
    (allowed : ∀ i, A i = i ∨ A i = S.next i) :
    ∃ v : X → Bool, ∀ i, A i = if v (label i) then S.next i else i := by
  classical
  have step (i : P) (hi : A i = S.next i) : A (S.next i) = S.next (S.next i) := by
    rcases allowed (S.next i) with h|h
    · exact (S.moves i (ha (h.trans hi.symm))).elim
    · exact h
  refine ⟨fun x => decide (∃ i, label i = x ∧ A i = S.next i), fun i => ?_⟩
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨j,hj,hA⟩ := h
    exact S.propagate (fun k => A k = S.next k) step hj hA
  · rename_i h
    exact (allowed i).resolve_right (fun hA => h ⟨i,rfl,hA⟩)

def pick (v : X → Bool) (i : P) := if v (label i) then S.next i else i

theorem pick_keep (v : X → Bool) (i : P) : label (S.pick v i) = label i := by
  unfold pick
  split
  · exact S.keep i
  · rfl

theorem pick_bijective [Finite P] (v : X → Bool) : Function.Bijective (S.pick v) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  have h' := (S.pick_keep v i).symm.trans ((congrArg label h).trans (S.pick_keep v j))
  unfold pick at h
  rw [h'] at h
  split at h
  · exact S.injective h
  · exact h

end Cycles

/-- A pair separated in two nontrivial partitions, for the greedy final columns. -/
theorem simultaneous_pair {A B : Type} (f : P → A) (g : P → B)
    (hf : ∃ i j, f i ≠ f j) (hg : ∃ i j, g i ≠ g j) :
    ∃ i j, f i ≠ f j ∧ g i ≠ g j := by
  obtain ⟨i,j,hij⟩ := hf
  obtain ⟨k,l,hkl⟩ := hg
  by_cases h : g i = g j
  · obtain ⟨w,hw⟩ : ∃ w, g i ≠ g w := by
      by_cases hik : g i = g k
      · exact ⟨l,hik.symm ▸ hkl⟩
      · exact ⟨k,hik⟩
    by_cases h' : f i = f w
    · exact ⟨j,w,fun hj => hij (h'.trans hj.symm),fun hj => hw (h.trans hj)⟩
    · exact ⟨i,w,h',hw⟩
  · exact ⟨i,j,hij,h⟩

end RotaSeries.P08
