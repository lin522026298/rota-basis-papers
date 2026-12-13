module

public import RotaSeries.P08.Cycles

/-! Equivalence with the constrained two-row problem on occurrence columns. -/

@[expose] public section

namespace RotaSeries.P08.Rows

variable {X C : Type}

def label (F : Formula X C) (p : Pos C) := ((F p.1).get p.2).1

theorem repeated (F : Formula X C) : Repeated (label (encode F)) := by
  intro i
  let x := label (encode F) i
  by_cases h : i = (.pad x,0)
  · exact ⟨(.pad x,1), rfl, by rw [h]; simp⟩
  · exact ⟨(.pad x,0),rfl,h⟩

private theorem one_iff (a b c : Bool) :
    one a b c = true ↔ ∃ j : Fin 3,
      (a = true ↔ 0 = j) ∧ (b = true ↔ 1 = j) ∧ (c = true ↔ 2 = j) := by
  cases a <;> cases b <;> cases c <;> decide

/-- For each clause the edge at slot zero is the distinguished alpha-edge. -/
theorem one_iff_permutation (t : Triple Bool) :
    one t.a t.b t.c = true ↔
      ∃ B : Equiv.Perm (Fin 3), ∀ k, t.get k = true ↔ B k = 0 := by
  rw [one_iff]
  constructor
  · rintro ⟨j,ha,hb,hc⟩
    refine ⟨Equiv.swap j 0, ?_⟩
    intro k
    have h : Equiv.swap j 0 k = 0 ↔ k = j := by
      rw [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right]
    rw [h]
    fin_cases k
    · exact ha
    · exact hb
    · exact hc
  · rintro ⟨B,h⟩
    exact ⟨B.symm 0,(h 0).trans B.eq_symm_apply.symm,
      (h 1).trans B.eq_symm_apply.symm,(h 2).trans B.eq_symm_apply.symm⟩

open scoped Classical

def literal (F : Formula X C) (i : Pos C) (step : Bool) : Bool :=
  if ((F i.1).get i.2).2 then !step else step

/-- Columns after contraction. In row A only the own and successor labels
survive. Row B permutes the three labels in each clause. Its distinguished
edge must meet the beta-edge of row A. -/
def Fits (F : Formula X C) (S : Cycles (label F)) (A : Equiv.Perm (Pos C))
    (B : C → Equiv.Perm (Fin 3)) :=
  (∀ i, A i = i ∨ A i = S.next i) ∧
  ∀ c k, literal F (c,k) (decide (A (c,k) = S.next (c,k))) = true ↔ B c k = 0

def values (F : Formula X C) (v : X → Bool) (c : C) : Triple Bool :=
  ⟨val v (F c).a,val v (F c).b,val v (F c).c⟩

theorem test (F : Formula X C) (S : Cycles (label F)) (v : X → Bool)
    (A : Equiv.Perm (Pos C)) (ha : ∀ i, A i = S.pick v i) (c : C) (k : Fin 3) :
    literal F (c,k) (decide (A (c,k) = S.next (c,k))) =
      (values F v c).get k := by
  have he (i : Pos C) : decide (A i = S.next i) = v (label F i) := by
    rw [ha,Cycles.pick]
    cases e : v (label F i)
    · simp [ (S.moves i).symm]
    · simp
  rw [he]
  fin_cases k <;> rfl

theorem exact_iff_fits [Finite C] (F : Formula X C) (S : Cycles (label F)) :
    (∃ v, Exact F v) ↔ ∃ A B, Fits F S A B := by
  constructor
  · rintro ⟨v,hv⟩
    let A := Equiv.ofBijective (S.pick v) (S.pick_bijective v)
    have h (c : C) := (one_iff_permutation (values F v c)).1 (hv c)
    choose B hB using h
    refine ⟨A,B,?_,?_⟩
    · intro i
      change S.pick v i = i ∨ S.pick v i = S.next i
      unfold Cycles.pick
      split <;> simp
    · intro c k
      rw [test F S v A (fun _ => rfl)]
      exact hB c k
  · rintro ⟨A,B,hA,hB⟩
    obtain ⟨v,hv⟩ := S.matching A A.injective hA
    refine ⟨v, fun c => (one_iff_permutation (values F v c)).2 ⟨B c,?_⟩⟩
    intro k
    rw [← test F S v A hv]
    exact hB c k

/-- SAT is equivalent to an exact assignment of all occurrence edges to
occurrence columns in both movable rows. -/
theorem sat_iff_fits [Finite X] [Finite C] (F : Formula X C) :
    SAT F ↔ ∃ S A B, Fits (encode F) S A B := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite C
  rw [sat_iff]
  constructor
  · intro h
    obtain ⟨S⟩ := Cycles.exists_of_repeated (repeated F)
    exact ⟨S,(exact_iff_fits _ S).1 h⟩
  · rintro ⟨S,h⟩
    exact (exact_iff_fits _ S).2 h

end RotaSeries.P08.Rows
