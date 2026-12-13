module
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Perm

/-! The square of commuting switches cannot carry four involutions
with the indicated fixed points. Work just on the orbit of i. -/
@[expose] public section
namespace RotaSeries.P04
variable {ι : Type*}

def ReflectsAt (a : Equiv.Perm ι) (i : ι) :=
  Function.Involutive a ∧ ∀ x, a x = x ↔ x = i

theorem impossible_square [Finite ι] {i j : ι} (ne : i ≠ j)
    {a b c d : Equiv.Perm ι} (ha : ReflectsAt a i) (hb : ReflectsAt b j)
    (hc : ReflectsAt c j) (hd : ReflectsAt d i) (eq : a*b = c*d) : False := by
  classical
  let w := a * b
  let x := fun t : ℕ => (w ^ t) i
  have zero : x 0 = i := by simp [x]
  have step (t) : x (t+1) = w (x t) := by simp [x,pow_succ']
  have ab (z) : w z = a (b z) := rfl
  have cd (z) : w z = c (d z) := by rw [show w = c*d from eq]; rfl
  have pos : ∃ n : ℕ, 0 < n ∧ x n = i := by
    obtain ⟨n,p,h⟩ := (isOfFinOrder_of_finite w).exists_pow_eq_one
    exact ⟨n,p,by simp [x,h]⟩
  let n := Nat.find pos
  have pn : 0 < n ∧ x n = i := Nat.find_spec pos
  have refls (t s : ℕ) (ht : t+s=n) : a (x t) = x s ∧ d (x t) = x s := by
    induction t generalizing s with
    | zero =>
      have h : s=n := by omega
      rw [zero,h,pn.2]
      exact ⟨(ha.2 i).mpr rfl,(hd.2 i).mpr rfl⟩
    | succ t ih =>
      obtain ⟨e,f⟩ := ih (s+1) (by omega)
      rw [step] at e f ⊢
      constructor
      · apply w.injective
        rw [← e,ab (x t),ha.1,ab,hb.1]
      · apply w.injective
        rw [← f,cd (x t),cd,hd.1,hc.1]
  let t := n/2
  by_cases even : t+t=n
  · have h := (ha.2 _).mp (refls t t even).1
    have l : n ≤ t := Nat.find_min' pos ⟨by omega,h⟩
    omega
  have h : t+1+t=n := by dsimp [t] at *;omega
  obtain ⟨u,v⟩ := refls (t+1) t h
  have bj : x t = j := (hb.2 _).mp (by rw [step,ab,ha.1] at u;exact u)
  have cj : x (t+1) = j := (hc.2 _).mp (by nth_rw 2 [step]; rw [cd,← v,hd.1])
  have z := step t
  rw [bj,cj,ab,(hb.2 j).mpr rfl] at z
  exact ne ((ha.2 j).mp z.symm).symm
end RotaSeries.P04
