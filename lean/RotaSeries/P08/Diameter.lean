module

public import RotaSeries.P08.Padded

/-! A rooted tree with at most two edges off the root has diameter at most four. -/

@[expose] public section

namespace RotaSeries.P08.Columns.Padded

variable {H : Type}

namespace Diameter

/-- The edge at x runs from f x to some x. None is the root. -/
def Rooted (f : H → Option H) :=
  ∀ b : Option H → Bool, b none = false →
    (∀ x, b (some x) = b (f x)) → ∀ x, b (some x) = false

inductive Reaches (f : H → Option H) : Option H → Prop where
  | root : Reaches f none
  | step (x : H) : Reaches f (f x) → Reaches f (some x)

variable {f : H → Option H}

theorem reaches (h : Rooted f) (x : H) : Reaches f (some x) := by
  classical
  let b := fun v => decide (¬ Reaches f v)
  have hroot : b none = false := by simp [b,Reaches.root]
  have he (i) : Reaches f (some i) ↔ Reaches f (f i) := by
    constructor
    · intro hi
      cases hi with
      | step _ hi => exact hi
    · exact Reaches.step _
  simpa [b] using h b hroot (fun i => by simp only [b,he i]) x

theorem no_cycle (h : Rooted f) (x y : H) (hx : f x = some y) (hy : f y = some x) :
    False := by
  have avoid (v) (hv : Reaches f v) : v ≠ some x ∧ v ≠ some y := by
    induction hv with
    | root => simp
    | step i _ ih =>
      constructor
      · intro he
        exact ih.2 ((congrArg f (Option.some.inj he)).trans hx)
      · intro he
        exact ih.1 ((congrArg f (Option.some.inj he)).trans hy)
  exact (avoid _ (reaches h x)).1 rfl

/-- A walk step may also stay put. -/
def Step (f : H → Option H) (u v : Option H) :=
  u = v ∨ ∃ x, (u = some x ∧ v = f x) ∨ (v = some x ∧ u = f x)

theorem Step.rev {u v} (e : Step f u v) : Step f v u := by
  rcases e with e|⟨x,h⟩
  · exact Or.inl e.symm
  · exact Or.inr ⟨x,h.symm⟩

theorem parent (x) : Step f (some x) (f x) := Or.inr ⟨x,Or.inl ⟨rfl,rfl⟩⟩

def WithinFour (f : H → Option H) (u v : Option H) :=
  ∃ a b c, Step f u a ∧ Step f a b ∧ Step f b c ∧ Step f c v

theorem WithinFour.rev {u v} (h : WithinFour f u v) : WithinFour f v u := by
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨c,b,a,h₄.rev,h₃.rev,h₂.rev,h₁.rev⟩

private theorem exceptional {x y : H} (h : ∀ i, f i ≠ none → i = x ∨ i = y)
    {u : Option H} (hu : ¬ Step f u none) : u = some x ∨ u = some y := by
  cases u with
  | none => exact (hu (Or.inl rfl)).elim
  | some i =>
    have hi : f i ≠ none := fun he => hu (he ▸ parent i)
    exact (h i hi).imp (congrArg some) (congrArg some)

private theorem depth_three (h : Rooted f) {x y : H}
    (hs : ∀ i, f i ≠ none → i = x ∨ i = y) (u : Option H) :
    ∃ a b, Step f u a ∧ Step f a b ∧ Step f b none := by
  by_cases hu : Step f u none
  · exact ⟨none,none,hu,Or.inl rfl,Or.inl rfl⟩
  obtain ⟨i,rfl⟩ : ∃ i, u = some i := by
    cases u
    · exact (hu (Or.inl rfl)).elim
    · exact ⟨_,rfl⟩
  refine ⟨f i,?_⟩
  by_cases hi : Step f (f i) none
  · exact ⟨none,parent _,hi,Or.inl rfl⟩
  obtain ⟨j,hij⟩ : ∃ j, f i = some j := (exceptional hs hi).elim
    (fun e => ⟨x,e⟩) (fun e => ⟨y,e⟩)
  refine ⟨f j,parent _,hij.symm ▸ parent _,?_⟩
  by_contra hj
  obtain ⟨k,hjk⟩ : ∃ k, f j = some k := (exceptional hs hj).elim
    (fun e => ⟨x,e⟩) (fun e => ⟨y,e⟩)
  have hn : i ≠ j := by
    rintro rfl
    exact no_cycle h i i hij hij
  have hm : j ≠ k := by
    rintro rfl
    exact no_cycle h j j hjk hjk
  have hki : k = i := by
    have ei := exceptional hs hu
    have ej := exceptional hs hi
    have ek := exceptional hs hj
    grind
  exact no_cycle h i j hij (hki ▸ hjk)

theorem at_most_four (h : Rooted f) {x y : H}
    (hs : ∀ i, f i ≠ none → i = x ∨ i = y) (u v : Option H) :
    WithinFour f u v := by
  by_cases hu : Step f u none
  · obtain ⟨a,b,h₁,h₂,h₃⟩ := depth_three h hs v
    exact ⟨none,b,a,hu,h₃.rev,h₂.rev,h₁.rev⟩
  by_cases hv : Step f v none
  · obtain ⟨a,b,h₁,h₂,h₃⟩ := depth_three h hs u
    exact ⟨a,b,none,h₁,h₂,h₃,hv.rev⟩
  by_cases huv : Step f u v
  · exact ⟨v,v,v,huv,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  have mid (i j : H) (e : ¬ Step f (some i) (some j))
      (hm : ∀ z, f z ≠ none → z = i ∨ z = j) :
      Step f (f i) none := by
    by_contra hne
    rcases exceptional hm hne with hi|hj
    · exact no_cycle h i i hi hi
    · exact e (hj ▸ parent _)
  have aux (i j : H) (e : ¬ Step f (some i) (some j))
      (hm : ∀ z, f z ≠ none → z = i ∨ z = j) :
      WithinFour f (some i) (some j) :=
    ⟨f i,none,f j,parent _,mid i j e hm,
      (mid j i (fun h' => e h'.rev) (fun z hz => (hm z hz).symm)).rev,(parent _).rev⟩
  rcases exceptional hs hu with rfl|rfl <;> rcases exceptional hs hv with rfl|rfl
  · exact (huv (Or.inl rfl)).elim
  · exact aux x y huv hs
  · exact aux y x huv (fun i hi => (hs i hi).symm)
  · exact (huv (Or.inl rfl)).elim

end Diameter

theorem input_diameter {C : Type} (σ : Equiv.Perm (Pos C)) (a : Head C)
    (u v : Option (Head C)) : Diameter.WithinFour (tail σ a) u v :=
  Diameter.at_most_four (input_rows σ a).1 (input_rows σ a).2 u v

theorem loopless {C : Type} (σ : Equiv.Perm (Pos C)) (a x : Head C) :
    tail σ a x ≠ some x :=
  fun he => Diameter.no_cycle (f := tail σ a) (input_rows σ a).1 x x he he

end RotaSeries.P08.Columns.Padded
