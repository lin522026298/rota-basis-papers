module

public import RotaSeries.P08.Stars

/-!
The two remaining labels of each colour have heads a and mate σ a. Their
side bits encode arbitrary partitions, including the near-rainbow witness.
The cut transport lemmas below work with the actual endpoints in the
padded graph. No colour condition is built into its connectedness test.
-/

@[expose] public section

namespace RotaSeries.P08.Columns.Padded

open Shifts
open scoped Classical

variable {C X : Type}

abbrev Sides (C : Type) := Head C → Bool → Bool

def leg (σ : Equiv.Perm (Pos C)) (a : Head C) : Bool → Head C
  | false => a
  | true => mate σ a

theorem leg_injective {σ : Equiv.Perm (Pos C)} (hs : ∀ i, σ i ≠ i)
    (a : Head C) : Function.Injective (leg σ a) := by
  rintro (_|_) (_|_) h
  · rfl
  · exact (mate_ne σ hs a h.symm).elim
  · exact (mate_ne σ hs a h).elim
  · rfl

def Connected (σ : Equiv.Perm (Pos C)) (d : Sides C) (s : Bool) :=
  ∀ b : Option (Head C) → Bool, b none = false →
    (∀ a k, d a k = s → b (some (leg σ a k)) = b (tail σ a (leg σ a k))) →
    ∀ x, b (some x) = false

def SplitPairs (d : Sides C) := ∀ a, d a false ≠ d a true

def Defects (d : Sides C) :=
  ∃ a b, a ≠ b ∧ d a false = d a true ∧ d b false = d b true ∧
    d a false ≠ d b false ∧ ∀ c, c ≠ a → c ≠ b → d c false ≠ d c true

def localKey (i : Pos C) (k : Fin 3) : Head C := cell (.inl i) k
def clauseKey (i : Pos C) : Head C := cell (.inr i.1) i.2

/-- Re-express the old edge bits in the six-edge order rv,rw,rz,vw,vz,wz. -/
def unpack (σ : Equiv.Perm (Pos C)) (d : Sides C) : Split C where
  box i :=
    ⟨d (localKey (σ.symm i) 1) true, d (clauseKey i) true, d (localKey i 2) true,
      d (localKey i 2) false, d (localKey i 1) false, d (localKey i 0) false⟩
  link j :=
    ⟨d (localKey (j,0) 0) true, d (localKey (j,1) 0) true, d (localKey (j,2) 0) true,
      d (clauseKey (j,0)) false,d (clauseKey (j,2)) false,d (clauseKey (j,1)) false⟩

/-- Add one hr and one rp to each side, crosswise between the two new colours. -/
def pack (σ : Equiv.Perm (Pos C)) (A : Split C) : Sides C
  | .inl (.inl i,0), false => (A.box i).wz
  | .inl (.inl i,1), false => (A.box i).vz
  | .inl (.inl i,2), false => (A.box i).vw
  | .inl (.inr j,k), false => A.arc (j,k)
  | .inl (.inl i,0), true => A.attach i
  | .inl (.inl i,1), true => (A.box (σ i)).rv
  | .inl (.inl i,2), true => (A.box i).rz
  | .inl (.inr j,k), true => (A.box (j,k)).rw
  | .inr _, b => b

theorem unpack_pack (σ : Equiv.Perm (Pos C)) (A : Split C) : unpack σ (pack σ A) = A := by
  cases A with
  | mk b l =>
    unfold unpack
    congr 1
    · funext i
      simp only [localKey,clauseKey,cell,pack,Equiv.apply_symm_apply]

private def liftBits (u : Pos C → Triple Bool) (v : C → Triple Bool) :
    Option (Head C) → Bool
  | none => false
  | some (.inr _) => false
  | some (.inl (.inl i,0)) => (u i).c
  | some (.inl (.inl i,1)) => (u i).a
  | some (.inl (.inl i,2)) => (u i).b
  | some (.inl (.inr j,0)) => (v j).b
  | some (.inl (.inr j,1)) => (v j).c
  | some (.inl (.inr j,2)) => (v j).a

theorem secondary {σ : Equiv.Perm (Pos C)} (hs : ∀ i, σ i ≠ i) (a : Head C) :
    tail σ a (mate σ a) = otherTail (mate σ a) := by
  unfold tail
  simp [(mate_ne σ hs a).symm,alt_mate]

/-- The root and both pendant vertices can all receive zero in an
extension of a cut. Thus spanning survives their deletion. -/
theorem Connected.spans {σ : Equiv.Perm (Pos C)} {s : Bool} {d : Sides C}
    (h : Connected σ d s) (hs : ∀ i, σ i ≠ i) : (unpack σ d).Spanning s := by
  intro u v hi ha
  have allBits : ∀ x, liftBits u v (some x) = false := by
    apply h _ rfl
    intro a k hk
    cases k
    · change liftBits u v (some a) = liftBits u v (tail σ a a)
      rw [show tail σ a a = mainTail a by simp [tail]]
      obtain (⟨i|j,k⟩|b) := a
      · obtain ⟨_,_,_,vw,vz,wz⟩ := hi i
        fin_cases k
        · exact (wz hk).symm
        · exact vz hk
        · exact (vw hk).symm
      · obtain ⟨_,_,_,xy,xz,yz⟩ := ha j
        fin_cases k
        · exact (xy hk).symm
        · exact (yz hk).symm
        · exact xz hk
      · cases b <;> rfl
    · change liftBits u v (some (mate σ a)) = liftBits u v (tail σ a (mate σ a))
      rw [secondary hs]
      obtain (⟨i|j,k⟩|b) := a
      · fin_cases k
        · obtain ⟨j,k⟩ := i
          obtain ⟨x,y,z,_⟩ := ha j
          fin_cases k
          · exact (x hk).symm
          · exact (y hk).symm
          · exact (z hk).symm
        · have hrv := (hi (σ i)).1
          change d (localKey (σ.symm (σ i)) 1) true = s → false = (u (σ i)).a at hrv
          rw [σ.symm_apply_apply] at hrv
          exact (hrv hk).symm
        · exact ((hi i).2.2.1 hk).symm
      · exact ((hi (j,k)).2.1 hk).symm
      · cases b <;> rfl
  exact ⟨fun i => ⟨allBits (localKey i 1),allBits (localKey i 2),allBits (localKey i 0)⟩,
    fun j => ⟨allBits (clauseKey (j,2)),allBits (clauseKey (j,0)),allBits (clauseKey (j,1))⟩⟩

/-- In the converse direction the special colours have been split crosswise. -/
theorem connected_of_spans {σ : Equiv.Perm (Pos C)} {s : Bool} {d : Sides C}
    (hs : ∀ i, σ i ≠ i) (h : (unpack σ d).Spanning s)
    (hp : ∀ a k, d (.inr a) k = k) : Connected σ d s := by
  intro b h0 hb
  have primary (a) (e : d a false = s) : b (some a) = b (mainTail a) := by
    simpa [leg,tail] using hb a false e
  have second (a) (e : d a true = s) : b (some (mate σ a)) = b (otherTail (mate σ a)) := by
    simpa only [leg,secondary hs] using hb a true e
  have rb : b (some (r C)) = false := by
    cases s
    · exact (primary (.inr false) (hp _ _)).trans h0
    · exact (second (.inr true) (hp _ _)).trans h0
  have pb : b (some (p C)) = false := by
    cases s
    · exact (primary (.inr true) (hp _ _)).trans rb
    · exact (second (.inr false) (hp _ _)).trans rb
  let u := fun i => Triple.mk (b (some (localKey i 1))) (b (some (localKey i 2)))
    (b (some (localKey i 0)))
  let v := fun j => Triple.mk (b (some (clauseKey (j,2)))) (b (some (clauseKey (j,0))))
    (b (some (clauseKey (j,1))))
  have hi (i) : (unpack σ d).Inside s u i := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro he
      have e := second (localKey (σ.symm i) 1) he
      change b (some (localKey (σ (σ.symm i)) 1)) = b (some (r C)) at e
      rw [σ.apply_symm_apply,rb] at e
      exact e.symm
    · exact fun he => (second (clauseKey i) he |>.trans rb).symm
    · exact fun he => (second (localKey i 2) he |>.trans rb).symm
    · exact fun he => (primary (localKey i 2) he).symm
    · exact fun he => (primary (localKey i 1) he)
    · exact fun he => (primary (localKey i 0) he).symm
  have ha (j) : (unpack σ d).Across s u v j := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact fun he => (second (localKey (j,0) 0) he).symm
    · exact fun he => (second (localKey (j,1) 0) he).symm
    · exact fun he => (second (localKey (j,2) 0) he).symm
    · exact fun he => (primary (clauseKey (j,0)) he).symm
    · exact fun he => (primary (clauseKey (j,2)) he)
    · exact fun he => (primary (clauseKey (j,1)) he).symm
  obtain ⟨hu,hv⟩ := h u v hi ha
  rintro (⟨i|j,k⟩|a)
  · fin_cases k
    · exact (hu i).2.2
    · exact (hu i).1
    · exact (hu i).2.1
  · fin_cases k
    · exact (hv j).2.1
    · exact (hv j).2.2
    · exact (hv j).1
  · cases a
    · exact rb
    · exact pb


variable [Fintype C] {F : C → Triple X}

noncomputable def succPerm (S : Cycles (label F)) :=
  Equiv.ofBijective S.next (Finite.injective_iff_bijective.mp S.injective)

theorem succPerm_moves (S : Cycles (label F)) : ∀ i, succPerm S i ≠ i := S.moves

theorem pack_connected (S : Cycles (label F)) (A : Split C) (ht : A.TwoTrees) (s : Bool) :
    Connected (succPerm S) (pack (succPerm S) A) s := by
  apply connected_of_spans (succPerm_moves S) _ (fun _ _ => rfl)
  rw [unpack_pack]
  exact (ht s).1

theorem pack_pairs (S : Cycles (label F)) {A : Split C} (hr : A.Rainbow S) :
    SplitPairs (pack (succPerm S) A) := by
  rintro (⟨i|j,k⟩|a)
  · fin_cases k
    · exact (hr i).1
    · exact (hr i).2.1
    · exact (hr i).2.2.1.symm
  · exact (hr (j,k)).2.2.2.symm
  · exact Bool.false_ne_true

theorem pack_defects (S : Cycles (label F)) {A : Split C} {i}
    (hd : A.TwoDefects S i) : Defects (pack (succPerm S) A) := by
  obtain ⟨hr,h₁,h₂,h₃,h₄,h₅⟩ := hd
  refine ⟨localKey i 0,clauseKey i,by simp [localKey,clauseKey,cell], h₁,h₂.symm,?_,?_⟩
  · exact fun e => h₃ (h₁.symm.trans e)
  · rintro (⟨j|j,k⟩|a) hn hm
    · by_cases he : j = i
      · subst j
        fin_cases k
        · exact (hn rfl).elim
        · exact h₄
        · exact h₅.symm
      · fin_cases k
        · exact (hr j he).1
        · exact (hr j he).2.1
        · exact (hr j he).2.2.1.symm
    · have hji : (j,k) ≠ i := fun he => hm (congrArg clauseKey he)
      exact (hr (j,k) hji).2.2.2.symm
    · exact Bool.false_ne_true

theorem unpack_trees (S : Cycles (label F)) {d : Sides C}
    (ht : ∀ s, Connected (succPerm S) d s) : (unpack (succPerm S) d).TwoTrees := by
  have hs : ∀ s, (unpack (succPerm S) d).Spanning s :=
    fun s => (ht s).spans (succPerm_moves S)
  exact (Split.twoTrees_iff _).2 ⟨Split.box_spans _ hs,Split.link_spans _ hs⟩

theorem unpack_rainbow (S : Cycles (label F)) {d : Sides C} (hr : SplitPairs d) :
    (unpack (succPerm S) d).Rainbow S := by
  intro i
  let A := unpack (succPerm S) d
  have ha : A.attach i = d (localKey i 0) true := by
    obtain ⟨j,k⟩ := i
    fin_cases k <;> rfl
  have hb : A.arc i = d (clauseKey i) false := by
    obtain ⟨j,k⟩ := i
    fin_cases k <;> rfl
  change A.Proper S i
  unfold Split.Proper
  rw [ha,hb]
  refine ⟨hr (localKey i 0),?_,(hr (localKey i 2)).symm,(hr (clauseKey i)).symm⟩
  change d (localKey i 1) false ≠ d (localKey ((succPerm S).symm (succPerm S i)) 1) true
  rw [(succPerm S).symm_apply_apply]
  exact hr _

theorem colour_iff_residual (S : Cycles (label F)) :
    Colourable F ↔ ∃ d, SplitPairs d ∧ ∀ s, Connected (succPerm S) d s := by
  rw [nae_iff_trees F S]
  constructor
  · rintro ⟨A,ht,hr⟩
    exact ⟨_,pack_pairs S hr,pack_connected S A ht⟩
  · rintro ⟨d,hr,ht⟩
    exact ⟨_,unpack_trees S ht,unpack_rainbow S hr⟩

end RotaSeries.P08.Columns.Padded
