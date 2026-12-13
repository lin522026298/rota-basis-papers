module
public import RotaSeries.P08.RowWitness

/-! Complete all fixed rows at once by two trees on the vertices
other than the two distinguished centres. -/
@[expose] public section
namespace RotaSeries.P08.Rows
open Finset
open scoped Classical

abbrev Centre := Option Bool
abbrev Arc (V : Type) := V × V
def joins {V : Type} (c : V → Bool) (e : Arc V) : Prop := c e.1 = c e.2
def crossesAll {V I : Type} (g : I → Arc V) : Prop :=
  ∀ c : V → Bool, (∀ i, joins c (g i)) → ∀ x y, c x = c y

variable {I V D : Type} [Fintype I] [Fintype V] [Nonempty V]

/-- Greedy Kruskal construction with one prescribed nonconstant
partition per labelled edge. Every merge reduces the component count. -/
theorem greedy (f : I → V → D)
    (hf : ∀ i, ∃ x y, f i x ≠ f i y) (hv : Fintype.card V = Fintype.card I + 1) :
    ∃ g : I → Arc V, (∀ i, f i (g i).1 ≠ f i (g i).2) ∧ crossesAll g := by
  classical
  have partialTree (T : Finset I) : ∃ (g : I → Arc V) (p : V → V),
      (∀ i ∈ T, f i (g i).1 ≠ f i (g i).2) ∧
      (univ.image p).card + T.card = Fintype.card V ∧
      ∀ c : V → Bool, (∀ i ∈ T, joins c (g i)) → ∀ x y, p x = p y → c x = c y := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Classical.arbitrary _,id,by simp,by simp,fun c _ _ _ e => congrArg c e⟩
    | @insert i T hi ih =>
      obtain ⟨g,p,good,n,conn⟩ := ih
      have bound := card_le_univ (insert i T)
      rw [card_insert_of_notMem hi] at bound
      have large : 1 < (univ.image p).card := by omega
      obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp large
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      obtain ⟨s,t,hst,split⟩ := simultaneous_pair p (f i) ⟨x,y,ne⟩ (hf i)
      let p' := fun u => if p u = p s then p t else p u
      let g' := Function.update g i (s,t)
      have small : univ.image p' = (univ.image p).erase (p s) := by
        ext z
        constructor
        · intro hz
          obtain ⟨u,_,rfl⟩ := mem_image.mp hz
          dsimp only [p']
          split
          · exact mem_erase.mpr ⟨hst.symm,mem_image_of_mem _ (mem_univ _)⟩
          next e => exact mem_erase.mpr ⟨e,mem_image_of_mem _ (mem_univ _)⟩
        intro hz
        obtain ⟨e,h⟩ := mem_erase.mp hz
        obtain ⟨u,_,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨u,mem_univ _,by simp [p',e]⟩
      refine ⟨g',p',?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa [g'] using split
        have h : j ≠ i := fun e => hi (e ▸ hj)
        simpa [g',h] using good j hj
      · rw [small,card_erase_of_mem (mem_image_of_mem _ (mem_univ s)),card_insert_of_notMem hi]
        omega
      intro c hc
      have z := conn c (fun j hj => by
        have h : j ≠ i := fun e => hi (e ▸ hj)
        simpa [g',h] using hc j (mem_insert_of_mem hj))
      have l : c s = c t := by simpa [joins,g'] using hc i (mem_insert_self i T)
      intro a b e
      simp only [p'] at e
      split at e <;> split at e
      · next a' b' => exact (z a s a').trans (z b s b').symm
      · next a' _ => exact (z a s a').trans (l.trans (z t b e))
      · next _ b' => exact (z a t e).trans (l.symm.trans (z b s b').symm)
      · exact z a b e
  obtain ⟨g,p,hg,n,hp⟩ := partialTree univ
  rw [card_univ] at n
  have hle : (univ.image p).card ≤ 1 := by omega
  exact ⟨g,fun i => hg _ (mem_univ i),fun c hc x y => hp c (fun i _ => hc i) x y
    (card_le_one.mp hle _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ y)))⟩

def push {U V : Type} (p : U → V) (e : Arc U) : Arc V := (p e.1,p e.2)

theorem build_two (f : I → V → Centre)
    (hf : ∀ i, Function.Surjective (f i)) (hv : Fintype.card V = Fintype.card I + 1) :
    ∃ g : Bool → I → Arc V, (∀ b, crossesAll (g b)) ∧
      ∀ i, crossesAll (fun b => push (f i) (g b i)) := by
  classical
  obtain ⟨A,ha,ga⟩ := greedy f (fun i => by
    obtain ⟨x,hx⟩ := hf i none
    obtain ⟨y,hy⟩ := hf i (some true)
    exact ⟨x,y,by rw [hx,hy];simp⟩) hv
  let Q := fun i z => decide (z = f i (A i).1 ∨ z = f i (A i).2)
  have oth : ∀ i, ∃ z, Q i z = false := by
    intro i
    have gen : ∀ a b : Centre, ∃ z : Centre, ¬(z=a ∨ z=b) := by decide
    obtain ⟨z,hz⟩ := gen (f i (A i).1) (f i (A i).2)
    exact ⟨z,decide_eq_false hz⟩
  obtain ⟨B,hb,gb⟩ := greedy (fun i x => Q i (f i x)) (fun i => by
    obtain ⟨z,hz⟩ := oth i
    obtain ⟨y,hy⟩ := hf i z
    refine ⟨(A i).1,y,?_⟩
    rw [hy,hz]
    simp [Q]) hv
  refine ⟨(fun b => if b then B else A),?_,?_⟩
  · intro b
    cases b
    · exact ga
    exact gb
  intro i c hc x y
  have gen : ∀ a b s t : Centre, a ≠ b →
      decide (s=a ∨ s=b) ≠ decide (t=a ∨ t=b) →
      ∀ u : Centre → Bool, u a = u b → u s = u t → ∀ x y, u x = u y := by
    intro a b s t e h u v w k l
    have ct (x : Centre) : x = none ∨ x = some false ∨ x = some true := by
      cases x with
      | none => simp
      | some b => cases b <;> simp
    have aux : ∀ a b s t : Centre, a ≠ b → decide (s=a ∨ s=b) ≠ decide (t=a ∨ t=b) →
        ∀ i j k : Bool, let u : Centre → Bool := fun z => z.elim i (fun r => if r then k else j)
                        u a = u b → u s = u t → ∀ x y, u x = u y := by decide
    have eq : u = fun z : Centre => z.elim (u none) (fun r => if r then u (some true) else u (some false)) := by
      funext z;rcases ct z with rfl|rfl|rfl <;>rfl
    rw [eq] at v w ⊢
    exact aux a b s t e h _ _ _ v w k l
  exact gen _ _ _ _ (ha i) (hb i) c (hc false) (hc true) x y

end RotaSeries.P08.Rows
