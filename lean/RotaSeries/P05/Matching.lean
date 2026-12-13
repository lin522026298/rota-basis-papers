module
public import RotaSeries.Common.MatroidPolytope

/-! Counting perfect matchings through one allowed edge by switchings.
Both bounds hold without asymptotic notation. -/
@[expose] public section
namespace RotaSeries.P05.Matching
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (G : I → I → Prop) {d : ℕ}

noncomputable def All : Finset (Equiv.Perm I) := univ.filter (fun p => ∀ i, G i (p i))
noncomputable def Through (i x : I) := (All G).filter (fun p => p i = x)
def Dense (d : ℕ) : Prop :=
  (∀ i, (univ.filter (fun x => ¬ G i x)).card ≤ d) ∧
  (∀ x, (univ.filter (fun i => ¬ G i x)).card ≤ d)

noncomputable def choices (p : Equiv.Perm I) (j x : I) : Finset I :=
  univ.filter (fun k => G j (p k) ∧ G k x)

lemma many (h : Dense G d) (p : Equiv.Perm I) (j x : I) :
    Fintype.card I - 2*d ≤ (choices G p j x).card := by
  let U := univ.filter (fun k => ¬ G j (p k))
  let V := univ.filter (fun k => ¬ G k x)
  have a : U.card ≤ d := by
    refine le_trans ?_ (h.1 j)
    exact card_le_card_of_injOn p (fun k hk => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hk).2⟩) p.injective.injOn
  have b : V.card ≤ d := h.2 x
  have c : univ ⊆ choices G p j x ∪ (U ∪ V) := by
    intro y _
    simp only [choices,U,V,mem_union,mem_filter,mem_univ]
    tauto
  have cc := (card_le_card c).trans (card_union_le _ _)
  rw [card_univ] at cc
  have := card_union_le U V
  omega

omit [Fintype I] [DecidableEq I] in
lemma count {T : Finset (Equiv.Perm I)} (s : Equiv.Perm I → Finset I) {k : ℕ}
    (h : ∀ p, k ≤ (s p).card) :
    T.card * k ≤ (T.sigma s).card := by
  rw [card_sigma]
  simpa using (sum_le_sum (s:=T) (f:=fun _ => k) (g:=fun p => (s p).card) (fun p _ => h p))

def swing (p : Equiv.Perm I) (i k : I) := (Equiv.swap i k).trans p

omit [Fintype I] in
lemma cancel (p : Equiv.Perm I) (i k : I) : swing (swing p i k) i k = p := by
  ext z
  simp [swing]

theorem upper (h : Dense G d) (i x : I) :
    (Through G i x).card * (Fintype.card I - 2*d) ≤ (All G).card := by
  let s := fun p : Equiv.Perm I => choices G p i x
  apply (count (T:=Through G i x) s (fun p => many G h p i x)).trans
  apply card_le_card_of_injOn (fun a => swing a.1 i a.2)
  · rintro ⟨p,k⟩ hp
    obtain ⟨ha,hk⟩ := mem_sigma.mp hp
    obtain ⟨hb,hx⟩ := mem_filter.mp ha
    obtain ⟨hi,ht⟩ := (mem_filter.mp hk).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro z
    change G z (p (Equiv.swap i k z))
    by_cases a : z = i
    · rw [a,Equiv.swap_apply_left];exact hi
    by_cases b : z = k
    · rw [b,Equiv.swap_apply_right,hx];exact ht
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact (mem_filter.mp hb).2 z
  · rintro ⟨p,k⟩ hp ⟨q,l⟩ hq e
    change swing p i k = swing q i l at e
    have a : p i = x := (mem_filter.mp (mem_sigma.mp hp).1).2
    have b : q i = x := (mem_filter.mp (mem_sigma.mp hq).1).2
    have kl : k = l := (swing p i k).injective (by
      calc
        _ = x := by simp [swing,a]
        _ = _ := by rw [e]; simp [swing,b])
    subst l
    have pq := congrArg (fun z => swing z i k) e
    simp only [cancel] at pq
    subst q
    rfl


def forward (p : Equiv.Perm I) (i j k : I) :=
  if i = j then p else swing (swing p i j) j k

def backward (q : Equiv.Perm I) (i j k : I) :=
  if i = j then q else swing (swing q j k) i j

omit [Fintype I] in
lemma left_inv (p : Equiv.Perm I) (i j k : I) :
    backward (forward p i j k) i j k = p := by
  by_cases e : i = j <;> simp [e,forward,backward,cancel]

lemma maps {p : Equiv.Perm I} {i j k x : I} (h : G i x) (hp : p ∈ All G)
    (e : p j = x) (hk : k ∈ (choices G p j (p i)).erase i) :
    forward p i j k ∈ Through G i x := by
  by_cases a : i = j
  · subst j
    simpa only [forward,ite_true] using (show p ∈ Through G i x from mem_filter.mpr ⟨hp,e⟩)
  obtain ⟨b,c⟩ := mem_erase.mp hk
  obtain ⟨u,v⟩ := (mem_filter.mp c).2
  rw [forward,ite_eq_right a]
  have z : (swing (swing p i j) j k) i = x := by
    simp [swing,Equiv.swap_apply_of_ne_of_ne a b.symm,e]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,z⟩
  intro t
  by_cases ti : t = i
  · rw [ti,z];exact h
  change G t (p (Equiv.swap i j (Equiv.swap j k t)))
  by_cases tk : t = k
  · rw [tk,Equiv.swap_apply_right,Equiv.swap_apply_right];exact v
  by_cases tj : t = j
  · have kj : k ≠ j := fun w => tk (tj.trans w.symm)
    rw [tj,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne b kj]
    exact u
  rw [Equiv.swap_apply_of_ne_of_ne tj tk,Equiv.swap_apply_of_ne_of_ne ti tj]
  exact (mem_filter.mp hp).2 _

/-- For the lower estimate a three-cycle suffices. Record the former
preimage of x and the auxiliary row k, making the operation reversible. -/
theorem lower (h : Dense G d) {i x : I} (hx : G i x) :
    (All G).card * (Fintype.card I - (2*d+1)) ≤
      (Through G i x).card * (Fintype.card I * Fintype.card I) := by
  let s := fun p : Equiv.Perm I => (choices G p (p.symm x) (p i)).erase i
  have cnt (p : Equiv.Perm I) : Fintype.card I - (2*d+1) ≤ (s p).card := by
    have hh := many G h p (p.symm x) (p i)
    dsimp [s]
    by_cases e : i ∈ choices G p (p.symm x) (p i)
    · rw [card_erase_of_mem e];omega
    rw [erase_eq_of_notMem e];omega
  apply (count (T:=All G) s cnt).trans
  rw [← card_univ,← card_product,← card_product]
  apply card_le_card_of_injOn (fun a =>
    (forward a.1 i (a.1.symm x) a.2,a.1.symm x,a.2))
  · rintro ⟨p,k⟩ hp
    obtain ⟨b,c⟩ := mem_sigma.mp hp
    exact mem_product.mpr ⟨maps G hx b (p.apply_symm_apply x) c,
      mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  · rintro ⟨p,k⟩ _ ⟨q,l⟩ _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e,j,rfl⟩ := e
    rw [j] at e
    have pq := congrArg (fun w => backward w i (q.symm x) k) e
    simp only [left_inv] at pq
    subst q
    rfl
end RotaSeries.P05.Matching
