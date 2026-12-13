module

public import RotaSeries.P08.FrozenColumns

/-!
A non-rainbow partition of all remaining labels. We count occurrences in
each tree, including the two defective colours, on the padded vertex set.
-/

@[expose] public section

namespace RotaSeries.P08.Columns.Padded

open Finset
open scoped Classical

variable {C : Type} [Fintype C]

abbrev Edge (C : Type) := Head C × Head C

def LabelTree (σ : Equiv.Perm (Pos C)) (L : Finset (Edge C)) :=
  L.card = Fintype.card (Head C) ∧
  ∀ b : Option (Head C) → Bool, b none = false →
    (∀ z ∈ L, b (some z.2) = b (tail σ z.1 z.2)) → ∀ x, b (some x) = false

noncomputable def multiplicity (L : Finset (Edge C)) (a : Head C) :=
  (L.filter fun z => z.1 = a).card

/-- Each remaining label occurs in exactly one of the two trees. There
are two designated colours, one doubled in each tree. -/
def NearPartition (σ : Equiv.Perm (Pos C)) (g : Fixed C → Equiv.Perm (Head C))
    (L : Bool → Finset (Edge C)) :=
  (∀ s, LabelTree σ (L s)) ∧ Disjoint (L false) (L true) ∧
  (∀ a x, ((a,x) ∈ L false ∨ (a,x) ∈ L true) ↔ ∀ j, g j a ≠ x) ∧
  ∃ a b, a ≠ b ∧
    multiplicity (L false) a = 2 ∧ multiplicity (L true) a = 0 ∧
    multiplicity (L false) b = 0 ∧ multiplicity (L true) b = 2 ∧
    ∀ c, c ≠ a → c ≠ b → ∀ s, multiplicity (L s) c = 1

def residual (σ : Equiv.Perm (Pos C)) (p : Head C × Bool) : Edge C :=
  (p.1,leg σ p.1 p.2)

noncomputable def painted (σ : Equiv.Perm (Pos C)) (d : Sides C) (s : Bool) : Finset (Edge C) :=
  (univ.filter fun p : Head C × Bool => d p.1 p.2 = s).image (residual σ)

variable {σ : Equiv.Perm (Pos C)} {g : Fixed C → Equiv.Perm (Head C)} {d : Sides C}

omit [Fintype C] in
theorem residual_injective (hs : ∀ i, σ i ≠ i) : Function.Injective (residual σ) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ h
  obtain rfl : a = b := congrArg Prod.fst h
  exact Prod.ext rfl (leg_injective hs a (congrArg Prod.snd h))

theorem mem_painted {a x : Head C} {s : Bool} :
    (a,x) ∈ painted σ d s ↔ ∃ k, d a k = s ∧ leg σ a k = x := by
  constructor
  · intro h
    obtain ⟨⟨a',k⟩,hh,e⟩ := mem_image.mp h
    obtain rfl : a' = a := congrArg Prod.fst e
    exact ⟨k,(mem_filter.mp hh).2,congrArg Prod.snd e⟩
  · rintro ⟨k,hk,rfl⟩
    exact mem_image.mpr ⟨(a,k),mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩

theorem painted_mult (hs : ∀ i, σ i ≠ i) (d : Sides C) (s : Bool) (a : Head C) :
    multiplicity (painted σ d s) a =
      (if d a true = s then 1 else 0) + (if d a false = s then 1 else 0) := by
  unfold multiplicity painted
  rw [filter_image,card_image_of_injective _ (residual_injective hs),filter_filter,
    card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  simp only [residual,Fintype.sum_bool]
  rw [sum_add_distrib]
  congr 1
  all_goals
    rw [sum_eq_single a]
    · simp
    · intro x _ hx
      simp [hx]
    · simp

theorem painted_mult_regular (hs : ∀ i, σ i ≠ i) (a : Head C) (s : Bool)
    (h : d a false ≠ d a true) : multiplicity (painted σ d s) a = 1 := by
  rw [painted_mult hs]
  have ht : ∀ a b c : Bool, a ≠ b →
      (if b = c then 1 else 0) + (if a = c then 1 else 0) = 1 := by decide
  exact ht _ _ _ h

theorem painted_card (hs : ∀ i, σ i ≠ i) (hd : Defects d) (s : Bool) :
    (painted σ d s).card = Fintype.card (Head C) := by
  obtain ⟨a,b,hne,ha,hb,hab,hreg⟩ := hd
  let m := multiplicity (painted σ d s)
  have he : m b + m a = 2 := by
    have ht : ∀ x y c : Bool, x ≠ y →
        ((if y = c then 1 else 0) + (if y = c then 1 else 0)) +
        ((if x = c then 1 else 0) + (if x = c then 1 else 0)) = 2 := by decide
    unfold m
    rw [painted_mult hs,painted_mult hs,← ha,← hb]
    exact ht _ _ _ hab
  have hc : (painted σ d s).card = ∑ x, m x :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
  let R := (univ : Finset (Head C)).erase a
  have hbr : b ∈ R := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hr : (∑ x ∈ R.erase b, m x) = (R.erase b).card := by
    rw [card_eq_sum_ones]
    apply sum_congr rfl
    intro x hx
    exact painted_mult_regular hs x s
      (hreg x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1)
  rw [hc,← sum_erase_add _ m (mem_univ a),← sum_erase_add _ m hbr,hr]
  have h₁ : R.card + 1 = Fintype.card (Head C) := card_erase_add_one (mem_univ a)
  have h₂ := card_erase_add_one hbr
  omega

theorem painted_tree (hs : ∀ i, σ i ≠ i) (hd : Defects d) {s : Bool}
    (hc : Connected σ d s) : LabelTree σ (painted σ d s) := by
  refine ⟨painted_card hs hd s,?_⟩
  intro b h0 he
  exact hc b h0 (fun a k h => he (a,leg σ a k) (mem_painted.mpr ⟨k,h,rfl⟩))

theorem near_partition (hs : ∀ i, σ i ≠ i) (hg : Stars σ g)
    (hd : Defects d) (ht : ∀ s, Connected σ d s) : NearPartition σ g (painted σ d) := by
  refine ⟨fun s => painted_tree hs hd (ht s),?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro ⟨a,x⟩ hu hv
    obtain ⟨k,hk,hx⟩ := mem_painted.mp hu
    obtain ⟨l,hl,hy⟩ := mem_painted.mp hv
    obtain rfl := leg_injective hs a (hx.trans hy.symm)
    exact Bool.false_ne_true (hk.symm.trans hl)
  · intro a x
    constructor
    · rintro (h|h) j <;> obtain ⟨k,_,rfl⟩ := mem_painted.mp h <;> exact hg.unused _ _ _
    · intro h
      have he : x = a ∨ x = mate σ a := by
        by_cases h₁ : x = a
        · exact Or.inl h₁
        right
        by_contra h₂
        obtain ⟨j,hj⟩ := ((hg a).2 x).mp ⟨h₁,h₂⟩
        exact h j hj
      obtain ⟨k,rfl⟩ : ∃ k, leg σ a k = x :=
        he.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
      cases hk : d a k
      · exact Or.inl (mem_painted.mpr ⟨k,hk,rfl⟩)
      · exact Or.inr (mem_painted.mpr ⟨k,hk,rfl⟩)
  · obtain ⟨a,b,hne,ha,hb,hab,hreg⟩ := hd
    have reg := fun c hc hd s => painted_mult_regular hs c s (hreg c hc hd)
    cases ea : d a false <;> cases eb : d b false
    · exact (hab (ea.trans eb.symm)).elim
    · refine ⟨a,b,hne,?_,?_,?_,?_,reg⟩
      all_goals simp [painted_mult hs,← ha,← hb,ea,eb]
    · refine ⟨b,a,hne.symm,?_,?_,?_,?_,fun c hc hd => reg c hd hc⟩
      all_goals simp [painted_mult hs,← ha,← hb,ea,eb]
    · exact (hab (ea.trans eb.symm)).elim

end RotaSeries.P08.Columns.Padded
