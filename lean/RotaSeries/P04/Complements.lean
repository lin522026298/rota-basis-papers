module
public import RotaSeries.P04.Radius

/-! # The same switching argument on complementary supports -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

variable {F : Switching α m r} {B : Fin m → Finset α}

/-- Every legal tuple has the same multiplicities as the prescribed
row sets. This applies to arbitrary overlaps between the rows. -/
structure Balanced (F : Switching α m r) (E : Finset α) (B : Fin m → Finset α) : Prop where
  init : ∃ C, F.legal C
  inB : ∀ i, B i ⊆ E
  inside : ∀ {C}, F.legal C → ∀ i, C i ⊆ E
  count : ∀ {C}, F.legal C → ∀ H, ∑ j, (C j ∩ H).card = ∑ j, (B j ∩ H).card

lemma Balanced.supply (l : Balanced F E B) (h : ∀ i, A.Good (B i)) : Supply F A := by
  intro C hl H hH
  rw [l.count hl H]
  simpa using sum_le_sum (s:=univ) (fun i _ => h i H hH)

private lemma compl_difference (hx : X ⊆ E) : (E \ Y) \ (E \ X) = X \ Y := by
  ext z
  have h : z ∈ X → z ∈ E := fun e => hx e
  simp only [mem_sdiff]
  tauto

private lemma compl_sw (ha : a ∈ E) (_hb : b ∈ E) (hne : a ≠ b) :
    E \ sw X a b = sw (E \ X) b a := by
  ext z
  simp only [sw,mem_sdiff,mem_insert,mem_erase]
  grind

def Switching.dual (F : Switching α m r) (E : Finset α)
    (inner : ∀ {C}, F.legal C → ∀ i, C i ⊆ E) :
    Switching α m (E.card-r) where
  legal Y := ∃ X, F.legal X ∧ Y = fun i => E \ X i
  size := by
    rintro Y ⟨X,hX,rfl⟩ i
    rw [card_sdiff_of_subset (inner hX i),F.size hX]
  switch := by
    rintro Y ⟨X,hX,rfl⟩ i j hij
    obtain ⟨e,he⟩ := F.switch hX hij.symm
    dsimp only
    rw [compl_difference (inner hX j),compl_difference (inner hX i)]
    refine ⟨e,fun x => ?_⟩
    obtain ⟨D,hD,dk,dj,di⟩ := he x
    refine ⟨fun k => E \ D k,⟨D,hD,rfl⟩,fun k ki kj => by dsimp only; rw [dk k kj ki],?_⟩
    have ha := inner hX j (mem_sdiff.mp x.property).1
    have hb := inner hX i (mem_sdiff.mp (e x).property).1
    have hn : x.val ≠ (e x).val := by
      intro h
      have := (mem_sdiff.mp x.property).1
      rw [h] at this
      exact (mem_sdiff.mp (e x).property).2 this
    dsimp only
    rw [di,dj,compl_sw ha hb hn,compl_sw hb ha hn.symm]
    exact ⟨rfl,rfl⟩

private lemma count_complement (X : Fin m → Finset α) (h : ∀ i, X i ⊆ E) (H : Finset α) :
    (∑ i, ((E \ X i) ∩ H).card) + (∑ i, (X i ∩ H).card) = m * (E ∩ H).card := by
  rw [← sum_add_distrib]
  have e (i) : ((E \ X i) ∩ H).card + (X i ∩ H).card = (E ∩ H).card := by
    have hh : (E \ X i) ∩ H = (E ∩ H) \ (X i ∩ H) := by
      ext z;simp only [mem_inter,mem_sdiff];tauto
    rw [hh,card_sdiff_add_card_eq_card (inter_subset_inter (h i) (Subset.refl _))]
  simp [e]

lemma Balanced.dual (l : Balanced F E B) :
    Balanced (F.dual E l.inside) E (fun i => E \ B i) := by
  obtain ⟨X,hX⟩ := l.init
  refine ⟨⟨_,X,hX,rfl⟩,fun _ => sdiff_subset,?_,?_⟩
  · rintro _ ⟨D,hD,rfl⟩ i
    exact sdiff_subset
  · rintro _ ⟨D,hD,rfl⟩ H
    have h₁ := count_complement D (l.inside hD) H
    have h₂ := count_complement B l.inB H
    rw [l.count hD H] at h₁
    exact Nat.add_right_cancel (h₁.trans h₂.symm)
end RotaSeries.P04
