module
public import RotaSeries.P04.Near

/-! # Excluding bad layouts at distance two -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

variable {F : Switching α m r}

private lemma opposite {c d : α}
    (hx : X \ Y = {a,c}) (hy : Y \ X = {b,d}) (ha : a ≠ c) (hb : b ≠ d) :
    sw Y b a = sw X c d := by
  ext z
  have ex : z ∈ X ∧ z ∉ Y ↔ z = a ∨ z = c := by
    rw [← mem_sdiff,hx,mem_insert,mem_singleton]
  have ey : z ∈ Y ∧ z ∉ X ↔ z = b ∨ z = d := by
    rw [← mem_sdiff,hy,mem_insert,mem_singleton]
  simp only [sw,mem_insert,mem_erase]
  grind

namespace MinSupport
/-- At distance two the two one-switch choices interchange the resulting
supports. Both would have to make the donor bad and the recipient good. -/
theorem far (l : MinSupport F A C) (hp : PavingCuts A) (hi : A.Bad (C i) H)
    (hij : i ≠ j) (h₂ : 2 ≤ (C j \ H).card) : 3 ≤ (C j \ C i).card := by
  have hx := hi.contained hp (F.size l.ok _)
  have hsub : C j \ H ⊆ C j \ C i := sdiff_subset_sdiff (Subset.refl _) hx
  by_contra! hn
  have hl := card_le_card hsub
  have he := eq_of_subset_of_card_le hsub (by omega)
  have ht : (C j \ C i).card = 2 := by omega
  have hu : (C i \ C j).card = 2 := by
    rw [card_sdiff,inter_comm,F.size l.ok]
    rw [card_sdiff,F.size l.ok] at ht
    exact ht
  obtain ⟨a,c,hac,hX⟩ := card_eq_two.mp hu
  let x : ↥(C i \ C j) := ⟨a,by rw [hX];simp⟩
  let y : ↥(C i \ C j) := ⟨c,by rw [hX];simp⟩
  obtain ⟨e,hs⟩ := F.switch l.ok hij
  have hne : (e x).val ≠ (e y).val := fun h => hac (congrArg Subtype.val
    (e.injective (Subtype.ext h)))
  have hY : C j \ C i = {(e x).val,(e y).val} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp hz with h|h
      · exact h.symm ▸ (e x).property
      · exact (mem_singleton.mp h).symm ▸ (e y).property
    · simp [hne,ht]
  have extH (z) : (e z).val ∉ H :=
    (mem_sdiff.mp (show (e z).val ∈ C j \ H by rw [he]; exact (e z).property)).2
  obtain ⟨D,hd,dk,di,dj⟩ := hs x
  obtain ⟨_,K,_,hk⟩ := l.transfer hij hi x.property (e x).property
    (hx (mem_sdiff.mp x.property).1) (extH x) hd dk di dj
  have h₃ : sw (C j) (e x).val x.val = sw (C i) y.val (e y).val :=
    opposite hX hY hac hne
  rw [dj,h₃] at hk
  have h₄ := hi.repair (F.size l.ok _) (mem_sdiff.mp y.property).1
    (mem_sdiff.mp (e y).property).2 (hx (mem_sdiff.mp y.property).1) (extH y)
  have h₅ := Cuts.load_bound (sw (C i) y.val (e y).val) hk.mem
  have h₆ := hk.high
  have hx' : (C i ∩ H).card = r := by rw [inter_eq_left.mpr hx,F.size l.ok]
  have := hi.excess (F.size l.ok _)
  have := hp H hi.mem
  omega

theorem small_diameter (l : MinSupport F A C) (hp : PavingCuts A) (s : Supply F A)
    (hd : ∀ i j, (C j \ C i).card ≤ 2) : ∀ i, A.Good (C i) := by
  rcases l.near_dichotomy hp s with h | ⟨i,H,hi,_,j,hij,h₂,_⟩
  · exact h
  have := l.far hp hi hij h₂
  have := hd i j
  omega

end MinSupport
end RotaSeries.P04
