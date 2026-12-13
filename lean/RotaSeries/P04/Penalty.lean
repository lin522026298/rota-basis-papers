module
public import RotaSeries.P04.Basic

/-! # Effect of a single replacement on the maximum excess -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r : ℕ} {X H K : Finset α} {a b : α}
def sw (X : Finset α) (a b : α) := insert b (X.erase a)

lemma sw_load (H : Finset α) (ha : a ∈ X) (hb : b ∉ X) :
    (sw X a b ∩ H).card + (if a ∈ H then 1 else 0) =
      (X ∩ H).card + (if b ∈ H then 1 else 0) := by
  have e : X.erase a ∩ H = (X ∩ H).erase a := by
    ext z; simp only [mem_inter,mem_erase];tauto
  have g : b ∉ (X ∩ H).erase a := fun h => hb (mem_inter.mp (mem_erase.mp h).2).1
  unfold sw
  by_cases h : b ∈ H
  · rw [insert_inter_of_mem h,e,card_insert_of_notMem g,ite_eq_left h]
    by_cases k : a ∈ H
    · rw [ite_eq_left k,add_right_comm, card_erase_add_one (mem_inter.mpr ⟨ha,k⟩)]
    · rw [ite_eq_right k,erase_eq_of_notMem (by simp [k]),add_zero]
  · rw [insert_inter_of_notMem h,e,ite_eq_right h,add_zero]
    by_cases k : a ∈ H
    · rw [ite_eq_left k,card_erase_add_one (mem_inter.mpr ⟨ha,k⟩)]
    · rw [ite_eq_right k,erase_eq_of_notMem (by simp [k]),add_zero]

lemma sw_restore (ha : a ∈ X) (hb : b ∉ X) : sw (sw X a b) b a = X := by
  ext z
  simp only [sw,mem_insert,mem_erase]
  grind

namespace Cuts
variable {A : Cuts α r}

def debt (A : Cuts α r) (X : Finset α) := A.sets.sup (fun H => (X ∩ H).card - A.cap H)

structure Bad (A : Cuts α r) (X H : Finset α) : Prop where
  mem : H ∈ A.sets
  high : A.cap H < (X ∩ H).card

structure Blocks (A : Cuts α r) (X H : Finset α) (a b : α) : Prop where
  mem : H ∈ A.sets
  high : A.cap H ≤ (X ∩ H).card
  enter : a ∈ H
  leave : b ∉ H

lemma debt_le {d : ℕ} (h : ∀ H ∈ A.sets, (X ∩ H).card ≤ A.cap H + d) : A.debt X ≤ d :=
  Finset.sup_le (fun H hH => Nat.sub_le_iff_le_add'.mpr (h H hH))

lemma load_bound (X : Finset α) (hH : H ∈ A.sets) :
    (X ∩ H).card ≤ A.cap H + A.debt X :=
  Nat.sub_le_iff_le_add'.mp (Finset.le_sup (f := fun K => (X ∩ K).card - A.cap K) hH)

lemma Good.zero (h : A.Good X) : A.debt X = 0 :=
  Nat.eq_zero_of_le_zero (debt_le (fun H hH => by rw [Nat.add_zero];exact h H hH))

lemma good_of_not_bad (h : ¬ ∃ H, A.Bad X H) : A.Good X :=
  fun H hH => le_of_not_gt (fun k => h ⟨H,hH,k⟩)

lemma Bad.slack (h : A.Bad X H) (hx : X.card = r) (hK : K ∈ A.sets) (hne : H ≠ K) :
    (X ∩ K).card < A.cap K :=
  unique_violation hx (A.link H h.mem K hK hne) h.high

lemma Bad.excess (h : A.Bad X H) (hx : X.card = r) :
    (X ∩ H).card = A.cap H + A.debt X := by
  refine le_antisymm (load_bound _ h.mem) ?_
  have hg : A.debt X ≤ (X ∩ H).card - A.cap H := by
    apply debt_le
    intro K hk
    by_cases e : H = K
    · subst K; omega
    have := h.slack hx hk e
    omega
  have := h.high
  omega

lemma Bad.repair (h : A.Bad X H) (hx : X.card = r) (ha : a ∈ X) (hb : b ∉ X)
    (h₁ : a ∈ H) (h₂ : b ∉ H) :
    A.debt (sw X a b) + 1 = A.debt X := by
  have he := h.excess hx
  have hp := h.high
  have hl := sw_load H ha hb
  rw [ite_eq_left h₁,ite_eq_right h₂] at hl
  have hle : A.debt (sw X a b) ≤ A.debt X - 1 := by
    apply debt_le
    intro K hk
    by_cases e : H = K
    · subst K; omega
    have := h.slack hx hk e
    have h' := sw_load K ha hb
    split_ifs at h' <;> omega
  have := load_bound (sw X a b) h.mem
  omega

lemma no_block (ha : a ∈ X) (hb : b ∉ X)
    (h : ¬ ∃ K, A.Blocks X K b a) : A.debt (sw X a b) ≤ A.debt X := by
  apply debt_le
  intro K hk
  have hi := load_bound X hk
  have h' := sw_load K ha hb
  by_cases haK : a ∈ K
  · rw [ite_eq_left haK] at h';split_ifs at h' <;> omega
  by_cases hbK : b ∈ K
  · have := lt_of_not_ge (show ¬ A.cap K ≤ (X ∩ K).card from
      fun h' => h ⟨K,hk,h',hbK,haK⟩)
    rw [ite_eq_left hbK] at h'
    omega
  rw [ite_eq_right hbK] at h'
  omega

lemma Blocks.new_bad (h : A.Blocks X H b a) (ha : a ∈ X) (hb : b ∉ X) :
    A.Bad (sw X a b) H := by
  have he := sw_load H ha hb
  rw [ite_eq_left h.enter,ite_eq_right h.leave] at he
  have := h.high
  exact ⟨h.mem,by omega⟩

lemma sw_size (ha : a ∈ X) (hb : b ∉ X) : (sw X a b).card = X.card := by
  rw [sw,card_insert_of_notMem (by simp [hb]),card_erase_add_one ha]

lemma Blocks.cost (h : A.Blocks X H b a) (hx : X.card = r) (ha : a ∈ X)
    (hb : b ∉ X) : A.debt (sw X a b) ≤ A.debt X + 1 := by
  have he := sw_load H ha hb
  rw [ite_eq_left h.enter,ite_eq_right h.leave] at he
  have := (h.new_bad ha hb).excess ((sw_size ha hb).trans hx)
  have hg := load_bound X h.mem
  omega

end Cuts
end RotaSeries.P04
