module
public import RotaSeries.P10.Quotas

/-! Four-element obstruction in the converse of the removable-basis criterion. -/
@[expose] public section
open Finset
namespace RotaSeries.P10
variable {α : Type*} [DecidableEq α] {F : Finset α → Prop}
variable {A B C X S U V : Finset α}

lemma pair_remove (ha : A ⊆ S) (hf : F A) (hg : F (S \ A)) :
    Removable F 1 S A := by
  exact ⟨ha,hf,S \ A,Subset.refl _,hg,by change ((S \ A) \ (S \ A)) = ∅; simp⟩

lemma pair_complement (hr : Removable F 1 S A) : F (S \ A) := by
  obtain ⟨_,_,D,hD,hf,he⟩ := hr
  change (S \ A) \ D = ∅ at he
  have eq : S \ A = D := Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) hD
  exact eq.symm ▸ hf

lemma insert_pair_card {D W : Finset α} {i j : α} (hi : i ∈ W) (hj : j ∈ W)
    (hne : i ≠ j) (hiD : i ∉ D) (hjD : j ∉ D) :
    (insert i (insert j D) ∩ W).card = (D ∩ W).card + 2 := by
  rw [insert_inter_of_mem hi,insert_inter_of_mem hj,
    card_insert_of_notMem (by simp [hne,hiD]),card_insert_of_notMem (by simp [hjD])]

set_option maxHeartbeats 1400000 in
/-- Two tight constraints force opposite failures for every possible swap.
C and X contain disjoint labels, even when their underlying elements coincide. -/
theorem crossing_obstruction {u v w q : α} (hdis : Disjoint C X)
    (hu : u ∈ U) (hu' : u ∈ V)
    (hv : v ∉ U) (hv' : v ∈ V)
    (hw : w ∈ U) (hw' : w ∉ V)
    (hq : q ∉ U) (hq' : q ∉ V)
    (hC : ∀ e ∈ C, e ≠ u ∧ e ≠ v ∧ e ≠ w ∧ e ≠ q)
    (hX : ∀ e ∈ X, e ≠ u ∧ e ≠ v ∧ e ≠ w ∧ e ≠ q)
    (hU : ∀ T, F T → (T ∩ U).card ≤ (X ∩ U).card + 1)
    (hV : ∀ T, F T → (T ∩ V).card ≤ (C ∩ V).card + 1)
    (hA : F (insert u (insert q C))) (hA' : F (insert v (insert w X)))
    (hB : F (insert v (insert w C))) (hB' : F (insert u (insert q X))) :
    let S := insert u (insert v (insert w (insert q (C ∪ X))))
    Packs F 2 S ∧ ¬ Exchanges (Removable F 1 S) := by
  let A := insert u (insert q C)
  let B := insert v (insert w C)
  intro S
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have huw : u ≠ w := fun h => hw' (h ▸ hu')
  have huq : u ≠ q := fun h => hq (h ▸ hu)
  have hvw : v ≠ w := fun h => hv (h.symm ▸ hw)
  have hvq : v ≠ q := fun h => hq' (h ▸ hv')
  have hwq : w ≠ q := fun h => hq (h ▸ hw)
  have uC : u ∉ C := fun h => (hC _ h).1 rfl
  have vC : v ∉ C := fun h => (hC _ h).2.1 rfl
  have wC : w ∉ C := fun h => (hC _ h).2.2.1 rfl
  have qC : q ∉ C := fun h => (hC _ h).2.2.2 rfl
  have uX : u ∉ X := fun h => (hX _ h).1 rfl
  have wX : w ∉ X := fun h => (hX _ h).2.2.1 rfl
  have comp : ∀ {i j k l : α}, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ X → j ∉ X → k ∉ C → l ∉ C →
      S = insert i (insert j (insert k (insert l (C ∪ X)))) →
      S \ insert i (insert j C) = insert k (insert l X) := by
    intro i j k l hik hil hjk hjl ix jx kc lc eq
    rw [eq];ext a
    by_cases ai : a = i
    · subst a; simp [hik,hil,ix]
    by_cases aj : a = j
    · subst a; simp [hjk,hjl,jx]
    by_cases ak : a = k
    · subst a; simp [Ne.symm hik,Ne.symm hjk,kc]
    by_cases al : a = l
    · subst a; simp [Ne.symm hil,Ne.symm hjl,lc]
    simp only [mem_sdiff,mem_insert,mem_union,ai,aj,ak,al,false_or]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,disjoint_left.mp hdis.symm h⟩⟩
  have ha : Removable F 1 S A := by
    apply pair_remove _ hA
    · rw [comp huv huw hvq.symm hwq.symm uX (fun h => (hX _ h).2.2.2 rfl) vC wC
        (by ext a; simp only [S,mem_insert];tauto)]
      exact hA'
    · intro e he; simp only [S,mem_insert,mem_union];simp only [mem_insert] at he;tauto
  have hb : Removable F 1 S B := by
    apply pair_remove _ hB
    · rw [comp huv.symm hvq huw.symm hwq (fun h => (hX _ h).2.1 rfl) wX uC qC
        (by ext a; simp only [S,mem_insert];tauto)]
      exact hB'
    · intro e he; simp only [S,mem_insert,mem_union];simp only [mem_insert] at he;tauto
  refine ⟨⟨A,ha⟩,?_⟩
  intro ex
  obtain ⟨e,he,heB,hr⟩ := ex B A hb ha w (by simp [B]) (by simp [A,huw.symm,hwq,wC])
  have er : B.erase w = insert v C := by
    ext a;by_cases h : a = w
    · subst a;simp [hvw.symm,wC]
    · simp [B,h]
  rw [er] at hr
  simp only [A,mem_insert] at he
  rcases he with rfl | rfl | he
  · have bad := hV _ hr.2.1
    rw [insert_pair_card hu' hv' huv uC vC] at bad
    omega
  · have bad := hU _ (pair_complement hr)
    rw [comp huq.symm hwq.symm huv.symm hvw
      (fun h => (hX _ h).2.2.2 rfl) (fun h => (hX _ h).2.1 rfl) uC wC
      (by ext a;simp only [S,mem_insert];tauto),
      insert_pair_card hu hw huw uX wX] at bad
    omega
  · exact heB (by simp [B,he])

end RotaSeries.P10

