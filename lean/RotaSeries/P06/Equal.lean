module
public import RotaSeries.P06.Gains

/-! # Equal multiplicities, with a common correction term. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α : Type*} [DecidableEq α] {P Q X : Finset α}
  {M : Matroid α} [M.Finite] {m l : ℕ}

/-- Partition Q into three equal sets. -/
lemma three_sets (h : Q.card = 3*m) :
    ∃ V : Fin 3 → Finset α, (∀ i, V i ⊆ Q) ∧
      (∀ i, (V i).card=m) ∧ (∀ x ∈ Q, mult V x=1) := by
  classical
  obtain ⟨_,V,_,hs,_,hc,_,hm⟩ := nested_profiles Q (d := 3) (by decide)
    (a := m) (b := m) le_rfl (by omega) (fun _ => 1) (fun _ => 1)
    (fun _ _ => le_rfl) (fun _ _ => by decide)
    (by simp [h,mul_comm]) (by simp [h,mul_comm])
  exact ⟨V,hs,hc,hm⟩

private lemma rot_sum (f : Fin 3 → ℕ) :
    (∑ i, f (i+1)) = ∑ i, f i ∧ (∑ i, f (i+2)) = ∑ i, f i := by
  constructor
  · exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) f
  · exact Equiv.sum_comp (Equiv.addRight (2 : Fin 3)) f

private lemma rot_count (A : Fin 3 → Finset α) (x : α) :
    mult (fun i => A (i+1)) x = mult A x ∧
    mult (fun i => A (i+2)) x = mult A x :=
  rot_sum fun i => if x ∈ A i then 1 else 0

private lemma rotate_complement {A : Fin 3 → Finset α} (hs : ∀ i, A i ⊆ Q)
    (hm : ∀ x ∈ Q, mult A x = 1) (i : Fin 3) :
    A (i+1) ∪ A (i+2) = Q \ A i := by
  ext x
  by_cases hx : x ∈ Q
  · have h := hm x hx
    have hh := (Equiv.sum_comp (Equiv.addLeft i)
      (fun j => if x ∈ A j then 1 else 0)).trans h
    change (∑ j : Fin 3, if x ∈ A (i+j) then 1 else 0) = 1 at hh
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      Fin.succ_zero_eq_one] at hh
    change (if x ∈ A i then 1 else 0) +
      ((if x ∈ A (i+1) then 1 else 0) + (if x ∈ A (i+2) then 1 else 0)) = 1 at hh
    simp only [Finset.mem_union, Finset.mem_sdiff, hx, true_and]
    split_ifs at hh <;> first | omega | tauto
  · have no : ∀ i, x ∉ A i := fun j h => hx (hs j h)
    simp [hx,no]

private lemma complement_count {A : Fin 3 → Finset α} {x : α} (hx : x ∈ Q) :
    mult (fun i => Q \ A i) x + mult A x = 3 := by
  unfold mult
  rw [← Finset.sum_add_distrib]
  trans ∑ _i : Fin 3, 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x ∈ A i <;> simp [hi,hx]
  · simp

private lemma repeated_count (A B C : Fin 3 → Finset α) (x : α) (l : ℕ) :
    mult (Sum.elim A (fun t : Fin l × (Fin 3 ⊕ Fin 3) => Sum.elim B C t.2)) x =
      mult A x + l*(mult B x + mult C x) := by
  rw [mult_sum, ← mult_sum B C]
  unfold mult
  rw [Fintype.sum_prod_type]
  change mult A x + (∑ _ : Fin l, mult (Sum.elim B C) x) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin, smul_eq_mul]
  rfl

/-- Combine a triple and l pairs of triples, recording the cancellation
of projected rank errors without negative natural numbers. -/
private lemma offset_rank (A B C D : Fin 3 → ℕ) (q : ℕ)
    (hl : 1 ≤ l) (hs : q ≤ ∑ i, D i)
    (ha : ∀ i, q ≤ A i + D (i+2))
    (hb : ∀ i, q + D i ≤ B i + C i) :
    (1+2*l + (1+2*l))*q ≤ (∑ i, A i) + l*((∑ i, B i) + (∑ i, C i)) := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha j)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [Finset.sum_add_distrib, (rot_sum D).2,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at h1
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_left l h2
  have h4 := Nat.mul_le_mul_left (l-1) hs
  rw [mul_add] at h3
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at h4
  have hll : (∑ i, D i) ≤ l*(∑ i, D i) := by simpa using Nat.mul_le_mul_right (∑ i, D i) hl
  have h5 : (1+2*l + (1+2*l))*q = 2*q + 4*(l*q) := by ring
  rw [h5]
  have h6 : l * (3 * q) = 3 * (l*q) := by ring
  omega


theorem equal_odd (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hX : M.IsBase (X : Set α))
    (hpq : Disjoint P Q) (hxp : Disjoint X P) (hxq : Disjoint X Q)
    (hn : rank M = 3*m) (hm : m = 1+2*l) (hl : 1 ≤ l) :
    Packed M P Q X m m m := by
  classical
  have cp := (card_eq_rank_of_isBase hP).trans hn
  have cq := (card_eq_rank_of_isBase hQ).trans hn
  obtain ⟨V,hv,cv,mv⟩ := three_sets cq
  let W := fun i => Q \ V i
  have hw (i) : W i ⊆ Q := Finset.sdiff_subset
  have cw (i) : (W i).card = 2*m := by
    unfold W; rw [Finset.card_sdiff_of_subset (hv i),cv,cq];omega
  have mw (x) (hx : x ∈ Q) : mult W x = 2 := by
    have h := complement_count (A := V) hx
    rw [mv x hx] at h
    exact Nat.add_right_cancel (show mult W x + 1 = 2+1 from h)
  obtain ⟨A,ha,ma,ba⟩ := cover_complete_any hQ hP hpq.symm hw
    (s := 2) (c := 1) (by simp) mw
  obtain ⟨H,hh,mh,bh⟩ := cover_complete_any hQ hP hpq.symm hv
    (s := 1) (c := 2) (by simp) mv
  let U := fun i => P \ H i
  have hu (i) : U i ⊆ P := Finset.sdiff_subset
  have cu (i) : (U i).card=m := by
    have he := card_add ((hpq.mono_left (hh i)).mono_right (hv i)) (bh i)
    rw [cv,hn] at he
    unfold U; rw [Finset.card_sdiff_of_subset (hh i),cp];omega
  have ca (i) : (A i).card=m := by
    have he := card_add ((hpq.mono_left (ha i)).mono_right (hw i)) (ba i)
    rw [cw,hn] at he;omega
  have mu (x) (hx : x ∈ P) : mult U x=1 := by
    have h := complement_count (A := H) hx
    rw [mh x hx] at h
    exact Nat.add_right_cancel (show mult U x + 2 = 1+2 from h)
  let F := Sum.elim A (fun t : Fin l × (Fin 3 ⊕ Fin 3) =>
      Sum.elim (fun i => U (i+1)) (fun i => U (i+2)) t.2)
  let G := Sum.elim (fun i => V (i+1)) (fun t : Fin l × (Fin 3 ⊕ Fin 3) =>
      Sum.elim V V t.2)
  have hf : Block P m F := by
    constructor
    · rintro (i|⟨_,i|i⟩)
      · exact ha _
      · exact hu _
      · exact hu _
    · rintro (i|⟨_,i|i⟩)
      · exact ca _
      · exact cu _
      · exact cu _
    · intro x hx
      dsimp only [F]
      rw [repeated_count, (rot_count U x).1,(rot_count U x).2,ma x hx,mu x hx]
      omega
  have hg : Block Q m G := by
    constructor
    · rintro (i|⟨_,i|i⟩) <;> exact hv _
    · rintro (i|⟨_,i|i⟩) <;> exact cv _
    · intro x hx
      dsimp only [G]
      rw [repeated_count,(rot_count V x).1,mv x hx]
      omega
  refine assemble hP hQ hX hpq hxp hxq (by omega)
    (by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega) hf hg ?_
  intro T ht
  let q := rank M - rk M (T : Set α)
  let fA := fun i => gain M T (A i ∪ V (i+1))
  let fB := fun i => gain M T (U (i+1) ∪ V i)
  let fC := fun i => gain M T (U (i+2) ∪ V i)
  let fD := fun i => gain M T (V i)
  have hq : q ≤ ∑ i, fD i := by
    have h := cover_with_bonus (S := ∅) (s := 1) hQ (Finset.empty_subset Q)
      (hxq.symm.mono_right ht) hv (fun x hx => by simp [mv x hx])
    rw [one_mul] at h
    exact (Nat.le_add_right _ _).trans h
  have ha' (i) : q ≤ fA i + fD (i+2) := by
    apply gain_single
    rw [Finset.union_assoc, rotate_complement hv mv]
    exact ba i
  have hb' (i) : q + fD i ≤ fB i + fC i := by
    refine gain_pair _ ?_ Finset.subset_union_right Finset.subset_union_right
    have eq : U (i+1) ∪ V i ∪ (U (i+2) ∪ V i) = H i ∪ V i := by
      have e : U (i+1) ∪ U (i+2) = H i := by
        rw [rotate_complement hu mu]
        exact Finset.sdiff_sdiff_eq_self (hh i)
      ext a
      have he : a ∈ U (i+1) ∪ U (i+2) ↔ a ∈ H i := by rw [e]
      simp only [Finset.mem_union] at he ⊢
      tauto
    rw [eq];exact bh i
  have hp := offset_rank fA fB fC fD q hl hq ha' hb'
  rw [← hm] at hp
  rw [Fintype.sum_sum_type]
  conv => rhs; rhs; rw [Fintype.sum_prod_type]
  simp only [F,G,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  conv => rhs; rhs; rhs; rw [Fintype.sum_sum_type]
  exact hp

end RotaSeries.P06
