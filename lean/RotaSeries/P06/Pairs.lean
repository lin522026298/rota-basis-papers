module
public import RotaSeries.P06.Gains

/-! # Pairing columns for arbitrary rank (paper 06, Section 3). -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06

variable {α : Type*} [DecidableEq α]
  {a b c n L e : ℕ} {M : Matroid α} [M.Finite] {P Q X : Finset α}

private lemma single_split (Q : Finset α) (hQ : Q.card = n) (hn : a+b+c=n) (he : e ≤ 1) :
    ∃ S B V : Finset α, Disjoint S B ∧ B ∪ S = V ∧ V ⊆ Q ∧
      S.card=e*c ∧ B.card=e*b ∧ V.card=e*(n-a) := by
  obtain ⟨V,hV,cv⟩ := Finset.exists_subset_card_eq (s := Q) (n := e*(n-a))
    ((Nat.mul_le_mul_right _ he).trans (by simp [hQ]))
  obtain ⟨S,hS,cs⟩ := Finset.exists_subset_card_eq (s := V) (n := e*c)
    (by rw [cv]; exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨S,V \ S,V,Finset.disjoint_sdiff,Finset.sdiff_union_of_subset hS,hV,cs,?_,cv⟩
  rw [Finset.card_sdiff_of_subset hS,cv,cs,← Nat.mul_sub]
  congr 1;omega

/-- The master paired-column construction. Covers every positive triple
in even rank after naming the largest multiplicity b, and all odd rank
triples with a < c ≤ ⌊n/2⌋. -/
theorem paired_section (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hX : M.IsBase (X : Set α))
    (hpq : Disjoint P Q) (hxp : Disjoint X P) (hxq : Disjoint X Q)
    (hn : rank M = n) (habc : a+b+c=n) (hn' : n=2*L+e)
    (he : e ≤ 1) (hL : 0<L)
    (hac : a ≤ c) (hc : c ≤ L) (hodd : e = 1 → a < c) :
    Packed M P Q X a b c := by
  classical
  have cq := (card_eq_rank_of_isBase hQ).trans hn
  obtain ⟨S,B₀,V₀,hd₀,hu₀,hV₀,cs,cb₀,cv₀⟩ := single_split Q cq habc he
  have hS : S ⊆ V₀ := by rw [← hu₀];exact Finset.subset_union_right
  have hb₀ : B₀ ⊆ V₀ := by rw [← hu₀];exact Finset.subset_union_left
  obtain ⟨I,V,hiv,hvQ,ci,cv,mi,mv⟩ := lemma_profiles Q S V₀ cq hn' he hL hac hc hodd
    hS hV₀ cs cv₀
  let W := Sum.elim V (fun _ : Fin e => V₀)
  have hw (j) : W j ⊆ Q := by
    cases j with
    | inl i => exact hvQ i
    | inr i => exact hV₀
  have mw (x) (hx : x ∈ Q) : mult W x = L+e-a := by
    dsimp only [W]; rw [mult_sum]
    refine Eq.trans ?_ (mv x hx)
    congr 1
    by_cases hmem : x ∈ V₀
    · have hp := Finset.card_pos.mpr ⟨x,hmem⟩
      have he1 : e = 1 := by
        by_contra h
        have hz : e = 0 := by omega
        rw [hz, zero_mul] at cv₀
        omega
      simp [mult,hmem,he1]
    · simp [mult,hmem]
  obtain ⟨H,hHP,mh,bases⟩ := cover_complete_any hQ hP hpq.symm hw (c := a)
    (s := L+e-a) (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega) mw
  let H' := fun j : Fin L => H (.inl j)
  let H₀ := fun j : Fin e => H (.inr j)
  have csH (j : Fin L) : (H' j).card = 2*a := by
    have hg : (H' j).card + (V j).card = rank M :=
      card_add ((hpq.mono_left (hHP (.inl j))).mono_right (hvQ j)) (bases (.inl j))
    rw [cv] at hg;omega
  have csH₀ (j : Fin e) : (H₀ j).card = a := by
    have hg : (H₀ j).card + V₀.card = rank M :=
      card_add ((hpq.mono_left (hHP (.inr j))).mono_right hV₀) (bases (.inr j))
    have h1 : e = 1 := by have := j.isLt;omega
    rw [cv₀,h1,one_mul] at hg; omega
  choose A A' B B' hdA huA ca ca' huB hiB cb cb' using
    fun j => pair_halves (n := n) (c := c) (a := a) (b := b) habc.symm hac
      (by omega) (hiv j) (ci j) (cv j) (csH j)
  let F := Sum.elim A (Sum.elim A' H₀)
  let G := Sum.elim B (Sum.elim B' (fun _ : Fin e => B₀))
  have hF : Block P a F := by
    constructor
    · rintro (j|(j|j))
      · exact (Finset.subset_union_left.trans (Finset.subset_of_eq (huA j))).trans (hHP _)
      · exact (Finset.subset_union_right.trans (Finset.subset_of_eq (huA j))).trans (hHP _)
      · exact hHP _
    · rintro (j|(j|j))
      · exact ca j
      · exact ca' j
      · exact csH₀ j
    · intro x hx
      dsimp only [F]
      rw [mult_sum,mult_sum,← add_assoc,mult_disjoint hdA huA]
      refine Eq.trans ?_ (mh x hx)
      unfold mult
      rw [Fintype.sum_sum_type (f := fun j => if x ∈ H j then 1 else 0)]
  have hG : Block Q b G := by
    constructor
    · rintro (j|(j|j))
      · exact (Finset.subset_union_left.trans (Finset.subset_of_eq (huB j))).trans (hvQ _)
      · exact (Finset.subset_union_right.trans (Finset.subset_of_eq (huB j))).trans (hvQ _)
      · exact hb₀.trans hV₀
    · rintro (j|(j|j))
      · exact cb j
      · exact cb' j
      · change B₀.card = b
        have h1 : e = 1 := by have := j.isLt;omega
        rw [cb₀,h1,one_mul]
    · intro x hx
      dsimp only [G]
      rw [mult_sum,mult_sum,← add_assoc,mult_union_inter huB hiB,mi x hx]
      have m₀ : mult (fun _ : Fin e => B₀) x = (if x ∈ B₀ then 1 else 0) := by
        by_cases hm : x ∈ B₀
        · have hp := Finset.card_pos.mpr ⟨x,hm⟩
          have h1 : e = 1 := by
            by_contra h
            have hz : e = 0 := by omega
            rw [hz,zero_mul] at cb₀
            omega
          simp [mult,hm,h1]
        · simp [mult,hm]
      rw [m₀]
      have hvx := mv x hx
      simp only [← hu₀, Finset.mem_union] at hvx
      by_cases hx₀ : x ∈ B₀
      · have hs₀ : x ∉ S := Finset.disjoint_left.mp hd₀.symm hx₀
        simp [hx₀,hs₀] at hvx ⊢;omega
      · by_cases hxs : x ∈ S <;> simp [hx₀,hxs] at hvx ⊢ <;> omega
  refine assemble hP hQ hX hpq hxp hxq (habc.trans hn.symm)
    (by simp only [Fintype.card_sum,Fintype.card_fin];omega) hF hG ?_
  intro T ht
  let q := rank M - rk M (T : Set α)
  have pair (j) : q + gain M T (I j) ≤
      gain M T (A j ∪ B j) + gain M T (A' j ∪ B' j) := by
    have hh : A j ∪ B j ∪ (A' j ∪ B' j) = H' j ∪ V j := by
      rw [← huA j, ← huB j]; ac_rfl
    apply gain_pair
    · rw [hh];exact bases (.inl j)
    · rw [← hiB j]; exact Finset.inter_subset_left.trans Finset.subset_union_right
    · rw [← hiB j]; exact Finset.inter_subset_right.trans Finset.subset_union_right
  have sing (j : Fin e) : q ≤ gain M T (H₀ j ∪ B₀) + gain M T S := by
    apply gain_single
    rw [Finset.union_assoc,hu₀]
    exact bases (.inr j)
  have count := cover_with_bonus hQ (hS.trans hV₀) (hxq.symm.mono_right ht)
    (fun j => (hiv j).trans (hvQ j)) (s := L-c) (fun x hx => (mi x hx).symm.le)
  change (L-c) * q + _ ≤ _ at count
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair j)
  have hsingle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => sing j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hp hsingle
  have hsmall : e * gain M T S ≤ gain M T S :=
    (Nat.mul_le_mul_right _ he).trans (by simp)
  rw [Fintype.sum_sum_type]
  simp only [F,G,Sum.elim_inl,Sum.elim_inr]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  have hab : a+b = L+(L-c)+e := by omega
  rw [hab,add_mul,add_mul]
  change L*q+(L-c)*q+e*q ≤ _
  omega
end RotaSeries.P06

