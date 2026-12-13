module
public import RotaSeries.P06.Rows

/-! # Assembling the third group of rows (paper 06). -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
  {a b c k n : ℕ} {M : Matroid α} [M.Finite] {P Q X : Finset α}

/-- A solution in the incidence form from the beginning of Section 2. -/
def Packed (M : Matroid α) (P Q X : Finset α) (a b c : ℕ) : Prop :=
  ∃ F G H : Fin (a+b+c) → Finset α, Block P a F ∧ Block Q b G ∧ Block X c H ∧
    ∀ j, M.IsBase (↑(F j ∪ G j ∪ H j : Finset α) : Set α)

omit [M.Finite] in
theorem packed_of_blocks {F G H : ι → Finset α} (hn : Fintype.card ι = a+b+c)
    (hF : Block P a F) (hG : Block Q b G) (hH : Block X c H)
    (hb : ∀ j, M.IsBase (↑(F j ∪ G j ∪ H j : Finset α) : Set α)) :
    Packed M P Q X a b c := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨F ∘ e,G ∘ e,H ∘ e,hF.reindex e,hG.reindex e,hH.reindex e,fun j => hb _⟩

theorem Packed.restore (h : Packed M P Q X a b c) (hn : a+b+c = rank M)
    (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α)) (hX : M.IsBase (X : Set α)) :
    ∃ (f : Fin a → Fin (a+b+c) → α) (g : Fin b → Fin (a+b+c) → α)
      (u : Fin c → Fin (a+b+c) → α),
      (∀ r, Set.BijOn (f r) Set.univ (P : Set α)) ∧
      (∀ r, Set.BijOn (g r) Set.univ (Q : Set α)) ∧
      (∀ r, Set.BijOn (u r) Set.univ (X : Set α)) ∧
      ∀ j, M.IsBase (Set.range (fun r => f r j) ∪ Set.range (fun r => g r j) ∪
        Set.range (fun r => u r j)) := by
  obtain ⟨F,G,H,hF,hG,hH,hb⟩ := h
  obtain ⟨f,hf,cf⟩ := hF.restore (by rw [card_eq_rank_of_isBase hP, ← hn,Fintype.card_fin])
  obtain ⟨g,hg,cg⟩ := hG.restore (by rw [card_eq_rank_of_isBase hQ, ← hn,Fintype.card_fin])
  obtain ⟨u,hu,cu⟩ := hH.restore (by rw [card_eq_rank_of_isBase hX, ← hn,Fintype.card_fin])
  refine ⟨f,g,u,hf,hg,hu,fun j => ?_⟩
  rw [cf,cg,cu]
  simpa only [Finset.coe_union] using hb j

lemma cover_complete_any {D : ι → Finset α}
    (hQ : M.IsBase (Q : Set α)) (hP : M.IsBase (P : Set α)) (hd : Disjoint Q P)
    (hV : ∀ j, D j ⊆ Q) {s : ℕ} (hs : s+c=Fintype.card ι)
    (hm : ∀ x ∈ Q, mult D x = s) :
    ∃ V : ι → Finset α, (∀ j, V j ⊆ P) ∧
      (∀ x ∈ P, mult V x = c) ∧ (∀ j, M.IsBase (↑(V j ∪ D j : Finset α) : Set α)) := by
  let e := (Fintype.equivFin ι).symm
  have hm' : ∀ x ∈ Q, mult (D ∘ e) x = s := fun x hx =>
    (Equiv.sum_comp e (fun j => if x ∈ D j then 1 else 0)).trans (hm x hx)
  obtain ⟨W,hW,hw,hb⟩ := cover_complete hQ hP hd
    (D := D ∘ e) (fun i => hV (e i)) hs hm'
  refine ⟨W ∘ e.symm,fun i => hW _,fun x hx => ?_,fun j => ?_⟩
  · exact (Equiv.sum_comp e.symm (fun j => if x ∈ W j then 1 else 0)).trans (hw x hx)
  · simpa using hb (e.symm j)

lemma card_add {Y Z : Finset α} (hd : Disjoint Y Z)
    (hb : M.IsBase (↑(Y ∪ Z : Finset α) : Set α)) :
    Y.card + Z.card = rank M := by
  rw [← Finset.card_union_of_disjoint hd]; exact card_eq_rank_of_isBase hb

/-- The projected rank bound alone implies both independence and
extendibility, as the test with T empty forces full rank in every column. -/
theorem assemble {F G : ι → Finset α}
    (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α)) (hX : M.IsBase (X : Set α))
    (hpq : Disjoint P Q) (hxp : Disjoint X P) (hxq : Disjoint X Q)
    (hn : a+b+c = rank M) (hcnt : Fintype.card ι = a+b+c)
    (hF : Block P a F) (hG : Block Q b G)
    (h : ∀ T ⊆ X, (a+b) * (rank M - rk M (T : Set α)) ≤
       ∑ j, gain M T (F j ∪ G j)) :
    Packed M P Q X a b c := by
  let e := (Fintype.equivFinOfCardEq hcnt).symm
  let D := fun j => F (e j) ∪ G (e j)
  have size (j) : (D j).card = a+b := by
    unfold D
    rw [Finset.card_union_of_disjoint
      ((hpq.mono_left (hF.sub _)).mono_right (hG.sub _)),hF.size,hG.size]
  have hD (T : Finset α) (ht : T ⊆ X) :
      (a+b) * (rank M - rk M (T : Set α)) ≤ ∑ j, gain M T (D j) :=
    (h T ht).trans_eq (Equiv.sum_comp e (fun i => gain M T (F i ∪ G i))).symm
  have upper : ∀ j ∈ Finset.univ, rk M (D j : Set α) ≤ a+b :=
    fun j _ => (rk_le_card _).trans_eq (size j)
  have htotal : (∑ j, rk M (D j : Set α)) = ∑ _ : Fin (a+b+c), (a+b) := by
    refine (Finset.sum_le_sum upper).antisymm ?_
    have h0 := hD ∅ (Finset.empty_subset X)
    simp only [gain,Finset.coe_empty,Set.empty_union,rk_empty, Nat.sub_zero] at h0
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    rw [← hn] at h0
    exact h0
  have hi (j) : M.Indep (D j : Set α) := by
    have hsub : (D j : Set α) ⊆ M.E := by
      unfold D
      rw [Finset.coe_union]
      exact Set.union_subset ((Finset.coe_subset.mpr (hF.sub _)).trans hP.subset_ground)
        ((Finset.coe_subset.mpr (hG.sub _)).trans hQ.subset_ground)
    rw [indep_iff_rk_eq_ncard (D j).finite_toSet hsub,Set.ncard_coe_finset,size]
    exact (Finset.sum_eq_sum_iff_of_le upper).mp htotal _ (Finset.mem_univ _)
  have hd (j) : Disjoint X (D j) := Finset.disjoint_union_right.mpr
    ⟨hxp.mono_right (hF.sub _),hxq.mono_right (hG.sub _)⟩
  have hsz : ∑ j, (D j).card = (a+b)*rank M := by
    simp only [size,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rw [← hn,mul_comm]
  obtain ⟨H,hsub,hused,hb⟩ := (complete_iff (c := c) (s := a+b) rfl hX hi hd hsz).mpr hD
  have hh : Block X c H := by
    refine ⟨hsub,fun j => ?_,hused⟩
    have hu := card_add ((hd j).mono_left (hsub j))
      (M := M) (by simpa using hb j)
    rw [size] at hu
    omega
  refine ⟨F ∘ e,G ∘ e,H,hF.reindex e,hG.reindex e,hh,fun j => ?_⟩
  change M.IsBase (↑(D j ∪ H j : Finset α) : Set α)
  rw [Finset.union_comm, Finset.coe_union]
  exact hb j

end RotaSeries.P06
