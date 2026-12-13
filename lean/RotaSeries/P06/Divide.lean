module
public import RotaSeries.P06.Gains

/-! # Splitting a basis across two contractions. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α : Type*} [DecidableEq α] {P Q X U V : Finset α}
  {M : Matroid α} [M.Finite] {a b c : ℕ}

theorem lemma_divide (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hd : Disjoint Q P) (hd' : Disjoint U V) (h : U ∪ V = Q) :
    ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = P ∧
      (M ／ (V : Set α)).IsBase A ∧ (M ／ (U : Set α)).IsBase B := by
  let D : Fin 2 → Finset α := fun i => if i = 0 then V else U
  have hU : U ⊆ Q := by rw [← h]; exact Finset.subset_union_left
  have hV : V ⊆ Q := by rw [← h]; exact Finset.subset_union_right
  have hds : ∀ j, D j ⊆ Q := fun j => by dsimp [D];split <;> assumption
  have hm : ∀ x ∈ Q, mult D x = 1 := by
    intro x hx
    rw [← h,Finset.mem_union] at hx
    rcases hx with hx|hx
    · unfold mult; rw [Fin.sum_univ_succ]; simp [D,hx,Finset.disjoint_left.mp hd' hx]
    · unfold mult; rw [Fin.sum_univ_succ]; simp [D,hx,Finset.disjoint_left.mp hd'.symm hx]
  obtain ⟨F,hFP,hf,hb⟩ := cover_complete hQ hP hd hds (s := 1) (c := 1) rfl hm
  have count : ∀ x ∈ P, (if x ∈ F 0 then 1 else 0) + (if x ∈ F 1 then 1 else 0) = 1 := by
    intro x hx
    have hh := hf x hx
    unfold mult at hh
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
    simpa using hh
  refine ⟨F 0,F 1,?_,?_,?_,?_⟩
  · refine Finset.disjoint_left.mpr fun {x} h0 h1 => ?_
    have hc := count x (hFP 0 h0)
    simp [h0,h1] at hc
  · refine Finset.Subset.antisymm (Finset.union_subset (hFP _) (hFP _)) (fun x hx => ?_)
    have hc := count x hx
    by_contra h0
    rw [Finset.mem_union,not_or] at h0
    simp [h0.1,h0.2] at hc
  · apply (hQ.indep.subset (Finset.coe_subset.mpr hV)).contract_isBase_iff.mpr
    exact ⟨by simpa [D] using hb 0,
      Finset.disjoint_coe.mpr ((hd.symm.mono_left (hFP _)).mono_right hV)⟩
  · apply (hQ.indep.subset (Finset.coe_subset.mpr hU)).contract_isBase_iff.mpr
    exact ⟨by simpa [D] using hb 1,
      Finset.disjoint_coe.mpr ((hd.symm.mono_left (hFP _)).mono_right hU)⟩

lemma Block.join {ι κ : Type*} [Fintype ι] [Fintype κ] {F : ι → Finset α} {G : κ → Finset α}
    (hf : Block U a F) (hg : Block V a G) (hd : Disjoint U V) (hu : U ∪ V = P) :
    Block P a (Sum.elim F G) := by
  subst P
  constructor
  · rintro (i|j)
    · exact (hf.sub i).trans Finset.subset_union_left
    · exact (hg.sub j).trans Finset.subset_union_right
  · rintro (i|j)
    · exact hf.size _
    · exact hg.size _
  · intro x hx
    rw [mult_sum]
    rcases Finset.mem_union.mp hx with hu|hv
    · have hn : ∀ j, x ∉ G j := fun j g => Finset.disjoint_left.mp hd hu (hg.sub _ g)
      rw [hf.count x hu]; simp [mult,hn]
    · have hn : ∀ i, x ∉ F i := fun i f => Finset.disjoint_left.mp hd (hf.sub _ f) hv
      rw [hg.count x hv]; simp [mult,hn]

lemma Block.pad {ι κ : Type*} [Fintype ι] [Fintype κ] {G : κ → Finset α}
    (hg : Block V c G) (hd : Disjoint U V) (hu : U ∪ V = Q)
    (hi : Fintype.card ι = U.card) (hk : Fintype.card κ = b)
    (hV : V.card = b) (hsize : U.card+c=b) :
    Block Q b (Sum.elim (fun _ : ι => V) (fun j : κ => G j ∪ U)) := by
  subst Q
  constructor
  · rintro (i|j)
    · exact Finset.subset_union_right
    · exact Finset.union_subset ((hg.sub j).trans Finset.subset_union_right) Finset.subset_union_left
  · rintro (i|j)
    · exact hV
    · change (G j ∪ U).card = b
      rw [Finset.card_union_of_disjoint (hd.symm.mono_left (hg.sub j)),hg.size];omega
  · intro x hx
    rw [mult_sum]
    rcases Finset.mem_union.mp hx with h₁|h₂
    · have h₃ := Finset.disjoint_left.mp hd h₁
      simp [mult,h₁,h₃,hk]
    · have h₃ := Finset.disjoint_left.mp hd.symm h₂
      have h₄ := hg.count x h₂
      unfold mult at *
      simp only [Finset.mem_union,h₂,h₃,or_false,ite_true,Finset.sum_const,
        Finset.card_univ, hi,smul_eq_mul,mul_one,h₄]
      exact hsize

end RotaSeries.P06
