module
public import RotaSeries.P06.Divide
public import RotaSeries.P06.Pairs
public import RotaSeries.P06.Equal

/-! # Reducing all multiplicities to rank three. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α : Type*} [DecidableEq α] {P Q X : Finset α}
  {M : Matroid α} [M.Finite] {a b c : ℕ}

omit [M.Finite] in
lemma Packed.swap12 (h : Packed M P Q X a b c) : Packed M Q P X b a c := by
  obtain ⟨F,G,H,hF,hG,hH,hb⟩ := h
  refine packed_of_blocks (by rw [Fintype.card_fin];omega) hG hF hH ?_
  intro j;rw [Finset.union_comm (G j)];exact hb j

omit [M.Finite] in
lemma Packed.swap23 (h : Packed M P Q X a b c) : Packed M P X Q a c b := by
  obtain ⟨F,G,H,hF,hG,hH,hb⟩ := h
  refine packed_of_blocks (by rw [Fintype.card_fin];omega) hF hH hG ?_
  intro j;rw [Finset.union_right_comm];exact hb j

/-- All arrangements for the specified multiplicities, including their rank. -/
def Good (M : Matroid α) (a b c : ℕ) : Prop :=
  a+b+c=rank M → ∀ P Q X : Finset α, M.IsBase (P : Set α) → M.IsBase (Q : Set α) →
    M.IsBase (X : Set α) → Disjoint P Q → Disjoint X P → Disjoint X Q →
    Packed M P Q X a b c

omit [M.Finite] in
lemma Good.swap12 (h : Good M a b c) : Good M b a c := by
  intro hn P Q X hp hq hx hpq hxp hxq
  exact (h (by omega) Q P X hq hp hx hpq.symm hxq hxp).swap12

omit [M.Finite] in
lemma Good.swap23 (h : Good M a b c) : Good M a c b := by
  intro hn P Q X hp hq hx hpq hxp hxq
  exact (h (by omega) P X Q hp hx hq hxp.symm hpq.symm hxq.symm).swap23

theorem good_zero (hn : 0 < a+b) : Good M a b 0 := by
  intro he P Q X hp hq _ hpq _ _
  obtain ⟨F,G,hF,hG,hb⟩ := two_blocks hp hq hpq.symm (n := a+b) (a:=a) (b:=b)
    he.symm hn rfl
  have hH : Block X 0 (fun _ : Fin (a+b) => ∅) :=
    ⟨fun _ => Finset.empty_subset _,fun _ => rfl,fun x _ => by simp [mult]⟩
  exact packed_of_blocks (by simp) hF hG hH (fun j => by simpa using hb j)

/-- The reduction when the two small multiplicities agree. -/
lemma good_dominant (ha : 0 < a) (hdom : 2*a<b)
    (ih : ∀ (N : Matroid α) [N.Finite], rank N = b → Good N a (b-2*a) a) :
    Good M a b a := by
  classical
  intro he P Q X hp hq hx hpq hxp hxq
  have cq := card_eq_rank_of_isBase hq
  obtain ⟨U,hu,cu⟩ := Finset.exists_subset_card_eq (s := Q) (n := 2*a) (by omega)
  let V := Q \ U
  have dv : Disjoint U V := Finset.disjoint_sdiff
  have uv : U ∪ V = Q := Finset.union_sdiff_of_subset hu
  have hv : V ⊆ Q := Finset.sdiff_subset
  have cv : V.card = b := by dsimp [V]; rw [Finset.card_sdiff_of_subset hu];omega
  have ru : rank (M ／ (U : Set α)) = b := by
    have h := rank_contract_add (M := M) (U : Set α)
    rw [rk_eq_card_of_indep (hq.indep.subset (Finset.coe_subset.mpr hu))] at h;omega
  have rv : rank (M ／ (V : Set α)) = 2*a := by
    have h := rank_contract_add (M := M) (V : Set α)
    rw [rk_eq_card_of_indep (hq.indep.subset (Finset.coe_subset.mpr hv))] at h;omega
  have iv := hq.indep.subset (Finset.coe_subset.mpr hv)
  have iu := hq.indep.subset (Finset.coe_subset.mpr hu)
  have vb : (M ／ (U : Set α)).IsBase V := by
    apply iu.contract_isBase_iff.mpr
    refine ⟨?_,Finset.disjoint_coe.mpr dv.symm⟩
    rw [← Finset.coe_union,Finset.union_comm,uv];exact hq
  obtain ⟨P₁,P₂,dp,up,p₁,p₂⟩ := lemma_divide hp hq hpq.symm dv uv
  obtain ⟨X₁,X₂,dx,ux,x₁,x₂⟩ := lemma_divide hx hq hxq.symm dv uv
  have sp₁ : P₁ ⊆ P := by rw [← up]; exact Finset.subset_union_left
  have sp₂ : P₂ ⊆ P := by rw [← up]; exact Finset.subset_union_right
  have sx₁ : X₁ ⊆ X := by rw [← ux]; exact Finset.subset_union_left
  have sx₂ : X₂ ⊆ X := by rw [← ux]; exact Finset.subset_union_right
  obtain ⟨F₁,H₁,hF₁,hH₁,hb₁⟩ := two_blocks p₁ x₁
    ((hxp.mono_left sx₁).mono_right sp₁) rv (by omega) (a := a) (b := a) (by omega)
  obtain ⟨F₂,G₂,H₂,hF₂,hG₂,hH₂,hb₂⟩ := ih _ ru (by omega)
    P₂ V X₂ p₂ vb x₂ ((hpq.mono_left sp₂).mono_right hv)
    ((hxp.mono_left sx₂).mono_right sp₂) ((hxq.mono_left sx₂).mono_right hv)
  have g := Block.pad (ι := Fin (2*a)) hG₂ dv uv
    (by rw [Fintype.card_fin,cu]) (b := b) (by rw [Fintype.card_fin];omega) cv (by omega)
  refine packed_of_blocks (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega)
    (hF₁.join hF₂ dp up) g (hH₁.join hH₂ dx ux) ?_
  rintro (i|j)
  · change M.IsBase (↑(F₁ i ∪ V ∪ H₁ i : Finset α) : Set α)
    rw [Finset.union_right_comm, Finset.coe_union, Finset.coe_union]
    exact (iv.contract_isBase_iff.mp (hb₁ i)).1
  · change M.IsBase (↑(F₂ j ∪ (G₂ j ∪ U) ∪ H₂ j : Finset α) : Set α)
    rw [← Finset.union_assoc, Finset.union_right_comm _ U, Finset.coe_union]
    exact (iu.contract_isBase_iff.mp (hb₂ j)).1

lemma good_range (hle : a ≤ c) (hc : 2*c ≤ a+b+c)
    (hodd : (a+b+c)%2=1 → a<c) (hn : 2 ≤ a+b+c) : Good M a b c := by
  intro he P Q X hp hq hx hpq hxp hxq
  exact paired_section hp hq hx hpq hxp hxq (L := (a+b+c)/2) (e := (a+b+c)%2)
    he.symm rfl (by omega) (by omega) (by omega) hle (by omega) hodd

/-- All ranks follow from the three-row case. The base-case assumption
only concerns rank 3, over the same ambient type and its contraction minors. -/
theorem reduce_to_three
    (base : ∀ (N : Matroid α) [N.Finite], Good N 1 1 1)
    (hn : 0 < a+b+c) : Good M a b c := by
  generalize ht : a+b+c = n at hn
  induction n using Nat.strong_induction_on generalizing M a b c with
  | ind n ih =>
    have sorted : ∀ a b c : ℕ, a+b+c=n → a ≤ b → b ≤ c → Good M a b c := by
      intro i j k hs hij hjk
      by_cases hi : i = 0
      · subst i
        exact (good_zero (M := M) (a := j) (b := k) (by omega)).swap23.swap12
      by_cases he : n%2 = 0
      · exact (good_range (M := M) (a := i) (b := k) (c := j)
          hij (by omega) (by omega) (by omega)).swap23
      by_cases hik : i=k
      · have hji : j = i := by omega
        subst j;subst k
        by_cases h1 : i=1
        · subst i;exact base M
        · intro h P Q X hp hq hx hpq hxp hxq
          exact equal_odd hp hq hx hpq hxp hxq (l := i/2) (by omega) (by omega) (by omega)
      by_cases hk : 2*k≤n
      · exact good_range (by omega) (by omega) (by omega) (by omega)
      by_cases heq : i=j
      · subst j
        refine (good_dominant (M := M) (a := i) (b := k) (by omega) (by omega) ?_).swap23
        intro N _ _
        exact ih k (by omega) (M := N) (by omega) (by omega)
      · exact (good_range (M := M) (a := i) (b := k) (c := j)
          hij (by omega) (by omega) (by omega)).swap23
    rcases le_total a b with hab|hab
    · rcases le_total b c with hbc|hbc
      · exact sorted a b c ht hab hbc
      rcases le_total a c with hac|hac
      · exact (sorted a c b (by omega) hac hbc).swap23
      · exact (sorted c a b (by omega) hac hab).swap12.swap23
    · rcases le_total a c with hac|hac
      · exact (sorted b a c (by omega) hab hac).swap12
      rcases le_total b c with hbc|hbc
      · exact (sorted b c a (by omega) hbc hac).swap23.swap12
      · exact (sorted c b a (by omega) hbc hab).swap12.swap23.swap12
end RotaSeries.P06
