module
public import RotaSeries.P02.Eliminate
public import RotaSeries.P02.Residual

/-!
# Applying the equal-size theorem to the vacancy graph

The dense graph theorem is used at slack 1/50. In the rectangular
stage we keep three separate degree bounds: a deletion on one side
does not reduce the degrees at the other vertices of that side.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset Tripartite
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
universe u

variable {β : Type u} [DecidableEq β] {M : Matroid β} [M.Finite] {n : ℕ}
    {B A : Fin n → Finset β} {D H : Finset β}

def vacant (B : Fin n → Finset β) (H : Finset β) (σ : β → Equiv.Perm (Fin n)) (i j : Fin n) :=
  j ∉ used B H σ i

def freeLabels (B : Fin n → Finset β) (H : Finset β) (i : Fin n) (e : β) :=
  e ∈ B i \ H

/-- Give a precise numerical form of the input to the external theorem. -/
def EqualDense.{v} (N : ℕ) : Prop :=
  ∀ q : ℕ, N ≤ q → ∀ {α β : Type} {γ : Type v}
      (A : Finset α) (B : Finset β) (C : Finset γ)
      (X : α → β → Prop) (Y : β → γ → Prop) (Z : γ → α → Prop),
    A.card = q → B.card = q → C.card = q →
    ∀ d : ℕ, Regular A B C X Y Z d d d →
    (24/25 + 1/50 : ℝ) * q ≤ (d : ℝ) → Tiled X Y Z

lemma equal_dense_of_BKLOT (H : BKLOT.{0,0,u}) : ∃ N, EqualDense.{u} N :=
  H (1/50) (by norm_num)

/-- Equalize the three sides by deleting the excess over their common
minimum. This specializes the general numerical result to the size
and degree data of the problem. -/
theorem complete_rectangular {N k h : ℕ}
    (external : EqualDense.{u} N) (hn : 1000 ≤ n) (hN : 2*N ≤ n)
    (hk : 1000000*k ≤ 10203*n) (hh : 10000*h ≤ n)
    {C : Finset β} (hc : C.card + h = n + k)
    {X : Fin n → Fin n → Prop} {Y : Fin n → β → Prop} {Z : β → Fin n → Prop}
    (hreg : Regular univ univ C X Y Z (n-h) (n-h) ((99*n+99)/100)) :
    Tiled X Y Z := by
  let q := n + k - max h k
  let d := (98*n+99)/100
  have hq : N ≤ q := by unfold q; omega
  have hrow : (univ : Finset (Fin n)).card = q + (n-q) := by
    rw [card_univ,Fintype.card_fin]
    unfold q
    omega
  have hcol : C.card = q + (C.card-q) := by unfold q; omega
  have hrowd : d + (n-q) + (C.card-q) ≤ n-h := by unfold d q; omega
  have hcold : d + (n-q) + (n-q) ≤ (99*n+99)/100 := by unfold d q; omega
  have hs : 2*(univ : Finset (Fin n)).card ≤ 3*d := by
    rw [card_univ,Fintype.card_fin]
    unfold d
    omega
  have hs' : 2*C.card ≤ 3*d := by unfold d; omega
  obtain ⟨A',B',C',X',Y',Z',hA,hB,hC,hr,ht⟩ :=
    hreg.equalize hrow hrow hcol hrowd (by omega) hcold ⟨hs,hs,hs'⟩
  have hnq : 98*q ≤ 100*d := by unfold d q; omega
  have hnr : (98:ℝ)*q ≤ 100*d := by exact_mod_cast hnq
  exact ht (external q hq A' B' C' X' Y' Z' hA hB hC d hr (by linarith))

lemma residual_graph {σ : β → Equiv.Perm (Fin n)}
    (hB : ∀ i, (B i).card = n ∧ B i ⊆ D)
    (hA : ∀ j, (A j).card = n ∧ A j ⊆ D)
    (hrow : ∀ i, (univ \ used B H σ i).card = (B i \ H).card ∧
          99*n ≤ 100*(B i \ H).card)
    (hcol : ∀ j, (univ.filter (fun i => j ∉ used B H σ i)).card = (A j \ H).card ∧
          99*n ≤ 100*(A j \ H).card)
    (hsym : ∀ e ∈ D \ H, (requests B e).card = (requests A e).card ∧
          99*n ≤ 100*(requests B e).card) :
    Regular univ univ (D \ H) (vacant B H σ) (freeLabels A H)
      (fun e i => freeLabels B H i e) (n-H.card) (n-H.card) ((99*n+99)/100) := by
  have row (U : Finset β) (hs : U ⊆ D) :
      nbrs (D \ H) (fun e => e ∈ U \ H) = U \ H := by
    ext e
    rw [mem_nbrs]
    exact and_iff_right_of_imp (fun h => mem_sdiff.mpr
      ⟨hs (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have deg (U : Finset β) (hc : U.card = n) : n-H.card ≤ (U \ H).card := by
    have h := card_sdiff_add_card_inter U H
    have hle := card_le_card (show U ∩ H ⊆ H from inter_subset_right)
    omega
  have num (U : Fin n → Finset β) (e : β) (he : e ∉ H) :
      nbrs univ (fun i => freeLabels U H i e) = requests U e := by
    ext i
    simp [freeLabels,he]
  refine ⟨fun i j _ => ⟨mem_univ _,mem_univ _⟩,
    fun j e h => ⟨mem_univ _,mem_sdiff.mpr ⟨(hA j).2 (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩⟩,
    fun e i h => ⟨mem_sdiff.mpr ⟨(hB i).2 (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,mem_univ _⟩,
    ?_,?_,?_⟩
  · intro i _
    have he : nbrs univ (vacant B H σ i) = univ \ used B H σ i := by
      ext j
      simp [vacant]
    have hh := row _ (hB i).2
    unfold freeLabels
    rw [he,hh,(hrow i).1]
    exact ⟨rfl,deg _ (hB i).1⟩
  · intro j _
    have he : nbrs univ (fun i => vacant B H σ i j) =
        univ.filter (fun i => j ∉ used B H σ i) := by
      ext i
      simp [vacant]
    unfold freeLabels
    rw [he,row _ (hA j).2,(hcol j).1]
    exact ⟨rfl,deg _ (hA j).1⟩
  · intro e he
    have he' := (mem_sdiff.mp he).2
    rw [num B e he',num A e he']
    exact ⟨(hsym e he).1,by have := (hsym e he).2; omega⟩

end RotaSeries.P02
