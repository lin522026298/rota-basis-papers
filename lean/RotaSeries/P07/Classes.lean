module
public import RotaSeries.P07.Tails

/-! A bounded number of large classes for the distribution of bases.
Seed every class with L vertices, then extend the partial colouring greedily. -/
@[expose] public section
namespace RotaSeries.P07.Rounding
open Finset RotaSeries.P02 RotaSeries.Common RotaSeries.Common.FinMatroid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {β : Type*} [DecidableEq β] {d L : ℕ}

def Proper (N : β → Finset β) (S : Finset β) (g : β → Fin d) :=
  ∀ i ∈ S, ∀ j ∈ S, j ∈ N i → g i ≠ g j

def part (S : Finset β) (g : β → Fin d) (a : Fin d) := S.filter fun i => g i = a

variable {N : β → Finset β} {D S : Finset β} {g : β → Fin d}

structure Bounded (D : Finset β) (N : β → Finset β) (d : ℕ) : Prop where
  ne : ∀ i ∈ D, i ∉ N i
  symm : ∀ i ∈ D, ∀ j ∈ D, j ∈ N i → i ∈ N j
  size : ∀ i ∈ D, (N i).card < d

lemma recolour (h : Bounded D N d) (hs : S ⊆ D) (hg : Proper N S g)
    {i : β} (hi : i ∈ D) (hn : i ∉ S) {a : Fin d}
    (ha : ∀ j ∈ S, j ∈ N i → g j ≠ a) :
    Proper N (insert i S) (Function.update g i a) := by
  intro u hu v hv he
  rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
  · exact (h.ne _ hi he).elim
  · have hne : v ≠ u := by grind
    simpa [Function.update,hne] using (ha v hv he).symm
  · have hne : u ≠ v := by grind
    have huS : u ∈ S := by grind
    simpa [Function.update,hne] using ha u huS (h.symm _ (hs huS) _ hi he)
  · have hne : u ≠ i := by grind
    have hne' : v ≠ i := by grind
    simpa [Function.update,hne,hne'] using hg u hu v hv he

lemma seed (h : Bounded D N d) (hd : 0 < d) (hl : 2*d*L ≤ D.card)
    (T : Finset (Fin d × Fin L)) :
    ∃ S ⊆ D, ∃ g : β → Fin d, Proper N S g ∧ S.card = T.card ∧
      ∀ a, (part S g a).card = (T.filter fun r => r.1 = a).card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,fun _ => ⟨0,hd⟩,by simp [Proper],by simp,by simp [part]⟩
  | @insert r T hr ih =>
    obtain ⟨S,hs,g,hg,hc,hp⟩ := ih
    have hT : T.card < d*L := by
      have ht := card_le_univ (insert r T)
      rw [card_insert_of_notMem hr,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at ht
      omega
    let B := part S g r.1
    have hb : B.card ≤ L := by
      rw [show B = part S g r.1 from rfl, hp]
      have hsub : T.filter (fun t => t.1 = r.1) ⊆ ({r.1} : Finset (Fin d)) ×ˢ (univ : Finset (Fin L)) :=
        fun i hi => mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2,mem_univ _⟩
      simpa using card_le_card hsub
    have hb' : (B.biUnion N).card ≤ d*L := by
      apply (card_biUnion_le).trans
      apply (sum_le_sum (g:=fun _ => d) (fun j hj =>
        (h.size j (hs (mem_filter.mp hj).1)).le)).trans
      simpa [B,part,mul_comm] using Nat.mul_le_mul_left d hb
    have hlt : (S ∪ B.biUnion N).card < D.card := by
      have := card_union_le S (B.biUnion N)
      rw [mul_assoc 2 d L] at hl
      omega
    obtain ⟨i,hi,hfree⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hn : i ∉ S := fun hm => hfree (mem_union_left _ hm)
    have ha : ∀ j ∈ S, j ∈ N i → g j ≠ r.1 := by
      intro j hj he heq
      exact hfree (mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_filter.mpr ⟨hj,heq⟩,h.symm _ hi _ (hs hj) he⟩))
    refine ⟨insert i S,insert_subset hi hs,Function.update g i r.1,
      recolour h hs hg hi hn ha,by simp [hn,hr,hc],?_⟩
    intro a
    have he : S.filter (fun j => Function.update g i r.1 j = a) = part S g a := by
      refine filter_congr fun j hj => ?_
      simp [Function.update,show j ≠ i by grind]
    have hni : i ∉ part S g a := fun hi => hn (mem_filter.mp hi).1
    have hnr : r ∉ T.filter (fun j => j.1 = a) := fun h' => hr (mem_filter.mp h').1
    unfold part
    rw [filter_insert,filter_insert,he]
    by_cases h' : r.1 = a <;> simp [h',hni,hnr,hp]

lemma extend_colour (h : Bounded D N d) (hs : S ⊆ D) (hg : Proper N S g)
    (hp : ∀ a, L ≤ (part S g a).card) :
    ∃ f : β → Fin d, Proper N D f ∧ ∀ a, L ≤ (part D f a).card := by
  induction hk : (D \ S).card using Nat.strong_induction_on generalizing S g with
  | ind k ih =>
    by_cases ht : D ⊆ S
    · have he := Subset.antisymm hs ht
      subst S
      exact ⟨g,hg,hp⟩
    obtain ⟨i,hi,hn⟩ := not_subset.mp ht
    have hlt : ((N i).image g).card < (univ : Finset (Fin d)).card := by
      rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt (h.size i hi)
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hg' := recolour h hs hg hi hn (a:=a)
      (fun j _ hj he => ha (mem_image.mpr ⟨j,hj,he⟩))
    have he : D \ insert i S = (D \ S).erase i := by ext; simp; grind
    have hlt' : (D \ insert i S).card < k := by
      rw [he,← hk]
      exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hi,hn⟩)
    refine ih _ hlt' (insert_subset hi hs) hg' (fun b => (hp b).trans (card_le_card ?_)) rfl
    intro j hj
    obtain ⟨hm,heq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_insert_of_mem hm,by simp [Function.update,show j ≠ i by grind,heq]⟩

theorem large_classes (h : Bounded D N d) (hd : 0 < d) (hl : 2*d*L ≤ D.card) :
    ∃ f : β → Fin d, Proper N D f ∧ ∀ a, L ≤ (part D f a).card := by
  obtain ⟨S,hs,g,hg,_,hp⟩ := seed h hd hl univ
  refine extend_colour h hs hg (fun a => ?_)
  rw [hp]
  have he : univ.filter (fun r : Fin d × Fin L => r.1 = a) =
      ({a} : Finset (Fin d)) ×ˢ (univ : Finset (Fin L)) := by ext ⟨i,j⟩; simp [eq_comm]
  rw [he]; simp

/-- A single sampler on an arbitrary matroid, a partition fixed before
sampling, uniform lower bounds on every small joint inclusion in a part,
and an exponential tail bound for any nonnegative weighted sum. -/
theorem partitioned_sampler (M : Matroid β) [M.Finite] (D : Finset β)
    (hD : M.E = (D : Set β)) (x : β → ℝ) (hout : ∀ e ∉ D, x e = 0)
    (hx : ∀ A ⊆ D, ∑ e ∈ A, x e ≤ (rk M (A : Set β) : ℝ))
    (ht : ∑ e ∈ D, x e = (rank M : ℝ))
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hl : ∀ i ∈ D, a ≤ x i)
    (hb : 0 < b) (hd : 1/4 < d * b) (hn : 2*d*L ≤ D.card)
    (K : ℕ) (hk : (K:ℝ)^2*b ≤ a^K/2) :
    let F := basisFamily M D
    ∃ (q : Finset β → ℝ) (c : β → Fin d), (∀ A ∈ F, 0 ≤ q A) ∧
      (∑ A ∈ F, q A) = 1 ∧ (∀ i, ∑ A ∈ F, q A * inc A i = x i) ∧
      (∀ j, L ≤ (part D c j).card) ∧
      (∀ j, ∀ S ⊆ part D c j, S.card ≤ K → a^K/2 ≤ Incl F q S) ∧
      ∀ (w : β → ℝ), (∀ i, 0 ≤ w i) → ∀ C : ℝ, (∀ i ∈ D, w i ≤ C) →
        ∀ r : ℝ, 0 ≤ r → r*C ≤ 1 → ∀ u : ℝ,
          (∑ A ∈ F, if u ≤ |deviation D x w A| then q A else 0) ≤
            2 * Real.exp ((r*C)^2 * (rank M : ℝ) - r*u) := by
  intro F
  obtain ⟨hc,q,hq,hnorm,hm,hf⟩ := base_law M D hD x hout hx ht
  have hsize : ∀ A ∈ F, A ⊆ D ∧ (A.card:ℝ) = (rank M:ℝ) := by
    intro A hA
    obtain ⟨h1,h2⟩ := mem_basisFamily.mp hA
    exact ⟨h1,congrArg Nat.cast (card_eq_rank_of_isBase h2)⟩
  let N := fun i => (D.erase i).filter (fun j => b < loss F q x i j)
  have hbound : Bounded D N d := by
    constructor
    · intro i _
      simp [N]
    · intro i hi j hj he
      obtain ⟨hji,hb'⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hji).1.symm,hi⟩,?_⟩
      simpa only [loss,mul_comm (x i) (x j),mul_comm (inc _ i) (inc _ j)] using hb'
    · intro i hi
      have hle := few_bad D _ hsize ht hm hf hi b
      have hlt : ((N i).card:ℝ) < d := lt_of_mul_lt_mul_right (hle.trans_lt hd) hb.le
      exact_mod_cast hlt
  have hd' : 0 < d := by
    by_contra! h
    simp [show d = 0 by omega] at hd
    norm_num at hd
  obtain ⟨c,hard,hcard⟩ := large_classes hbound hd' hn
  refine ⟨q,c,hq,hnorm,hm,hcard,?_,?_⟩
  · intro j S hs hK
    have hsub : S ⊆ D := hs.trans (filter_subset _ _)
    have hlo := local_lower hf S ha.le (fun i hi => hl i (hsub hi)) (b:=b)
    have hu : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → loss F q x i k ≤ b := by
      intro i hi k hkk hne
      by_contra! bad
      have nh : k ∈ N i := mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm,hsub hkk⟩,bad⟩
      exact hard i (hsub hi) k (hsub hkk) nh
        ((mem_filter.mp (hs hi)).2.trans (mem_filter.mp (hs hkk)).2.symm)
    have hcard' : S.offDiag.card ≤ K^2 := by
      rw [offDiag_card,pow_two]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hK hK)
    have hreal : (S.offDiag.card:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hcard'
    have hpow : a^K ≤ a^S.card := pow_le_pow_of_le_one ha.le ha1 hK
    exact le_trans (by linarith only [hpow,hk,mul_le_mul_of_nonneg_right hreal hb.le]) (hlo hu)
  · intro w hw C hC r hr hsmall u
    have h := tails hf hc hq D w hw hC hr hsmall u
    rwa [ht] at h

end
end RotaSeries.P07.Rounding
