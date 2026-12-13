module
public import RotaSeries.P06.Exchange
public import Mathlib.Data.Fintype.Perm

/-! # The rank-three case. There are only three possible singleton
    obstructions for six matchings. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α : Type*} [DecidableEq α] {P Q X : Finset α} {M : Matroid α} [M.Finite]

lemma singletons (P : Finset α) : Block P 1 (fun i : P => {(i : α)}) := by
  refine ⟨fun i => Finset.singleton_subset_iff.mpr i.property, fun i => rfl, fun x hx => ?_⟩
  unfold mult
  rw [Finset.sum_eq_single_of_mem (⟨x,hx⟩ : P) (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    have h : x ≠ (j : α) := fun h => hj (Subtype.ext h.symm)
    simp [h]

lemma force_mixed (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hX : M.IsBase (X : Set α)) (hpq : Disjoint P Q) (hxp : Disjoint X P)
    (hxq : Disjoint X Q) (h3 : 3 = rank M) (ns : ¬ Packed M P Q X 1 1 1)
    (i j : P) (h : i ≠ j) (d : Q) :
    M.IsBase (↑(({(i : α),(d : α)} ∪ {(j : α)}) : Finset α) : Set α) := by
  have h' : (i : α) ≠ (j : α) := fun e => h (Subtype.ext e)
  obtain ⟨c,hc,ci,cj,e⟩ := third i.property j.property h'
    ((card_eq_rank_of_isBase hP).trans h3.symm)
  have hu : insert (d : α) (P.erase c) = ({(i : α),(d : α)} ∪ {(j : α)} : Finset α) := by
    conv => lhs; arg 2; arg 1; rw [e]
    ext x;simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_erase];grind
  rw [← hu]
  exact (force_exchange hP hQ hX hpq hxp hxq h3 ns hc d.property).1

/-- Arithmetic of a failed matching. At least two of any three nonnegative
gains sum to the residual rank. A pair has rank two before contraction. -/
lemma obstruction_arithmetic {t a b c : ℕ}
    (h : a+b+c < 2 * (3-t))
    (ha : 2 ≤ a+t) (hb : 2 ≤ b+t) (hc : 2 ≤ c+t)
    (hab : 3-t ≤ a+b) (hbc : 3-t ≤ b+c) (hca : 3-t ≤ c+a) :
    t = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by omega

theorem obstruction (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hX : M.IsBase (X : Set α)) (hpq : Disjoint P Q) (hxp : Disjoint X P)
    (hxq : Disjoint X Q) (h3 : 3 = rank M) (ns : ¬ Packed M P Q X 1 1 1)
    (f : P ≃ Q) :
    ∃ x : X, ∀ i : P, gain M {(x : α)} {(i : α),(f i : α)} = 1 ∧
      1 ≤ gain M {(x : α)} {(i : α)} := by
  let V := fun i : P => ({(i : α),(f i : α)} : Finset α)
  have hp : Fintype.card P = 3 := by
    rw [Fintype.card_coe, card_eq_rank_of_isBase hP, ← h3]
  obtain ⟨T,hT,hfail⟩ : ∃ T ⊆ X, (∑ i, gain M T (V i)) < 2 * (3-rk M (T : Set α)) := by
    by_contra! h
    apply ns
    apply assemble hP hQ hX hpq hxp hxq h3 hp (singletons P) ((singletons Q).reindex f)
    intro T hT
    simpa [V, ← h3] using h T hT
  have cp : (Finset.univ : Finset P).card = 3 := by rw [Finset.card_univ,hp]
  have more (i : P) : ∃ j : P, j ≠ i := by
    obtain ⟨j,_,_,h⟩ := skip_two i i cp
    exact ⟨j,h⟩
  have hd (i j : P) (hij : i ≠ j) :
      M.IsBase (↑(V i ∪ {(j : α)} : Finset α) : Set α) :=
    force_mixed hP hQ hX hpq hxp hxq h3 ns i j hij (f i)
  have hl (i : P) : 2 ≤ gain M T (V i) + rk M (T : Set α) := by
    obtain ⟨j,hji⟩ := more i
    have hI : M.Indep (V i : Set α) :=
      (hd i j hji.symm).indep.subset (Finset.coe_subset.mpr Finset.subset_union_left)
    have hne : (i : α) ≠ (f i : α) := by
      intro e
      exact Finset.disjoint_left.mp hpq i.property (e.symm ▸ (f i).property)
    rw [gain_add]
    have hm := rk_mono (M := M) (show (V i : Set α) ⊆
      ((T : Set α) ∪ (V i : Set α)) from Set.subset_union_right)
    rw [rk_eq_card_of_indep hI] at hm
    simpa [V,hne] using hm
  have hu (i j : P) (hij : i ≠ j) :
      3-rk M (T : Set α) ≤ gain M T (V i) + gain M T {(j : α)} := by
    rw [h3];exact gain_single T (hd i j hij)
  have hh (i j : P) (hij : i ≠ j) :
      3-rk M (T : Set α) ≤ gain M T (V i) + gain M T (V j) :=
    (hu i j hij).trans (Nat.add_le_add_left (gain_mono M T
      (Finset.singleton_subset_iff.mpr (show (j : α) ∈ V j by simp [V]))) _)
  obtain ⟨i,j,k,ij,ik,jk,h⟩ := Finset.card_eq_three.mp cp
  rw [h,Finset.sum_insert (by simp [ij,ik]),Finset.sum_insert (by simp [jk]),
    Finset.sum_singleton,← add_assoc] at hfail
  obtain ⟨ht,hi,hj,hk⟩ := obstruction_arithmetic hfail (hl i) (hl j) (hl k)
    (hh i j ij) (hh j k jk) (hh k i ik.symm)
  have hall (l : P) : gain M T (V l) = 1 := by
    have he := Finset.mem_univ l
    rw [h] at he
    simp at he
    rcases he with rfl|rfl|rfl <;> assumption
  have hcard : T.card = 1 :=
    (rk_eq_card_of_indep (hX.indep.subset (Finset.coe_subset.mpr hT))).symm.trans ht
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨⟨x,hT (by simp)⟩,fun l => ⟨hall l,?_⟩⟩
  obtain ⟨m,hm⟩ := more l
  have h₁ := hu m l hm
  rw [ht,hall m] at h₁
  change 1 ≤ gain M {x} {(l : α)}
  omega

/-- Six possible matchings cannot all be blocked, since the blocking
singleton in the third row would uniquely determine the matching. -/
theorem rank_three : Good M 1 1 1 := by
  intro h3 P Q X hP hQ hX hpq hxp hxq
  by_contra ns
  choose bad hb using obstruction hP hQ hX hpq hxp hxq h3 ns
  have hinj : Function.Injective bad := by
    intro f g he
    ext i
    by_contra hne
    have hfg : f i ≠ g i := fun h => hne (congrArg Subtype.val h)
    have hbase := force_mixed hQ hP hX hpq.symm hxq hxp h3 (fun h => ns h.swap12)
      (f i) (g i) hfg i
    have heq : ({(f i : α),(i : α)} ∪ {(g i : α)} : Finset α) =
        {(i : α),(f i : α)} ∪ {(i : α),(g i : α)} := by
      ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
    rw [heq] at hbase
    have hi := gain_pair (I := {(i : α)}) {(bad f : α)} hbase
      (by simp) (by simp)
    obtain ⟨hu,hv⟩ := hb f i
    have hw := (hb g i).1
    rw [← he] at hw
    rw [hu,hw,← h3] at hi
    have hl := rk_le_card (M := M) ({(bad f : α)} : Finset α)
    rw [Finset.card_singleton] at hl
    omega
  let e := Fintype.equivOfCardEq (show Fintype.card P = Fintype.card Q by
    rw [Fintype.card_coe, Fintype.card_coe, card_eq_rank_of_isBase hP, card_eq_rank_of_isBase hQ])
  have hc := Fintype.card_le_of_injective bad hinj
  rw [Fintype.card_equiv e,Fintype.card_coe,Fintype.card_coe,card_eq_rank_of_isBase hP,
      card_eq_rank_of_isBase hX,← h3] at hc
  exact (by decide : ¬ Nat.factorial 3 ≤ 3) hc

theorem three_kinds {a b c : ℕ} (hn : 0 < a+b+c) : Good M a b c :=
  reduce_to_three (fun _ _ => rank_three) hn

end RotaSeries.P06
