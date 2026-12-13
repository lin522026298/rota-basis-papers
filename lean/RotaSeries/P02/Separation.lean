module
public import RotaSeries.P02.Swap
public import RotaSeries.P02.Rounding

/-!
# Reserving columns for rare symbols

First separate the fractional masses by marking every sampled basis
meeting the rare set. A second marking at a constant rate attains the
desired total. Finally apply two-sided rounding to the labelled stock.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}

def hit (S A : Finset β) : ℝ := if Disjoint A S then 0 else 1

lemma mass_nn {F : Finset (Finset β)} {p f : Finset β → ℝ}
    (hp : ∀ A ∈ F, 0 ≤ p A) (hf : ∀ A, 0 ≤ f A) :
    0 ≤ mass F p f :=
  sum_nonneg fun A hA => mul_nonneg (hp A hA) (hf A)

/-- A weighted union bound. -/
lemma hit_bound (S : Finset β) {F : Finset (Finset β)} {p f : Finset β → ℝ}
    (hp : ∀ A ∈ F, 0 ≤ p A) (hf : ∀ A, 0 ≤ f A) :
    mass F p (fun A => f A * hit S A) ≤
      ∑ s ∈ S, mass F p (fun A => f A * inc A s) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro A hA
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hp _ hA)
  apply mul_le_mul_of_nonneg_left _ (hf A)
  unfold hit
  split
  · exact sum_nonneg fun s _ => inc_nn A s
  · rename_i h
    obtain ⟨s,hs,hS⟩ := Finset.not_disjoint_iff.mp h
    simpa [inc,hs] using single_le_sum (f := inc A) (fun e _ => inc_nn A e) hS

lemma mass_mark (F : Finset (Finset β)) (p f : Finset β → ℝ) (S : Finset β) (b : ℝ) :
    mass F (fun A => if Disjoint A S then b * p A else p A) f =
    b * mass F p f + (1-b) * mass F p (fun A => f A * hit S A) := by
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  simp only [hit]
  split_ifs <;> ring

lemma mass_sub (F : Finset (Finset β)) (p q f : Finset β → ℝ) :
    mass F (fun A => p A - q A) f = mass F p f - mass F q f := by
  simp only [mass,sub_mul,sum_sub_distrib]

lemma mass_rank (M : Matroid β) [M.Finite] (D U : Finset β)
    {p : Finset β → ℝ} (hp : ∀ A ∈ basisFamily M D, 0 ≤ p A) :
    ∑ e ∈ U, mass (basisFamily M D) p (fun A => inc A e) ≤
      mass (basisFamily M D) p (fun _ => 1) * rk M (U : Set β) := by
  unfold mass
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro A hA
  rw [← mul_sum,mul_one]
  apply mul_le_mul_of_nonneg_left _ (hp _ hA)
  have hsub : ((U ∩ A : Finset β) : Set β) ⊆ (A : Set β) := coe_subset.mpr inter_subset_right
  have hi := (mem_basisFamily.mp hA).2.indep.subset hsub
  have hr := rk_mono (M:=M) (X:=((U ∩ A : Finset β) : Set β))
    (Y:=(U : Set β)) (coe_subset.mpr inter_subset_left)
  rw [rk_eq_card_of_indep hi] at hr
  simp only [inc,sum_boole,filter_mem_eq_inter]
  exact_mod_cast hr

/-- Fractional separation for any reserve of size between one and two
percent. Both rank bounds hold for every set of symbols. -/
theorem fractional_separation {M : Matroid β} [M.Finite] {D : Finset β}
    (hn : 0 < n) (B : Fin n → Finset β) (hs : ∀ i, B i ⊆ D)
    (hb : ∀ i, M.IsBase (B i : Set β)) (S : Finset β)
    (hz : 100 * (∑ e ∈ S, frequency B e) ≤ n)
    (t : ℕ) (ht : n ≤ 100*t) (ht' : 50*t ≤ n) :
    ∃ y : β → ℝ,
      (∀ e, 0 ≤ y e ∧ y e ≤ frequency B e) ∧
      (∀ e ∈ S, y e = frequency B e) ∧
      (∀ e ∉ S, y e ≤ 0.03 * frequency B e) ∧
      (∀ U : Finset β, ∑ e ∈ U, y e ≤ (t : ℝ) * rk M (U : Set β)) ∧
      (∀ U : Finset β, ∑ e ∈ U, ((frequency B e : ℝ) - y e) ≤
          ((n - t : ℕ) : ℝ) * rk M (U : Set β)) := by
  let F := basisFamily M D
  obtain ⟨p,hp,htot,hp1,hp2⟩ := pairwise_law (M:=M) hn B hs hb
  let z : ℝ := ∑ s ∈ S, (frequency B s : ℝ)
  let a := mass F p (hit S)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hz' : 100 * z ≤ n := by unfold z; exact_mod_cast hz
  have hlo : (n : ℝ) ≤ 100*t := by exact_mod_cast ht
  have hhi : (50:ℝ)*t ≤ n := by exact_mod_cast ht'
  have ha : 0 ≤ a := mass_nn hp (fun A => by unfold hit; split <;> norm_num)
  have haz : a ≤ z := by
    simpa only [one_mul,a,z,F,hp1] using
      hit_bound S (f:=fun _ => 1) hp (fun _ => zero_le_one)
  let b : ℝ := (t-a)/(n-a)
  have hden : (0:ℝ) < n-a := by linarith
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hden.le
  have hb1 : b ≤ 0.02 := (div_le_iff₀ hden).mpr (by linarith)
  let q (A : Finset β) := if Disjoint A S then b*p A else p A
  have hq : ∀ A ∈ F, 0 ≤ q A := by
    intro A hA
    unfold q
    split
    · exact mul_nonneg hb0 (hp A hA)
    · exact hp A hA
  have hr : ∀ A ∈ F, 0 ≤ p A - q A := by
    intro A hA
    apply sub_nonneg.mpr
    unfold q
    split
    · exact mul_le_of_le_one_left (hp A hA) (by linarith)
    · exact le_rfl
  have hqt : mass F q (fun _ => 1) = t := by
    unfold q
    rw [mass_mark]
    simp only [one_mul]
    change b*mass (basisFamily M D) p (fun _ => 1) + (1-b)*a = _
    rw [htot]
    have eq : b * (n-a) = t-a := div_mul_cancel₀ _ hden.ne'
    linarith
  let y (e : β) := mass F q (fun A => inc A e)
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    refine ⟨mass_nn hq (fun A => inc_nn A e), ?_⟩
    have h := mass_nn hr (f:=fun A => inc A e) (fun A => inc_nn A e)
    rw [mass_sub] at h
    exact (sub_nonneg.mp h).trans (hp1 e).le
  · intro e he
    refine Eq.trans ?_ (hp1 e)
    apply sum_congr rfl
    intro A _
    by_cases ha : e ∈ A
    · have hn : ¬ Disjoint A S := Finset.not_disjoint_iff.mpr ⟨e,ha,he⟩
      simp [q,hn]
    · simp [inc,ha]
  · intro e he
    let v := mass F p (fun A => inc A e * hit S A)
    have hv0 : 0 ≤ v := mass_nn hp (fun A =>
      mul_nonneg (inc_nn A e) (by unfold hit; split <;> norm_num))
    have hve : (n:ℝ) * v ≤ (frequency B e : ℝ) * z := by
      apply (mul_le_mul_of_nonneg_left
        (hit_bound S (f:=fun A => inc A e) hp (fun A => inc_nn A e)) hn'.le).trans
      unfold z
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun s hS => hp2 e s (fun h => he (h.symm ▸ hS))
    have hv : v ≤ 0.01 * frequency B e := by
      have h := mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α:=ℝ) (frequency B e))
      apply le_of_mul_le_mul_left _ hn'
      linarith
    have hle := mul_le_mul_of_nonneg_right hb1 (Nat.cast_nonneg (α:=ℝ) (frequency B e))
    unfold y q
    rw [mass_mark]
    change b * mass (basisFamily M D) p (fun A => inc A e) + (1-b) * v ≤ _
    rw [hp1]
    linarith [mul_nonneg hb0 hv0]
  · intro U
    have h := mass_rank M D U hq
    rw [show mass (basisFamily M D) q (fun _ => 1) = t from hqt] at h
    exact h
  · intro U
    have h := mass_rank M D U (p:=fun A => p A - q A) hr
    simp only [mass_sub,htot,hp1,show mass (basisFamily M D) q (fun _ => 1) = t from hqt] at h
    rw [Nat.cast_sub (by omega : t ≤ n)]
    exact h

/-- The occurrence stock keeps a separate copy for each input row. -/
def stock (B : Fin n → Finset β) : Finset (Fin n × β) :=
  univ.biUnion (fun i => (B i).image (Prod.mk i))

@[simp] lemma mem_stock {B : Fin n → Finset β} {i : Fin n} {e : β} :
    (i,e) ∈ stock B ↔ e ∈ B i := by
  simp [stock]

@[simp] lemma fibre_stock (B : Fin n → Finset β) (e : β) :
    (fibre (stock B) Prod.snd e).card = frequency B e := by
  have h : fibre (stock B) Prod.snd e =
      (univ.filter (fun i => e ∈ B i)).image (fun i => (i,e)) := by
    ext ⟨i,f⟩
    simp [fibre, eq_comm]
    grind
  rw [h,card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  rfl

lemma stock_card (B : Fin n → Finset β) {r : ℕ} (hc : ∀ i, (B i).card = r) :
    (stock B).card = n * r := by
  unfold stock
  rw [card_biUnion]
  · have he : ∀ i, ((B i).image (Prod.mk i)).card = r := by
      intro i
      rw [card_image_of_injective _ (fun x y h => congrArg Prod.snd h),hc i]
    simp [he]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    rintro ⟨k,e⟩ hi hj
    simp at hi hj
    grind

lemma comap_rk {M : Matroid β} [M.Finite] {E A : Finset α} (π : α → β) (hA : A ⊆ E) :
    rk (M.comapOn (E : Set α) π) (A : Set α) = rk M (A.image π : Set β) := by
  rw [Matroid.comapOn, rk_restrict_of_subset (coe_subset.mpr hA)]
  simp only [rk,Matroid.eRk_comap, coe_image]

lemma stock_rank {M : Matroid β} [M.Finite] (hn : 0 < n) (B : Fin n → Finset β)
    (hb : ∀ i, M.IsBase (B i : Set β)) :
    rank (M.comapOn (stock B : Set (Fin n × β)) Prod.snd) = rank M := by
  rw [← rk_ground, Matroid.comapOn_ground_eq, comap_rk _ (Finset.Subset.refl _)]
  apply le_antisymm (rk_le_rank _)
  let i : Fin n := ⟨0,hn⟩
  have hsub : (B i : Set β) ⊆ ((stock B).image Prod.snd : Set β) :=
    fun e he => mem_image.mpr ⟨(i,e),mem_stock.mpr he,rfl⟩
  have h := rk_mono (M:=M) hsub
  rwa [rk_eq_card_of_indep (hb i).indep,card_eq_rank_of_isBase (hb i)] at h

/-- The reserve before equitable balancing. The bound on all non-rare
symbols is already simultaneous, and holds on the labelled copies. -/
theorem reserve_partition {M : Matroid β} [M.Finite] (hn : 0 < n)
    (B : Fin n → Finset β) (hb : ∀ i, M.IsBase (B i : Set β))
    (S : Finset β) (hz : 100 * (∑ e ∈ S, frequency B e) ≤ n)
    (J : Finset (Fin n)) (ht : n ≤ 100*J.card) (ht' : 50*J.card ≤ n) :
    ∃ C : Fin n → Finset (Fin n × β),
      (∀ i, (M.comapOn (stock B : Set (Fin n × β)) Prod.snd).IsBase (C i : Set (Fin n × β))) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = stock B ∧
      (∀ e ∈ S, (fibre (J.biUnion C) Prod.snd e).card = frequency B e) ∧
      (∀ e ∉ S, ((fibre (J.biUnion C) Prod.snd e).card : ℝ) ≤
          0.03 * frequency B e + 1) := by
  let D := univ.biUnion B
  have hs : ∀ i, B i ⊆ D := fun i _ h => mem_biUnion.mpr ⟨i,mem_univ i,h⟩
  obtain ⟨y,hy,hyS,hyN,hL,hR⟩ :=
    fractional_separation hn B hs hb S hz J.card ht ht'
  let N := M.comapOn (stock B : Set (Fin n × β)) Prod.snd
  let _ : N.Finite := ⟨(stock B).finite_toSet⟩
  have he : (stock B).card = n * rank N := by
    unfold N
    rw [stock_rank hn B hb]
    exact stock_card B fun i => card_eq_rank_of_isBase (hb i)
  obtain ⟨C,hc,hd,hu,hf⟩ := simultaneous_rounding N (stock B) he J Prod.snd y
    (by simpa only [fibre_stock] using hy)
    (by intro A hA; unfold N; rw [comap_rk _ hA]; exact hL _)
    (by intro A hA; unfold N; rw [comap_rk _ hA]; simpa only [fibre_stock] using hR (A.image Prod.snd))
  refine ⟨C,hc,hd,hu,?_,?_⟩
  · intro e he
    have hh := hf e
    rw [hyS e he, Nat.floor_natCast, Nat.ceil_natCast] at hh
    exact le_antisymm hh.2 hh.1
  · intro e he
    have h : ((fibre (J.biUnion C) Prod.snd e).card : ℝ) ≤ ⌈y e⌉₊ := by
      exact_mod_cast (hf e).2
    exact h.trans ((Nat.ceil_lt_add_one (hy e).1).le.trans (by linarith [hyN e he]))

/-- Assemble the frequency and reserve estimates at the numerical
threshold of Theorem 1.1. Here D is any support of all the rows. -/
theorem reserve_support {M : Matroid β} [M.Finite] (hn : 101 ≤ n)
    (hr : rank M = n) {D : Finset β} (B : Fin n → Finset β)
    (hs : ∀ i, B i ⊆ D) (hb : ∀ i, M.IsBase (B i : Set β))
    (hex : 1000000 * D.card ≤ 1000001 * n) :
    ∃ J : Finset (Fin n), J.card = n/50 ∧
    ∃ C : Fin n → Finset (Fin n × β),
      (∀ i, (M.comapOn (stock B : Set (Fin n × β)) Prod.snd).IsBase (C i : Set (Fin n × β))) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = stock B ∧
      (∀ e ∈ D, frequency B e < 100 →
         (fibre (J.biUnion C) Prod.snd e).card = frequency B e) ∧
      (∀ e, 100 ≤ frequency B e → ((fibre (J.biUnion C) Prod.snd e).card : ℝ) ≤
          0.03 * frequency B e + 1) := by
  have hc (i : Fin n) : (B i).card = n := (card_eq_rank_of_isBase (hb i)).trans hr
  have hrare := rare_bound (by omega : 0 < n) hs hc hex
  let S := D.filter (fun e => frequency B e < 100)
  have hsub : S ⊆ D.filter (fun e => 100 * frequency B e < 99*n) := by
    intro e he
    rcases mem_filter.mp he with ⟨hd,hf⟩
    exact mem_filter.mpr ⟨hd,by omega⟩
  have hz : 100 * (∑ e ∈ S, frequency B e) ≤ n := by
    have h := sum_le_sum (s:=S) (f:=frequency B) (g:=fun _ => 100)
      (fun e he => (mem_filter.mp he).2.le)
    simp only [sum_const, smul_eq_mul] at h
    have hle := card_le_card hsub
    omega
  obtain ⟨J,_,hJ⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=n/50)
    (by simp; omega)
  obtain ⟨C,hb',hd,hu,hS,hN⟩ :=
    reserve_partition (by omega) B hb S hz J (by omega) (by omega)
  exact ⟨J,hJ,C,hb',hd,hu,
    fun e he hf => hS _ (mem_filter.mpr ⟨he,hf⟩),
    fun e he => hN _ (fun h => not_lt.mpr he (mem_filter.mp h).2)⟩

end RotaSeries.P02
