module
public import RotaSeries.P02.Balance
public import RotaSeries.P02.Separation

/-!
# The reserve lemma

The weighted sum over a pool is evaluated by fibres. A bound of 100
per infrequent symbol suffices for the reserve as well as for its
complement. Numbering the reserve by any t indices is harmless.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {β : Type*} [DecidableEq β] {M : Matroid β} [M.Finite] {n : ℕ}
    {D : Finset β} {B : Fin n → Finset β}

def rare (B : Fin n → Finset β) (D : Finset β) : Finset β :=
  D.filter fun e => frequency B e < 100

def low (B : Fin n → Finset β) (D : Finset β) : Finset β :=
  D.filter fun e => 100 * frequency B e < 99*n

noncomputable def price (B : Fin n → Finset β) (D : Finset β) (e : β) : ℝ :=
  if e ∈ rare B D then 1 else if e ∈ low B D then 100 / (frequency B e : ℝ) else 0

noncomputable def kappa (B : Fin n → Finset β) (D U : Finset β) : ℝ :=
  ∑ e ∈ U ∩ (low B D \ rare B D), 1 / (frequency B e : ℝ)

lemma rare_sub (hn : 101 ≤ n) : rare B D ⊆ low B D := by
  intro e he
  obtain ⟨heD,hf⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨heD, by omega⟩

lemma large_of_low {e : β} (h : e ∈ low B D) (hr : e ∉ rare B D) :
    (100:ℝ) ≤ frequency B e := by
  exact_mod_cast le_of_not_gt (fun hlt => hr (mem_filter.mpr ⟨(mem_filter.mp h).1,hlt⟩))

lemma price_unit (B : Fin n → Finset β) (D : Finset β) (e : β) :
    0 ≤ price B D e ∧ price B D e ≤ 1 := by
  unfold price
  split
  · simp
  · rename_i h
    split
    · rename_i hl
      have hm := large_of_low hl h
      exact ⟨by positivity,div_le_one_of_le₀ hm (by positivity)⟩
    · simp

lemma pool_load (hn : 101 ≤ n) {U : Finset (Fin n × β)}
    (hU : U ⊆ stock B) :
    ∑ x ∈ U, price B D x.2 ≤ (low B D).card * (100:ℝ) := by
  let F := U.filter (fun x => x.2 ∈ low B D)
  have hsum : (∑ x ∈ F, price B D x.2) = ∑ x ∈ U, price B D x.2 := by
    apply sum_subset (filter_subset _ _)
    intro x hx hnF
    have h : x.2 ∉ low B D := fun h => hnF (mem_filter.mpr ⟨hx,h⟩)
    have hr : x.2 ∉ rare B D := fun he => h (rare_sub hn he)
    simp [price,h,hr]
  rw [← hsum,← sum_fiberwise_of_maps_to (s:=F) (t:=low B D) (g:=Prod.snd)
    (fun _ hx => (mem_filter.mp hx).2),← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e he
  let G := F.filter (fun x => x.2 = e)
  have hcard : G.card ≤ frequency B e := by
    rw [← fibre_stock]
    exact card_le_card (filter_subset_filter _ ((filter_subset _ _).trans hU))
  have hcast : (G.card : ℝ) ≤ frequency B e := by exact_mod_cast hcard
  have h : (∑ x ∈ G, price B D x.2) = G.card * price B D e := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  apply h.le.trans
  unfold price
  split
  · rename_i hr
    have hlt : frequency B e < 100 := (mem_filter.mp hr).2
    rw [mul_one]
    exact_mod_cast hcard.trans hlt.le
  · rename_i hr
    have hm := large_of_low he hr
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith

lemma price_sum (B : Fin n → Finset β) (D U : Finset β) :
    (∑ e ∈ U, price B D e) =
      ((U ∩ rare B D).card : ℝ) + 100 * kappa B D U := by
  unfold kappa
  rw [show U ∩ rare B D = U.filter (fun e => e ∈ rare B D) by rw [filter_mem_eq_inter],
    show U ∩ (low B D \ rare B D) = U.filter (fun e => e ∈ low B D \ rare B D) by
      rw [filter_mem_eq_inter], ← sum_boole, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ rare B D
  · simp [price,h]
  · by_cases hh : e ∈ low B D
    · simp [price,h,hh,div_eq_mul_inv]
    · simp [price,h,hh]

lemma column_price {A : Finset (Fin n × β)}
    (hi : Set.InjOn Prod.snd (A : Set (Fin n × β)))
    (h : ∑ x ∈ A, price B D x.2 ≤ (0.55:ℝ) + 1) :
    (A.image Prod.snd ∩ rare B D).card ≤ 1 ∧
    kappa B D (A.image Prod.snd) ≤ 0.0155 := by
  have hh := price_sum B D (A.image Prod.snd)
  rw [sum_image hi] at hh
  rw [hh] at h
  have hn : 0 ≤ kappa B D (A.image Prod.snd) := by
    apply sum_nonneg
    intros
    positivity
  constructor
  · have hlt : ((A.image Prod.snd ∩ rare B D).card : ℝ) < 2 := by linarith
    have hlt' : (A.image Prod.snd ∩ rare B D).card < 2 := by exact_mod_cast hlt
    omega
  · linarith [Nat.cast_nonneg (α:=ℝ) (A.image Prod.snd ∩ rare B D).card]

lemma mean_bound (hn : 1000 ≤ n) (hfreq : 10000 * (low B D).card ≤ n)
    {P : Fin n → Finset (Fin n × β)} (hu : univ.biUnion P = stock B)
    (L : Finset (Fin n)) (hl : n / 50 ≤ L.card) :
    ∑ x ∈ L.biUnion P, price B D x.2 ≤ (L.card : ℝ) * 0.55 := by
  have hsub : L.biUnion P ⊆ stock B := by
    rw [← hu]
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  apply (pool_load (D:=D) (by omega) hsub).trans
  have h1 : 10000 * ((low B D).card : ℝ) ≤ n := by exact_mod_cast hfreq
  have h2 : (19:ℝ)*n ≤ 1000 * L.card := by
    exact_mod_cast (by omega : 19*n ≤ 1000 * L.card)
  linarith

/-- Paper 02, Lemma "reserve", at the frequency hypothesis. The stock
is the actual parallel extension indexed by (input row, symbol).
Every base contains at most one copy of each symbol. -/
theorem lemma_reserve (hn : 1000 ≤ n) (hb : ∀ i, M.IsBase (B i : Set β))
    (hfreq : 10000 * (low B D).card ≤ n)
    (J : Finset (Fin n)) (hJ : J.card = n/50) :
    ∃ C : Fin n → Finset (Fin n × β),
      (∀ i, (M.comapOn (stock B : Set (Fin n × β)) Prod.snd).IsBase (C i : Set (Fin n × β))) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = stock B ∧
      (∀ e ∈ rare B D, (fibre (J.biUnion C) Prod.snd e).card = frequency B e) ∧
      (∀ e ∉ rare B D, ((fibre (J.biUnion C) Prod.snd e).card : ℝ) ≤
          0.03 * frequency B e + 1) ∧
      (∀ j, ((C j).image Prod.snd ∩ rare B D).card ≤ 1 ∧
          kappa B D ((C j).image Prod.snd) ≤ 0.0155) := by
  have hz : 100 * (∑ e ∈ rare B D, frequency B e) ≤ n := by
    have h := sum_le_sum (s:=rare B D) (f:=frequency B) (g:=fun _ => 100)
      (fun e he => (mem_filter.mp he).2.le)
    simp only [sum_const, smul_eq_mul] at h
    have hle := card_le_card (rare_sub (B:=B) (D:=D) (by omega))
    omega
  obtain ⟨A,hA,hd,hu,hS,hN⟩ :=
    reserve_partition (by omega) B hb (rare B D) hz J (by omega) (by omega)
  let N := M.comapOn (stock B : Set (Fin n × β)) Prod.snd
  let _ : N.Finite := ⟨(stock B).finite_toSet⟩
  let w := fun x : Fin n × β => price B D x.2
  obtain ⟨C,hC,hp,hcov,hfirst,_,hgap⟩ :=
    balance_pools (M:=N) (w:=w) hA hd J (fun x _ => price_unit B D x.2)
  have hU := hcov.trans hu
  refine ⟨C,hC,hp,hU,by rwa [hfirst],by rwa [hfirst],?_⟩
  intro i
  have hi := (Matroid.comapOn_indep_iff.mp (hC i).indep).2.1
  apply column_price hi
  by_cases hiJ : i ∈ J
  · exact column_le (w:=w) hp hiJ (fun j hj => hgap _ _ (iff_of_true hiJ hj))
      (mean_bound hn hfreq hU J hJ.ge)
  · have hiK : i ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ i,hiJ⟩
    have hsize : n/50 ≤ (univ \ J).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    exact column_le (w:=w) hp hiK
      (fun j hj => hgap _ _ (iff_of_false hiJ (mem_sdiff.mp hj).2))
      (mean_bound hn hfreq hU _ hsize)

end RotaSeries.P02
