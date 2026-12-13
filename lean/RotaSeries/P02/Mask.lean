module

public import RotaSeries.Common

/-!
# Paper 02. Frequency bounds and rounding a two-sided reserve

We work after simplification, with a finite set of symbols and one per
parallel class. Rounding is carried out on the labelled occurrences.
-/

@[expose] public section

namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}

/-- Number of rows that request a given symbol. -/
def frequency (B : Fin n → Finset β) (e : β) : ℕ :=
  (univ.filter (fun i => e ∈ B i)).card

/-- Count all incidences by rows and by symbols. -/
theorem sum_frequency {D : Finset β} {B : Fin n → Finset β}
    (hs : ∀ i, B i ⊆ D) (hc : ∀ i, (B i).card = n) :
    ∑ e ∈ D, frequency B e = n * n := by
  calc
    _ = ∑ e ∈ D, ∑ i : Fin n, if e ∈ B i then 1 else 0 := by
      apply sum_congr rfl
      intro e _
      simp [frequency, sum_boole]
    _ = ∑ i : Fin n, ∑ e ∈ D, if e ∈ B i then 1 else 0 := sum_comm
    _ = ∑ _i : Fin n, n := by
      apply sum_congr rfl
      intro i _
      simp only [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hs i), hc i, Nat.cast_id]
    _ = n * n := by simp

/-- The support hypothesis in Theorem 1.1 implies the low frequency
hypothesis of Theorem 1.2. All numerical thresholds here are exact. -/
theorem rare_bound {D : Finset β} {B : Fin n → Finset β}
    (hn : 0 < n) (hs : ∀ i, B i ⊆ D) (hc : ∀ i, (B i).card = n)
    (hex : 1000000 * D.card ≤ 1000001 * n) :
    10000 * (D.filter (fun e => 100 * frequency B e < 99 * n)).card ≤ n := by
  let H := D.filter (fun e => 100 * frequency B e < 99 * n)
  have hdef : (∑ e ∈ D, (n - frequency B e)) + n*n = D.card * n := by
    conv => lhs; rhs; rw [← sum_frequency hs hc]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _e ∈ D, n := by
        apply sum_congr rfl
        intro e _
        have hle : frequency B e ≤ n := by
          simpa [frequency] using
            (card_filter_le (s := (univ : Finset (Fin n))) (p := fun i => e ∈ B i))
        omega
      _ = D.card * n := by simp
  have hsmall : H.card * n ≤ 100 * (∑ e ∈ D, (n - frequency B e)) := by
    calc
      H.card * n = ∑ _e ∈ H, n := by simp
      _ ≤ ∑ e ∈ H, 100 * (n - frequency B e) := by
        apply sum_le_sum
        intro e he
        have := (mem_filter.mp he).2
        omega
      _ ≤ ∑ e ∈ D, 100 * (n - frequency B e) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
      _ = _ := by rw [mul_sum]
  have h0 := Nat.mul_le_mul_right n hex
  rw [Nat.mul_assoc, Nat.mul_assoc] at h0
  change 10000 * H.card ≤ n
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_assoc]
  omega

/-- Masking a part by a set of permitted occurrences makes all other
occurrences loops. Restrict twice to keep the common ground set. -/
def mask (M : Matroid α) (E S : Finset α) : Matroid α :=
  (M ↾ (S : Set α)) ↾ (E : Set α)

instance finite_mask (M : Matroid α) (E S : Finset α) : (mask M E S).Finite :=
  ⟨E.finite_toSet⟩

lemma mask_rk (M : Matroid α) [M.Finite] (E S : Finset α)
    {A : Finset α} (hA : A ⊆ E) :
    rk (mask M E S) (A : Set α) = rk M ((A ∩ S : Finset α) : Set α) := by
  have : (M ↾ (S : Set α)).Finite := ⟨S.finite_toSet⟩
  unfold mask
  rw [rk_restrict_of_subset (Finset.coe_subset.mpr hA), rk_restrict, coe_inter]

/-- Split all occurrences into bases respecting both support masks.
The proof applies Edmonds' partition theorem directly to masked copies
of M. In particular no separate use of the intersection polytope is needed. -/
theorem round_masks (M : Matroid α) [M.Finite] (E : Finset α)
    (he : E.card = n * rank M) (J : Finset (Fin n))
    (p : α → ℝ) (hp0 : ∀ x ∈ E, 0 ≤ p x) (hp1 : ∀ x ∈ E, p x ≤ 1)
    (hL : ∀ A ⊆ E, ∑ x ∈ A, p x ≤ (J.card : ℝ) * rk M (A : Set α))
    (hR : ∀ A ⊆ E, ∑ x ∈ A, (1 - p x) ≤ ((n - J.card : ℕ) : ℝ) * rk M (A : Set α)) :
    ∃ C : Fin n → Finset α,
      (∀ i, M.IsBase (C i : Set α)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = E ∧
      (∀ i ∈ J, ∀ x ∈ C i, 0 < p x) ∧
      (∀ i ∉ J, ∀ x ∈ C i, p x < 1) := by
  classical
  let L := E.filter (fun x => 0 < p x)
  let R := E.filter (fun x => p x < 1)
  let S (i : Fin n) := if i ∈ J then L else R
  let N (i : Fin n) := mask M E (S i)
  have hNE : ∀ i, (N i).E = (E : Set α) := fun _ => rfl
  have : ∀ i, (N i).Finite := fun _ => ⟨E.finite_toSet⟩
  have hbound : ∀ A ⊆ E, A.card ≤ ∑ i : Fin n, rk (N i) (A : Set α) := by
    intro A hA
    have hsum : (∑ x ∈ A ∩ L, p x) + (∑ x ∈ A ∩ R, (1-p x)) = (A.card : ℝ) := by
      have h1 : ∑ x ∈ A ∩ L, p x = ∑ x ∈ A, p x := by
        refine sum_subset inter_subset_left ?_
        intro x hx hmiss
        have hxE := hA hx
        have hle := hp0 x hxE
        by_contra hne
        exact hmiss (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨hxE, lt_of_le_of_ne hle (Ne.symm hne)⟩⟩)
      have h2 : ∑ x ∈ A ∩ R, (1-p x) = ∑ x ∈ A, (1-p x) := by
        refine sum_subset inter_subset_left ?_
        intro x hx hmiss
        have hxE := hA hx
        by_contra hne
        have hlt : p x < 1 := lt_of_le_of_ne (hp1 x hxE) (fun h => hne (by rw [h, sub_self]))
        exact hmiss (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨hxE, hlt⟩⟩)
      rw [h1,h2,← sum_add_distrib]
      simp
    have hr := add_le_add (hL (A ∩ L) (inter_subset_left.trans hA))
                         (hR (A ∩ R) (inter_subset_left.trans hA))
    rw [hsum] at hr
    have hcard : A.card ≤ J.card * rk M ((A ∩ L : Finset α) : Set α) +
        (n-J.card) * rk M ((A ∩ R : Finset α) : Set α) := by exact_mod_cast hr
    apply hcard.trans
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
    have heq1 : univ.filter (fun i => i ∈ J) = J := by ext; simp
    have heq2 : univ.filter (fun i => i ∉ J) = univ \ J := by ext; simp
    rw [heq1, heq2]
    apply Nat.add_le_add
    · conv => lhs; rw [← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      simp only [N,S,ite_eq_left hi,mask_rk M E L hA, le_refl]
    · have hd : (univ \ J).card = n-J.card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      conv => lhs; rw [← hd, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      simp only [N,S,ite_eq_right (mem_sdiff.mp hi).2,mask_rk M E R hA, le_refl]
  obtain ⟨C, hC, hd, hu⟩ := (edmonds_matroid_partition E N hNE).mpr hbound
  have hind : ∀ i, M.Indep (C i : Set α) ∧ C i ⊆ S i := by
    intro i
    have h := hC i
    simp only [N, mask, Matroid.restrict_indep_iff, coe_subset] at h
    exact h.1
  have hle : ∀ i, (C i).card ≤ rank M := by
    intro i
    rw [← rk_eq_card_of_indep (hind i).1]
    exact rk_le_rank _
  refine ⟨C, ?_, fun i j h => hd i j h, hu, ?_, ?_⟩
  · intro i
    rw [isBase_iff_indep_ncard (C i).finite_toSet, Set.ncard_coe_finset]
    refine ⟨(hind i).1, ?_⟩
    by_contra hne
    have hlt := sum_lt_sum (s := univ) (f := fun i => (C i).card)
      (g := fun _ => rank M) (fun i _ => hle i) ⟨i,mem_univ _,lt_of_le_of_ne (hle i) hne⟩
    rw [← card_biUnion (fun i _ j _ => hd i j), hu, he] at hlt
    simp at hlt
  · intro i hi x hx
    have h := (hind i).2 hx
    rw [show S i = L by simp [S,hi]] at h
    exact (mem_filter.mp h).2
  · intro i hi x hx
    have h := (hind i).2 hx
    rw [show S i = R by simp [S,hi]] at h
    exact (mem_filter.mp h).2

end RotaSeries.P02