module
public import RotaSeries.P05.QueriesUniform
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RotaSeries.P05.Queries
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

/-!
One final column. H records *all* early data, including the original
permutations and even unsuccessful histories. M is the full mark pattern.
K records one index per colour, including dummy queries. The identity
for the joint law is the conditional sampling rule with denominators
cleared, so it is meaningful even on zero-mass histories.
-/
variable {H M K I : Type*} [Fintype H] [Fintype M] [Fintype K] [Fintype I]

structure Law (H M K : Type*) [Fintype H] [Fintype M] [Fintype K] where
  hist : H → ℝ
  marks : M → ℝ
  index : K → ℝ
  mass : H → M → K → ℝ
  nonnegH : ∀ h, 0 ≤ hist h
  nonnegM : ∀ m, 0 ≤ marks m
  nonnegK : ∀ k, 0 ≤ index k
  normH : ∑ h, hist h = 1
  normM : ∑ m, marks m = 1
  normK : ∑ k, index k = 1
  conditional : ∀ h m k, mass h m k = hist h * marks m * index k

variable (P : Law H M K)

/-- Even given the entire early history and the chosen indices the
mark law is unchanged, in the sense of unnormalized conditional mass. -/
theorem marks_after_indices (h : H) (k : K) (v : M → ℝ) :
    (∑ m, P.mass h m k * v m) =
      (∑ m, P.mass h m k) * ∑ m, P.marks m * v m := by
  have ht (m : M) : P.mass h m k = (P.hist h * P.index k) * P.marks m := by
    rw [P.conditional]; ring
  simp_rw [ht,mul_assoc (P.hist h * P.index k)]
  rw [← mul_sum,← mul_sum,P.normM,mul_one]

/-- Indices are independent of both the original lists and the marks. -/
theorem indices_after_history (h : H) (m : M) (v : K → ℝ) :
    (∑ k, P.mass h m k * v k) =
      (∑ k, P.mass h m k) * ∑ k, P.index k * v k := by
  simp_rw [P.conditional,mul_assoc (P.hist h * P.marks m)]
  rw [← mul_sum,← mul_sum,P.normK,mul_one]

/-- The first consequence needs no independence of the early history
from the samples themselves. Here the test may be selected by the marks. -/
theorem restore (m : M) (test : H → K → ℝ) (v : ℝ)
    (hval : ∀ k, (∑ h, P.hist h * test h k) = v) :
    (∑ k, ∑ h, P.mass h m k * test h k) = P.marks m * v := by
  calc
    _ = ∑ k, P.index k * (P.marks m * v) := by
      apply sum_congr rfl
      intro k _
      rw [← hval k,mul_sum,mul_sum]
      apply sum_congr rfl
      intro h _
      rw [P.conditional]
      ring
    _ = _ := by rw [← sum_mul,P.normK,one_mul]

variable {E : I → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  {π : (i : I) → H → Equiv.Perm (E i)} {S : (i : I) → K → Finset (E i)}

/-- Original permutations are independent and uniform across colours.
No condition is placed on the rest of the history. -/
def Original (p : H → ℝ) (π : (i : I) → H → Equiv.Perm (E i)) :=
  ∀ v : (i : I) → Equiv.Perm (E i) → ℝ,
    (∑ h, p h * ∏ i, v i (π i h)) = ∏ i, mean univ (v i)

def result (π : (i : I) → H → Equiv.Perm (E i)) (S : (i : I) → K → Finset (E i))
    (h : H) (k : K) (i : I) := (S i k).image (π i h)

/-- The displayed factorization holds for *all* products of tests.
Taking subset indicators gives the joint law of independent uniform
subsets, for any fixed marks and without conditioning on early success. -/
theorem queried_lists (hπ : Original P.hist π)
    (r : ℕ) (hs : ∀ i k, (S i k).card = r)
    (m : M) (v : (i : I) → Finset (E i) → ℝ) :
    (∑ k, ∑ h, P.mass h m k * ∏ i, v i (result π S h k i)) =
      P.marks m * ∏ i, mean (sets (E i) r) (v i) := by
  apply restore P m (fun h k => ∏ i, v i (result π S h k i))
  intro k
  unfold result
  rw [hπ (fun i σ => v i ((S i k).image σ))]
  apply prod_congr rfl
  intro i _
  rw [image_uniform,hs]

/-- Conditioning on an arbitrary event in the original data and indices
(including a queried tuple and its leftovers) does not bias the marks. -/
theorem marks_given_query_event (event : H → K → Prop) (v : M → ℝ) :
    (∑ h, ∑ k, if event h k then ∑ m, P.mass h m k * v m else 0) =
      (∑ h, ∑ k, if event h k then ∑ m, P.mass h m k else 0) *
        ∑ m, P.marks m * v m := by
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro k _
  split
  · exact marks_after_indices P h k v
  · exact (zero_mul _).symm

/-- In particular, all colours must satisfy a specified list test.
Use True as the test for unconstrained and dummy colours. -/
theorem queried_event (hπ : Original P.hist π)
    (r : ℕ) (hs : ∀ i k, (S i k).card = r)
    (m : M) (test : (i : I) → Finset (E i) → Prop) :
    (∑ k, ∑ h, if ∀ i, test i (result π S h k i) then P.mass h m k else 0) =
      P.marks m * ∏ i, mean (sets (E i) r) (fun s => if test i s then 1 else 0) := by
  rw [← queried_lists P hπ r hs m (fun i s => if test i s then 1 else 0)]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro h _
  split
  · next htest => simp [htest]
  · next htest =>
      obtain ⟨i,hi⟩ := not_forall.mp htest
      rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero]

/-- Event union over witnesses, without independence between witnesses. -/
lemma union {X Y : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (bad : X → Prop) (W : Finset Y) (hit : Y → X → Prop)
    (cover : ∀ x, bad x → ∃ y ∈ W, hit y x) :
    (∑ x, if bad x then p x else 0) ≤ ∑ y ∈ W, ∑ x, if hit y x then p x else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have hnn (y : Y) (_ : y ∈ W) : 0 ≤ if hit y x then p x else 0 := by
    split <;> simp [hp]
  split
  · next hx =>
      obtain ⟨y,hy,hq⟩ := cover x hx
      simpa [hq] using single_le_sum hnn hy
  · exact sum_nonneg hnn

/-- Witness families may depend on the entire history and queries.
For the small-flat calculation W enumerates candidate sets of distinct
marked colours and the event may involve any subsequent matching. -/
theorem witness_bound {Y : Type*} (bad : H → M → K → Prop)
    (W : H → K → Finset Y) (hit : H → K → Y → M → Prop)
    (cover : ∀ h m k, bad h m k → ∃ y ∈ W h k, hit h k y m)
    (b : ℝ) (ht : ∀ h k, (∑ y ∈ W h k, ∑ m,
      if hit h k y m then P.marks m else 0) ≤ b) :
    (∑ h, ∑ k, ∑ m, if bad h m k then P.mass h m k else 0) ≤ b := by
  calc
    _ ≤ ∑ h, ∑ k, P.hist h * (P.index k * b) := by
      apply sum_le_sum
      intro h _
      apply sum_le_sum
      intro k _
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ht h k) (P.nonnegK k)) (P.nonnegH h))
      have hb := union P.marks P.nonnegM (fun m => bad h m k) (W h k) (hit h k)
        (fun m => cover h m k)
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb (P.nonnegK k)) (P.nonnegH h))
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro m _
      rw [P.conditional]
      split <;> exact le_of_eq (by ring)
    _ = b := by
      simp_rw [← mul_sum,← sum_mul,P.normK,one_mul,P.normH]
      exact one_mul _

/-- The other conditioning order. Witness records and the tested
colours may be chosen after seeing the marks but before testing the
lists. A record places a separate condition on each queried subset. -/
theorem record_bound {Y : Type*} (hπ : Original P.hist π)
    (r : ℕ) (hs : ∀ i k, (S i k).card = r)
    (bad : H → M → K → Prop) (W : M → Finset Y)
    (test : M → Y → (i : I) → Finset (E i) → Prop)
    (cover : ∀ h m k, bad h m k → ∃ y ∈ W m, ∀ i, test m y i (result π S h k i))
    (b : ℝ) (ht : ∀ m, (∑ y ∈ W m, ∏ i,
      mean (sets (E i) r) (fun s => if test m y i s then 1 else 0)) ≤ b) :
    (∑ m, ∑ k, ∑ h, if bad h m k then P.mass h m k else 0) ≤ b := by
  calc
    _ ≤ ∑ m, P.marks m * b := by
      apply sum_le_sum
      intro m _
      apply le_trans _ (mul_le_mul_of_nonneg_left (ht m) (P.nonnegM m))
      rw [mul_sum]
      have he (y : Y) (_ : y ∈ W m) := (queried_event P hπ r hs m (test m y)).symm
      rw [sum_congr rfl he,sum_comm (s:=W m)]
      apply sum_le_sum
      intro k _
      have hp (h : H) : 0 ≤ P.mass h m k := by
        rw [P.conditional]
        exact mul_nonneg (mul_nonneg (P.nonnegH h) (P.nonnegM m)) (P.nonnegK k)
      have hu := union (fun h => P.mass h m k) hp
        (fun h => bad h m k) (W m)
        (fun y h => ∀ i, test m y i (result π S h k i)) (fun h => cover h m k)
      apply hu.trans_eq
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro h _
      split <;> simp_all only
    _ = _ := by rw [← sum_mul,P.normM,one_mul]

/-- Convert a uniform bound on the number of witnesses and a per-event
estimate into the combinatorial bound for the entire witness family. -/
lemma count_witnesses {Y : Type*}
    (u : Y → ℝ) (W : Finset Y) (r j c : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hW : W.card ≤ r.choose j * c ^ j)
    (hu : ∀ y ∈ W, u y ≤ t ^ j) :
    (∑ y ∈ W, u y) ≤ (r.choose j : ℝ) * ((c : ℝ) * t) ^ j := by
  calc
    _ ≤ ∑ _y ∈ W, t ^ j := sum_le_sum hu
    _ = (W.card : ℝ) * t ^ j := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((r.choose j : ℝ) * (c : ℝ) ^ j) * t ^ j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (pow_nonneg ht _)
    _ = _ := by rw [mul_pow,mul_assoc]

lemma contained {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) (r : ℕ) :
    mean (sets X r) (fun S => if S ⊆ T then 1 else 0) =
      (T.card.choose r : ℝ) / ((Fintype.card X).choose r : ℝ) := by
  have eq : (sets X r).filter (fun S => S ⊆ T) = T.powersetCard r := by
    ext S
    simp only [sets,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  unfold mean
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  simp [sets]

/-- Exact fixed-record miss probability, where T_i is the complement
of the crossing set in colour i. No approximation or replacement
of the sample by independent draws is needed. -/
theorem queried_contained (hπ : Original P.hist π)
    (r : ℕ) (hs : ∀ i k, (S i k).card = r)
    (m : M) (T : (i : I) → Finset (E i)) :
    (∑ k, ∑ h, if ∀ i, result π S h k i ⊆ T i then P.mass h m k else 0) =
      P.marks m * ∏ i, ((T i).card.choose r : ℝ) / ((Fintype.card (E i)).choose r : ℝ) := by
  have eq := queried_event P hπ r hs m (fun i s => s ⊆ T i)
  apply Eq.trans _ (eq.trans ?_)
  · apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro h _
    split <;> simp_all only
  · congr 1
    apply prod_congr rfl
    intro i _
    convert contained (T i) r using 2
    funext s
    split <;> simp_all only

lemma sample_hit {X : Type*} [Fintype X] [DecidableEq X] (x : X) (r : ℕ)
    (h : r ≤ Fintype.card X) :
    mean (sets X r) (fun S => if x ∈ S then 1 else 0) = (r:ℝ) / Fintype.card X := by
  cases r with
  | zero => simp [mean,sets]
  | succ d =>
    have hcard := card_filter_powersetCard_subset {x} univ (d+1) (subset_univ _)
      (by simp)
    simp only [singleton_subset_iff,card_univ,card_singleton,Nat.add_sub_cancel] at hcard
    unfold mean sets
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hcard,card_powersetCard,card_univ]
    have hn : 0 < Fintype.card X := Nat.lt_of_lt_of_le (Nat.succ_pos _) h
    rw [div_eq_div_iff (by exact_mod_cast Nat.choose_ne_zero h)
      (by exact_mod_cast hn.ne')]
    have eq := Nat.add_one_mul_choose_eq (Fintype.card X - 1) d
    rw [Nat.sub_add_cancel hn] at eq
    rw [mul_comm,mul_comm ((d+1:ℕ):ℝ)]
    exact_mod_cast eq

/-- Mark each row by independently permuting its available positions and
taking the image of a fixed block. Distinct witness colours have a
product probability even if the early history selected the witnesses. -/
theorem marks_product {σ : (i : I) → M → Equiv.Perm (E i)}
    (hσ : Original P.marks σ)
    (Z : (i : I) → Finset (E i)) (x : (i : I) → E i) (W : Finset I) :
    (∑ m, if ∀ i ∈ W, x i ∈ (Z i).image (σ i m) then P.marks m else 0) =
      ∏ i ∈ W, ((Z i).card:ℝ) / Fintype.card (E i) := by
  let v := fun (i : I) (τ : Equiv.Perm (E i)) =>
    if i ∈ W then (if x i ∈ (Z i).image τ then (1:ℝ) else 0) else 1
  apply Eq.trans _ ((hσ v).trans ?_)
  · apply sum_congr rfl
    intro m _
    split
    · next hm =>
        have hp : ∀ i, v i (σ i m) = 1 := fun i => by
          by_cases hi : i ∈ W
          · simp only [v,ite_eq_left hi,ite_eq_left (hm i hi)]
          · simp [v,hi]
        simp [hp]
    · next hm =>
        push Not at hm
        obtain ⟨i,hi,hx⟩ := hm
        rw [prod_eq_zero (mem_univ i) (by simp only [v,ite_eq_left hi,ite_eq_right hx]),mul_zero]
  · rw [← prod_subset (subset_univ W)]
    · apply prod_congr rfl
      intro i hi
      simp only [v,ite_eq_left hi]
      exact (image_uniform (Z i) (fun S => if x i ∈ S then 1 else 0)).trans
        (sample_hit (x i) _ (card_le_univ _))
    · intro i _ hi
      simp only [v,ite_eq_right hi,mean,sum_const,nsmul_eq_mul,mul_one,card_univ]
      exact div_self (by exact_mod_cast (Fintype.card_pos (α:=Equiv.Perm (E i))).ne')

/-- From j distinct rival colours per witness, at most c rival choices
per listed entry and a one-row marking probability at most t, recover
the finite small-flat witness estimate. -/
theorem small_witness_bound {Y : Type*}
    {σ : (i : I) → M → Equiv.Perm (E i)} (hσ : Original P.marks σ)
    (Z : (i : I) → Finset (E i)) (x : (i : I) → E i)
    (r j c : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (rate : ∀ i, ((Z i).card : ℝ) / Fintype.card (E i) ≤ t)
    (bad : H → M → K → Prop) (W : H → K → Finset Y)
    (colors : H → K → Y → Finset I)
    (hcard : ∀ h k, (W h k).card ≤ r.choose j * c ^ j)
    (hsize : ∀ h k, ∀ y ∈ W h k, (colors h k y).card = j)
    (cover : ∀ h m k, bad h m k → ∃ y ∈ W h k,
        ∀ i ∈ colors h k y, x i ∈ (Z i).image (σ i m)) :
    (∑ h, ∑ k, ∑ m, if bad h m k then P.mass h m k else 0) ≤
      (r.choose j : ℝ) * ((c : ℝ) * t) ^ j := by
  apply witness_bound P bad W
    (fun h k y m => ∀ i ∈ colors h k y, x i ∈ (Z i).image (σ i m)) cover
  intro h k
  apply count_witnesses _ _ _ _ _ _ ht (hcard h k)
  intro y hy
  apply le_trans _ (show (∏ _i ∈ colors h k y, t) ≤ t^j by rw [prod_const,hsize h k y hy])
  have hh := marks_product P hσ Z x (colors h k y)
  apply le_trans _ (hh.le.trans (prod_le_prod₀ (fun i _ => div_nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun i _ => rate i)))
  apply sum_le_sum
  intro m _
  split <;> simp_all only [le_rfl]

/-- Combine marginal bounds on columns on the original common sample
space. Marginals can come from different conditioning orders. No
independence between columns is required. -/
theorem simultaneous {Ω C : Type*} [Fintype Ω] [Fintype C]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (early : Ω → Prop) (bad : C → Ω → Prop)
    (a : ℝ) (b : C → ℝ)
    (he : (∑ x, if early x then p x else 0) ≤ a)
    (hb : ∀ c, (∑ x, if bad c x then p x else 0) ≤ b c)
    (hsmall : a + ∑ c, b c < 1) :
    ∃ x, 0 < p x ∧ ¬ early x ∧ ∀ c, ¬ bad c x := by
  by_contra! h
  apply hsmall.not_ge
  calc
    1 = ∑ x, p x := hn.symm
    _ ≤ (∑ x, if early x then p x else 0) +
        ∑ c, ∑ x, if bad c x then p x else 0 := by
      rw [sum_comm (s:=(univ : Finset C)),← sum_add_distrib]
      apply sum_le_sum
      intro x _
      have hnn (c : C) (_ : c ∈ univ) : 0 ≤ if bad c x then p x else 0 := by
        split <;> simp [hp]
      by_cases hx : early x
      · rw [ite_eq_left hx]; exact le_add_of_nonneg_right (sum_nonneg hnn)
      rw [ite_eq_right hx,zero_add]
      by_cases hpos : 0 < p x
      · obtain ⟨c,hc⟩ := h x hpos hx
        simpa [hc] using single_le_sum hnn (mem_univ c)
      · exact (le_of_not_gt hpos).trans (sum_nonneg hnn)
    _ ≤ _ := add_le_add he (sum_le_sum fun c _ => hb c)

/-- Unconditional independence of the queried lists across colours.
This averages over all mark patterns, even patterns on which the
earlier stages or a later matching will fail. -/
theorem unconditional (hπ : Original P.hist π)
    (r : ℕ) (hs : ∀ i k, (S i k).card = r)
    (v : (i : I) → Finset (E i) → ℝ) :
    (∑ m, ∑ k, ∑ h, P.mass h m k * ∏ i, v i (result π S h k i)) =
      ∏ i, mean (sets (E i) r) (v i) := by
  rw [sum_congr rfl (fun m _ => queried_lists P hπ r hs m v),← sum_mul,P.normM,one_mul]

/-- Integration against an arbitrary mark statistic. No independence
of the returned sets from the archive of original lists is claimed. -/
theorem marked_tests (hπ : Original P.hist π)
    (r : ℕ) (hs : ∀ i k, (S i k).card = r)
    (v : (i : I) → Finset (E i) → ℝ) (g : M → ℝ) :
    (∑ m, g m * ∑ k, ∑ h, P.mass h m k * ∏ i, v i (result π S h k i)) =
      (∑ m, g m * P.marks m) * ∏ i, mean (sets (E i) r) (v i) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro m _
  rw [queried_lists P hπ r hs m v,mul_assoc]

end RotaSeries.P05.Queries
end
