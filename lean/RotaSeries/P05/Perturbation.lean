module
public import RotaSeries.P05.Matching

/-! Conditioning a uniform dense matching on one edge.
The argument uses counting and induction on the active rows. For two possible
partners a and b, switching at their two rows gives an exact bijection outside
the forbidden fibres. Those fibres have small total mass and we can apply
induction to each, except for the unique fibre at the row being tested. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Matching
open Finset
open scoped Classical
variable {I : Type*} [DecidableEq I]

variable {G : I → I → Prop} {S : Finset (Equiv.Perm I)} {A : Finset I} {i j a b y : I}

def edgeSlice (T : Finset (Equiv.Perm I)) (i a : I) : Finset (Equiv.Perm I) := T.filter (fun p => p i = a)

def size (T : Finset (Equiv.Perm I)) : ℝ := T.card
def marginal (T : Finset (Equiv.Perm I)) (i a : I) : ℝ := size (edgeSlice T i a) / size T

omit [DecidableEq I] in
lemma size_pos (hs : S.Nonempty) : 0 < size S := by
  unfold size; exact_mod_cast card_pos.mpr hs

omit [DecidableEq I] in
lemma size_nonneg (T : Finset (Equiv.Perm I)) : 0 ≤ size T := by unfold size; positivity

lemma edgeSlice_mass (T : Finset (Equiv.Perm I)) (i a : I) :
    size (edgeSlice T i a) = size T * marginal T i a := by
  by_cases hs : T.Nonempty
  · rw [marginal, mul_div_cancel₀ _ (size_pos hs).ne']
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [size, edgeSlice]

lemma marginal_mem (T : Finset (Equiv.Perm I)) (i a : I) : marginal T i a ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (size_nonneg _) (size_nonneg _), ?_⟩
  by_cases hs : T.Nonempty
  · apply (div_le_iff₀ (size_pos hs)).mpr
    rw [one_mul]
    unfold size edgeSlice
    exact_mod_cast card_le_card (filter_subset (fun p : Equiv.Perm I => p i = a) T)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [marginal, size]

/-- The unfixed rows are A. Outside A all members agree. -/
structure Residual (G : I → I → Prop) (S : Finset (Equiv.Perm I)) (A : Finset I) : Prop where
  valid : ∀ p ∈ S, ∀ k, G k (p k)
  fixed : ∀ p ∈ S, ∀ q ∈ S, ∀ k, k ∉ A → p k = q k
  closed : ∀ p ∈ S, ∀ i ∈ A, ∀ k ∈ A, G i (p k) → G k (p i) → swing p i k ∈ S

lemma Residual.restrict (h : Residual G S A) (i a : I) :
    Residual G (edgeSlice S i a) (A.erase i) := by
  constructor
  · exact fun p hp => h.valid p (mem_filter.mp hp).1
  · intro p hp q hq k hk
    obtain ⟨hp', ep⟩ := mem_filter.mp hp
    obtain ⟨hq', eq⟩ := mem_filter.mp hq
    by_cases e : k = i
    · subst k; exact ep.trans eq.symm
    exact h.fixed p hp' q hq' k (fun t => hk (mem_erase.mpr ⟨e,t⟩))
  · intro p hp u hu v hv gu gv
    obtain ⟨hp', ep⟩ := mem_filter.mp hp
    obtain ⟨eu, hu'⟩ := mem_erase.mp hu
    obtain ⟨ev, hv'⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨h.closed p hp' u hu' v hv' gu gv, by
      simpa only [swing, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne eu.symm ev.symm] using ep⟩

lemma Residual.active (h : Residual G S A) (hi : i ∈ A)
    (hb : (edgeSlice S i b).Nonempty) {p : Equiv.Perm I} (hp : p ∈ S) {k : I}
    (hk : p k = b) : k ∈ A := by
  obtain ⟨q,hq⟩ := hb
  obtain ⟨hq',eq⟩ := mem_filter.mp hq
  by_contra hn
  have e := q.injective (eq.trans (hk.symm.trans (h.fixed p hp q hq' k hn)))
  exact hn (e ▸ hi)

variable [Fintype I] {d : ℕ}

lemma Residual.initial (G : I → I → Prop) : Residual G (All G) univ := by
  refine ⟨fun p hp => (mem_filter.mp hp).2, fun _ _ _ _ k hn => False.elim (hn (mem_univ k)), ?_⟩
  intro p hp i _ k _ u v
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro z
  change G z (p (Equiv.swap i k z))
  by_cases e : z = i
  · rw [e,Equiv.swap_apply_left];exact u
  by_cases f : z = k
  · rw [f,Equiv.swap_apply_right];exact v
  rw [Equiv.swap_apply_of_ne_of_ne e f]
  exact (mem_filter.mp hp).2 z

lemma Residual.count_bound (h : Residual G S A) (hd : Dense G d)
    (hi : i ∈ A) (a : I) :
    (edgeSlice S i a).card * (A.card - 2*d) ≤ S.card := by
  let s := fun p : Equiv.Perm I => A ∩ choices G p i a
  have cnt (p : Equiv.Perm I) : A.card - 2*d ≤ (s p).card := by
    have h₁ := many G hd p i a
    have h₂ := card_union_add_card_inter A (choices G p i a)
    have h₃ := card_le_univ (A ∪ choices G p i a)
    dsimp [s]; omega
  apply (count (T:=edgeSlice S i a) s cnt).trans
  apply card_le_card_of_injOn (fun u => swing u.1 i u.2)
  · rintro ⟨p,k⟩ hp
    obtain ⟨ha,hk⟩ := mem_sigma.mp hp
    obtain ⟨hb,hx⟩ := mem_filter.mp ha
    obtain ⟨hk',hc⟩ := mem_inter.mp hk
    obtain ⟨hu,hv⟩ := (mem_filter.mp hc).2
    exact h.closed p hb i hi k hk' hu (hx.symm ▸ hv)
  · rintro ⟨p,k⟩ hp ⟨q,l⟩ hq e
    change swing p i k = swing q i l at e
    have u : p i = a := (mem_filter.mp (mem_sigma.mp hp).1).2
    have v : q i = a := (mem_filter.mp (mem_sigma.mp hq).1).2
    have kl : k = l := (swing p i k).injective (by
      calc
        _ = a := by simp [swing,u]
        _ = _ := by rw [e]; simp [swing,v])
    subst l
    have pq := congrArg (fun z => swing z i k) e
    simp only [cancel] at pq
    subst q
    rfl


lemma Residual.bound (h : Residual G S A) (hd : Dense G d) (hi : i ∈ A)
    {c : ℝ} (hc : 0 ≤ c) (hbound : 1 ≤ (↑(A.card - 2*d : ℕ) : ℝ) * c) (a : I) :
    marginal S i a ≤ c := by
  by_cases hs : S.Nonempty
  · have hu : size (edgeSlice S i a) * (↑(A.card - 2*d : ℕ) : ℝ) ≤ size S := by
      unfold size; exact_mod_cast h.count_bound hd hi a
    apply (div_le_iff₀ (size_pos hs)).mpr
    calc
      _ ≤ size (edgeSlice S i a) * ((↑(A.card - 2*d : ℕ) : ℝ) * c) :=
        le_mul_of_one_le_right (size_nonneg _) hbound
      _ ≤ _ := by rw [← mul_assoc,mul_comm c]; exact mul_le_mul_of_nonneg_right hu hc
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simpa only [marginal, size, card_empty, Nat.cast_zero, div_zero]

omit [Fintype I] in
lemma partition_size (T : Finset (Equiv.Perm I)) (f : Equiv.Perm I → I) (B : Finset I) :
    size (T.filter (fun p => f p ∉ B)) +
      ∑ k ∈ B, size (T.filter (fun p => f p = k)) = size T := by
  unfold size
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, add_comm, ← Nat.cast_add,
    card_filter_add_card_filter_not]

omit [Fintype I] in
lemma partition_target (T : Finset (Equiv.Perm I)) (f : Equiv.Perm I → I) (B : Finset I)
    (j y : I) :
    size (edgeSlice (T.filter (fun p => f p ∉ B)) j y) +
      ∑ k ∈ B, size (edgeSlice (T.filter (fun p => f p = k)) j y) =
        size (edgeSlice T j y) := by
  have aux (P : Equiv.Perm I → Prop) [DecidablePred P] :
      edgeSlice (T.filter P) j y = (edgeSlice T j y).filter P := by
    ext p; simp only [edgeSlice,mem_filter]; tauto
  simp_rw [aux]
  exact partition_size (edgeSlice T j y) f B

omit [Fintype I] in
lemma sum_dist (B : Finset I) (T : I → Finset (Equiv.Perm I))
    (j y k₀ : I) (v c e : ℝ) (he : 0 ≤ e)
    (hf : ∀ k ∈ B, (T k).Nonempty →
      |marginal (T k) j y - v| ≤ c + if k = k₀ then e else 0) :
    |(∑ k ∈ B, size (edgeSlice (T k) j y)) - (∑ k ∈ B, size (T k)) * v| ≤
      (∑ k ∈ B, size (T k)) * c + size (T k₀) * e := by
  rw [sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ B, (size (T k) * c + if k = k₀ then size (T k₀) * e else 0) := by
      refine sum_le_sum fun k hk => ?_
      by_cases h : (T k).Nonempty
      · rw [edgeSlice_mass,← mul_sub,abs_mul,abs_of_nonneg (size_nonneg _)]
        apply (mul_le_mul_of_nonneg_left (hf k hk h) (size_nonneg _)).trans
        by_cases e' : k = k₀ <;> simp [e',mul_add]
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp only [edgeSlice,filter_empty,size,card_empty,Nat.cast_zero,zero_mul,
          sub_zero,abs_zero,zero_add]
        split <;> positivity
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      simp only [sum_ite_eq']
      split
      · exact le_rfl
      · exact add_le_add le_rfl (mul_nonneg (size_nonneg _) he)

def forbidden (G : I → I → Prop) (a : I) : Finset I :=
  univ.filter (fun k => ¬ G k a)

def good (G : I → I → Prop) (S : Finset (Equiv.Perm I)) (i a b : I) :=
  (edgeSlice S i a).filter (fun p => p.symm b ∉ forbidden G a)

lemma good_iff {p : Equiv.Perm I} :
    p ∈ good G S i a b ↔ p ∈ S ∧ p i = a ∧ G (p.symm b) a := by
  simp [good,edgeSlice,forbidden,and_assoc]

def flip (i b : I) (p : Equiv.Perm I) := swing p i (p.symm b)

omit [Fintype I] in
lemma flip_partner (i b : I) (p : Equiv.Perm I) : flip i b p i = b := by
  simp [flip,swing]

omit [Fintype I] in
lemma flip_inv (i b : I) (p : Equiv.Perm I) (e : p i = a) :
    (flip i b p).symm a = p.symm b := by
  apply (flip i b p).injective
  simp [flip,swing,e]

lemma Residual.flip_good (h : Residual G S A) (hi : i ∈ A)
    (hb : (edgeSlice S i b).Nonempty) {p : Equiv.Perm I} (hp : p ∈ good G S i a b) :
    flip i b p ∈ good G S i b a := by
  obtain ⟨hp',ha,hk⟩ := good_iff.mp hp
  obtain ⟨q,hq⟩ := hb
  obtain ⟨hq',eq⟩ := mem_filter.mp hq
  have gb := h.valid q hq' i
  rw [eq] at gb
  have hk' := h.active hi ⟨q,hq⟩ hp' (p.apply_symm_apply b)
  refine good_iff.mpr ⟨h.closed p hp' i hi _ hk' (by simpa) (by simpa [ha]),flip_partner _ _ _,?_⟩
  rw [flip_inv i b p ha]
  simpa using h.valid p hp' (p.symm b)

omit [Fintype I] in
lemma flip_preserves {p : Equiv.Perm I} (hi : i ≠ j) (hb : b ≠ y) (e : p j = y) :
    flip i b p j = y := by
  have hj : j ≠ p.symm b := by
    intro hj
    apply hb
    rw [← e,hj,p.apply_symm_apply]
  simp [flip,swing,Equiv.swap_apply_of_ne_of_ne hi.symm hj,e]

omit [Fintype I] in
lemma flip_inj {p q : Equiv.Perm I} (hp : p i = a) (hq : q i = a)
    (he : flip i b p = flip i b q) : p = q := by
  have hr (r : Equiv.Perm I) (h : r i = a) : flip i a (flip i b r) = r := by
    unfold flip
    rw [show (swing r i (r.symm b)).symm a = r.symm b from flip_inv i b r h, cancel]
  exact (hr p hp).symm.trans ((congrArg (flip i a) he).trans (hr q hq))


lemma Residual.good_mass_le (h : Residual G S A) (hi : i ∈ A)
    (hb : (edgeSlice S i b).Nonempty) (a : I) :
    size (good G S i a b) ≤ size (good G S i b a) := by
  unfold size
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (flip i b) (fun _ hp => h.flip_good hi hb hp)
  exact fun _ hp _ hq e => flip_inj (good_iff.mp hp).2.1 (good_iff.mp hq).2.1 e

lemma Residual.good_target_le (h : Residual G S A) (hi : i ∈ A)
    (hb : (edgeSlice S i b).Nonempty) (a : I) (hne : i ≠ j) (hby : b ≠ y) :
    size (edgeSlice (good G S i a b) j y) ≤ size (edgeSlice (good G S i b a) j y) := by
  unfold size
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (flip i b)
  · intro p hp
    obtain ⟨hp',e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h.flip_good hi hb hp',flip_preserves hne hby e⟩
  · exact fun _ hp _ hq e => flip_inj (good_iff.mp (mem_filter.mp hp).1).2.1
      (good_iff.mp (mem_filter.mp hq).1).2.1 e

lemma Residual.good_eq (h : Residual G S A) (hi : i ∈ A)
    (ha : (edgeSlice S i a).Nonempty) (hb : (edgeSlice S i b).Nonempty)
    (hne : i ≠ j) (hay : a ≠ y) (hby : b ≠ y) :
    marginal (good G S i a b) j y = marginal (good G S i b a) j y := by
  have m := le_antisymm (h.good_mass_le hi hb a) (h.good_mass_le hi ha b)
  have t := le_antisymm (h.good_target_le hi hb a hne hby) (h.good_target_le hi ha b hne hay)
  rw [marginal,marginal,m,t]

private lemma good_arithmetic {v w g s u t r c : ℝ}
    (hs : 0 < s) (_hc : 0 ≤ c) (hr : 0 ≤ r) (hcc : c*c ≤ 4*r)
    (hu : u ≤ s/10) (hg : g+u=s) (hv : g*w+t=s*v)
    (hd : |t - u*v| ≤ u * (128*r) + s*c*c) :
    |w - v| ≤ 20*r := by
  have hgp : 0 < g := by linarith
  apply le_of_mul_le_mul_left _ hgp
  rw [← abs_of_pos hgp, ← abs_mul, abs_of_pos hgp]
  rw [show g * (w - v) = -(t - u*v) by nlinarith [congrArg (· * v) hg], abs_neg]
  apply hd.trans
  have hh : s*c*c ≤ s*(4*r) := by rw [mul_assoc]; gcongr
  nlinarith [mul_le_mul_of_nonneg_right hu hr,congrArg (· * r) hg]

omit [Fintype I] in
lemma swap_filter (S : Finset (Equiv.Perm I)) (k b : I) :
    S.filter (fun p => p.symm b = k) = edgeSlice S k b := by
  ext p
  simp only [edgeSlice, mem_filter, Equiv.symm_apply_eq, eq_comm (a:=b)]

/-- A bound on the change in a tested marginal under all feasible
one-edge restrictions disjoint from the tested edge. -/
def Stable (S : Finset (Equiv.Perm I)) (A : Finset I) (e : ℝ) : Prop :=
  ∀ ⦃i j a y : I⦄, i ∈ A → j ∈ A → i ≠ j → a ≠ y →
    (edgeSlice S i a).Nonempty → |marginal (edgeSlice S i a) j y - marginal S j y| ≤ e

lemma Residual.good_close (h : Residual G S A) (hd : Dense G d) (hi : i ∈ A) (hj : j ∈ A)
    (hne : i ≠ j) (hby : b ≠ y) (hab : a ≠ b)
    (ha : (edgeSlice S i a).Nonempty) (hb : (edgeSlice S i b).Nonempty)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hbound : 1 ≤ (↑((A.erase i).card - 2*d : ℕ) : ℝ)*c)
    (hdc : (d:ℝ)*c ≤ 1/10) (hcc : c*c ≤ 4*r)
    (ih : Stable (edgeSlice S i a) (A.erase i) (128*r)) :
    |marginal (good G S i a b) j y - marginal (edgeSlice S i a) j y| ≤ 20*r := by
  let T := edgeSlice S i a
  let B := forbidden G a
  have hj' : j ∈ A.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hu := (h.restrict i a).bound hd hj' hc hbound
  have act (k : I) (hk : (edgeSlice T k b).Nonempty) : k ∈ A.erase i := by
    obtain ⟨p,hp⟩ := hk
    obtain ⟨ht,e⟩ := mem_filter.mp hp
    obtain ⟨hs,ea⟩ := mem_filter.mp ht
    exact mem_erase.mpr ⟨fun he => hab (ea.symm.trans (he ▸ e)), h.active hi hb hs e⟩
  have sm : ∑ k ∈ B, size (edgeSlice T k b) ≤ size T/10 := by
    calc
      _ ≤ ∑ _k ∈ B, size T * c := by
        apply sum_le_sum
        intro k _
        by_cases he : (edgeSlice T k b).Nonempty
        · rw [edgeSlice_mass]
          exact mul_le_mul_of_nonneg_left ((h.restrict i a).bound hd (act k he) hc hbound b)
            (size_nonneg _)
        · rw [not_nonempty_iff_eq_empty.mp he]
          exact (show size (∅ : Finset (Equiv.Perm I)) = 0 by simp [size]).le.trans
            (mul_nonneg (size_nonneg _) hc)
      _ = size T * ((B.card:ℝ) * c) := by rw [sum_const,nsmul_eq_mul];ring
      _ ≤ size T * (1/10) := by
        apply mul_le_mul_of_nonneg_left _ (size_nonneg _)
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd.2 a)) hc).trans hdc
      _ = _ := by ring
  have sg := partition_size T (fun p => p.symm b) B
  have st := partition_target T (fun p => p.symm b) B j y
  simp_rw [swap_filter] at sg st
  rw [edgeSlice_mass _ j y, edgeSlice_mass T j y] at st
  refine good_arithmetic (size_pos ha) hc hr hcc sm sg st ?_
  have hx := sum_dist B (fun k => edgeSlice T k b) j y j (marginal T j y) (128*r) c hc
  apply le_trans (hx ?_)
  · apply add_le_add le_rfl
    rw [edgeSlice_mass]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu b) (size_nonneg _)) hc
  intro k _ hk
  by_cases hkj : k = j
  · subst k
    have hem : edgeSlice (edgeSlice T j b) j y = ∅ := by
      ext p
      simp only [edgeSlice, mem_filter, notMem_empty, iff_false]
      exact fun ⟨⟨_,hb'⟩,hy'⟩ => hby (hb'.symm.trans hy')
    have zm : marginal (edgeSlice T j b) j y = 0 := by rw [marginal, hem];simp [size]
    rw [zm,zero_sub,abs_neg,abs_of_nonneg (marginal_mem _ _ _).1,ite_eq_left rfl]
    exact (hu y).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right hkj,add_zero]
  exact ih (act k hk) hj' hkj hby hk


lemma Residual.stable_step (h : Residual G S A) (hd : Dense G d)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hbound : 1 ≤ (↑(A.card - 1 - 2*d : ℕ) : ℝ)*c)
    (hdc : (d:ℝ)*c ≤ 1/10) (hcc : c*c ≤ 4*r)
    (ih : ∀ i ∈ A, ∀ a, Stable (edgeSlice S i a) (A.erase i) (128*r)) :
    Stable S A (64*r) := by
  intro i j a y hi hj hne hay ha
  have hs : S.Nonempty := ha.mono (filter_subset _ _)
  have H₁ : 1 ≤ (↑((A.erase i).card - 2*d : ℕ) : ℝ)*c := by
    rw [card_erase_of_mem hi]
    exact hbound
  have H₂ : 1 ≤ (↑(A.card - 2*d : ℕ) : ℝ)*c := by
    apply hbound.trans
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hc
  let v := marginal (edgeSlice S i a) j y
  have cmp (b : I) (_ : b ∈ univ) (hb : (edgeSlice S i b).Nonempty) :
      |marginal (edgeSlice S i b) j y - v| ≤ 40*r + if b = y then c else 0 := by
    by_cases hby : b = y
    · subst b
      have hem : edgeSlice (edgeSlice S i y) j y = ∅ := by
        ext p
        simp only [edgeSlice,mem_filter,notMem_empty,iff_false]
        exact fun ⟨⟨_,hi'⟩,hj'⟩ => hne (p.injective (hi'.trans hj'.symm))
      have zm : marginal (edgeSlice S i y) j y = 0 := by rw [marginal,hem];simp [size]
      have vh : v ≤ c := (h.restrict i a).bound hd (mem_erase.mpr ⟨hne.symm,hj⟩) hc H₁ y
      rw [zm,zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ v from (marginal_mem _ _ _).1),
        ite_eq_left rfl]
      exact vh.trans (le_add_of_nonneg_left (by positivity))
    rw [ite_eq_right hby,add_zero]
    by_cases hab : a = b
    · subst b; dsimp [v]; rw [sub_self,abs_zero]; positivity
    have ua := h.good_close hd hi hj hne hby hab ha hb hc hr H₁ hdc hcc (ih i hi a)
    have ub := h.good_close hd hi hj hne hay (Ne.symm hab) hb ha hc hr H₁ hdc hcc (ih i hi b)
    rw [h.good_eq hi hb ha hne hby hay, abs_sub_comm] at ub
    apply (abs_sub_le _ (marginal (good G S i a b) j y) _).trans
    exact (add_le_add ub ua).trans (by linarith)
  have H := sum_dist univ (edgeSlice S i) j y y v (40*r) c hc cmp
  have sg := partition_size S (fun p => p i) univ
  have st := partition_target S (fun p => p i) univ j y
  have z : S.filter (fun p => p i ∉ univ) = ∅ := by simp
  have z₁ : size (∅ : Finset (Equiv.Perm I)) = 0 := by simp [size]
  have z₂ : size (edgeSlice (∅ : Finset (Equiv.Perm I)) j y) = 0 := by simp [size,edgeSlice]
  rw [z,z₁,zero_add] at sg
  rw [z,z₂,zero_add] at st
  change (∑ b, size (edgeSlice S i b)) = size S at sg
  change (∑ b, size (edgeSlice (edgeSlice S i b) j y)) = size (edgeSlice S j y) at st
  rw [st,sg,edgeSlice_mass S j y,← mul_sub,abs_mul,abs_of_pos (size_pos hs)] at H
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ (size_pos hs)
  apply H.trans
  have hcc' : size (edgeSlice S i y) * c ≤ size S * (4*r) := by
    rw [edgeSlice_mass, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (h.bound hd hi hc H₂ y) hc).trans hcc) (size_nonneg _)
  nlinarith [mul_nonneg (size_nonneg S) hr]

/-- Induction uses a shifted denominator so that a small residual graph
only needs the trivial estimate. -/
def gap (n d : ℕ) : ℝ := ((n - 12*d : ℕ) : ℝ) + 1

lemma gap_pos (n d : ℕ) : 0 < gap n d := by unfold gap; positivity

private lemma parameters {n d : ℕ} (h : 8 < gap n d) :
    ∃ c r : ℝ, 0 ≤ c ∧ 0 ≤ r ∧
      1 ≤ (↑(n - 1 - 2*d : ℕ) : ℝ) * c ∧
      (d:ℝ)*c ≤ 1/10 ∧ c*c ≤ 4*r ∧
      64/(gap (n-1) d)^2 ≤ 128*r ∧ 64*r = 64/(gap n d)^2 := by
  have hn : 7 < n - 12*d := by
    have hv : (7 : ℝ) < ↑(n - 12*d : ℕ) := by unfold gap at h; linarith
    exact_mod_cast hv
  let m : ℝ := ↑(n - 1 - 2*d : ℕ)
  have hm : 0 < m := by unfold m; exact_mod_cast (show 0 < n - 1 - 2*d by omega)
  have hg := gap_pos n d
  have hp := gap_pos (n-1) d
  have hgm : gap n d ≤ 2*m := by
    unfold gap m; exact_mod_cast (show n-12*d+1 ≤ 2*(n-1-2*d) by omega)
  have hmd : 10*(d:ℝ) ≤ m := by
    unfold m; exact_mod_cast (show 10*d ≤ n-1-2*d by omega)
  have hgp : gap (n-1) d + 1 = gap n d := by
    unfold gap; exact_mod_cast (show n-1-12*d+1+1 = n-12*d+1 by omega)
  refine ⟨1/m,1/(gap n d)^2,by positivity,by positivity,?_,?_,?_,?_,?_⟩
  · rw [mul_one_div,div_self hm.ne']
  · rw [mul_one_div,div_le_div_iff₀ hm (by norm_num : (0:ℝ)<10)];linarith
  · rw [div_mul_div_comm,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (gap n d),mul_nonneg (sub_nonneg.mpr hgm) (show 0 ≤ 2*m + gap n d by positivity)]
  · rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← hgp] at h ⊢
    nlinarith [sq_nonneg (gap (n-1) d - 2)]
  · rw [mul_one_div]

lemma Residual.stable (h : Residual G S A) (hd : Dense G d) :
    Stable S A (64/(gap A.card d)^2) := by
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    by_cases lg : 8 < gap A.card d
    · obtain ⟨c,r,hc,hr,hb,hdc,hcc,hu,hv⟩ := parameters lg
      rw [← hv]
      refine h.stable_step hd hc hr hb hdc hcc ?_
      intro i hi a j k x y hj hk hjk hxy hx
      have hi' := ih (A.erase i) (erase_ssubset hi) (h.restrict i a)
      rw [card_erase_of_mem hi] at hi'
      exact (hi' hj hk hjk hxy hx).trans hu
    intro i j a y _ _ _ _ _
    have hg := gap_pos A.card d
    have hm := marginal_mem (edgeSlice S i a) j y
    have ht := marginal_mem S j y
    have hv : 1 ≤ 64/(gap A.card d)^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp lg)) (show 0 ≤ 8+gap A.card d by positivity)]
    apply le_trans _ hv
    exact abs_sub_le_iff.mpr ⟨by linarith [hm.2,ht.1], by linarith [ht.2,hm.1]⟩

/-- The change in the marginal of a surviving edge is at most 256/t²
when t is the number of vertices on either side and the missing degree is
at most t/24. Conditioning is on the whole fibre of a feasible partner. -/
theorem perturbation (hd : Dense G d) (ht : 24*d ≤ Fintype.card I)
    (hi : i ≠ j) (ha : a ≠ y) (hs : (Through G i a).Nonempty) :
    |marginal (Through G i a) j y - marginal (All G) j y| ≤
      256 / (Fintype.card I : ℝ)^2 := by
  have he := (Residual.initial G).stable hd (mem_univ _) (mem_univ _) hi ha hs
  rw [card_univ] at he
  apply he.trans
  have hg := gap_pos (Fintype.card I) d
  have h : (Fintype.card I : ℝ) ≤ 2 * gap (Fintype.card I) d := by
    unfold gap
    exact_mod_cast (show Fintype.card I ≤ 2 * (Fintype.card I - 12*d + 1) by omega)
  have : Nonempty I := ⟨i⟩
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 2 * gap (Fintype.card I) d + (Fintype.card I : ℝ) by positivity)]



/-- A dense graph has a perfect matching. Improve an arbitrary permutation
until all its pairs are allowed. -/
theorem all_nonempty (hd : Dense G d) (ht : 2*d < Fintype.card I) :
    (All G).Nonempty := by
  let F := fun p : Equiv.Perm I => univ.filter (fun k => G k (p k))
  obtain ⟨p,_,hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm I)) (fun q => (F q).card)
    univ_nonempty
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro i
  by_contra hi
  have hch := many G hd p i (p i)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (choices G p i (p i)).card by omega)
  obtain ⟨u,v⟩ := (mem_filter.mp hk).2
  have h₁ : i ∈ F (swing p i k) := mem_filter.mpr ⟨mem_univ _,by simpa [swing]⟩
  have h₂ : k ∈ F (swing p i k) := mem_filter.mpr ⟨mem_univ _,by simpa [swing]⟩
  apply (not_lt.mpr (hmax (swing p i k) (mem_univ _)))
  apply card_lt_card
  constructor
  · intro j hj
    by_cases hji : j = i
    · exact hji.symm ▸ h₁
    by_cases hjk : j = k
    · exact hjk.symm ▸ h₂
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change G j (p (Equiv.swap i k j))
    rw [Equiv.swap_apply_of_ne_of_ne hji hjk]
    exact (mem_filter.mp hj).2
  · exact fun hh => hi (mem_filter.mp (hh h₁)).2

theorem through_nonempty (hd : Dense G d) (ht : 2*d+1 < Fintype.card I) (ha : G i a) :
    (Through G i a).Nonempty := by
  have hs := card_pos.mpr (all_nonempty hd (by omega))
  have hp := lt_of_lt_of_le (Nat.mul_pos hs (Nat.sub_pos_of_lt ht)) (lower G hd ha)
  exact card_pos.mp (Nat.pos_of_mul_pos_right hp)

theorem perturbation_of_allowed (hd : Dense G d) (ht : 24*d ≤ Fintype.card I)
    (hi : i ≠ j) (ha : a ≠ y) (hg : G i a) :
    |marginal (Through G i a) j y - marginal (All G) j y| ≤
      256 / (Fintype.card I : ℝ)^2 := by
  have hv : 1 < Fintype.card I := Fintype.one_lt_card_iff.mpr ⟨i,j,hi⟩
  exact perturbation hd ht hi ha (through_nonempty hd (by omega) hg)

/-- Explicit relative error in the marginal of an allowed edge. -/
theorem relative_error (hd : Dense G d) (ht : 4*d ≤ Fintype.card I) (ha : G i a) :
    |(Fintype.card I : ℝ) * marginal (All G) i a - 1| ≤
      (4 * (d:ℝ) + 1) / (Fintype.card I : ℝ) := by
  have : Nonempty I := ⟨i⟩
  have hpos : 0 < Fintype.card I := Fintype.card_pos
  have hnt : 2*d < Fintype.card I := by omega
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hpos
  have hs := size_pos (all_nonempty hd hnt)
  let t : ℝ := ↑(Fintype.card I)
  let m := marginal (All G) i a
  have hl : size (All G) * (t - (2*d+1 : ℝ)) ≤ size (edgeSlice (All G) i a) * (t*t) := by
    have u := lower G hd ha
    have he : t - (2*d+1 : ℝ) = ↑(Fintype.card I - (2*d+1) : ℕ) := by
      rw [Nat.cast_sub (by omega : 2*d+1 ≤ Fintype.card I)]
      simp [t]
    rw [he]; unfold size t; change _ ≤ (↑(Through G i a).card : ℝ) * _
    exact_mod_cast u
  have hu : size (edgeSlice (All G) i a) * (t - 2*d) ≤ size (All G) := by
    have he : t - 2*d = ↑(Fintype.card I - 2*d : ℕ) := by
      rw [Nat.cast_sub hnt.le]; simp [t]
    rw [he]; unfold size
    change (↑(Through G i a).card : ℝ) * _ ≤ _
    exact_mod_cast upper G hd i a
  rw [edgeSlice_mass] at hl hu
  have lo : t - (2*d+1 : ℝ) ≤ m * (t*t) := by
    exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hl) hs
  have up : m * (t - 2*d) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hs
    rw [mul_one,← mul_assoc]
    exact hu
  have ht' : 4*(d:ℝ) ≤ t := by unfold t; exact_mod_cast ht
  have h0 : 0 ≤ (d:ℝ) := by positivity
  change |t*m - 1| ≤ (4*(d:ℝ)+1)/t
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ hn]; nlinarith
  · rw [le_div_iff₀ hn]
    have h2 : m*t ≤ 2 := by
      have hm : 0 ≤ m := (marginal_mem _ _ _).1
      nlinarith [mul_le_mul_of_nonneg_left ht' hm]
    nlinarith [mul_le_mul_of_nonneg_right up (le_of_lt hn), mul_le_mul_of_nonneg_right h2 h0]

end RotaSeries.P05.Matching
