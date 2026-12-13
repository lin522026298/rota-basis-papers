module
public import RotaSeries.P05.Matching

/-! Finite estimates for splitting and cleaning nearly tight parts.
W counts undirected edge multiplicities, so flow A A counts internal
edges twice. A real kernel lets the same inequalities apply to weights. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Parts
open Finset
variable {V : Type*} [DecidableEq V]

def flow (W : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, W x y

def inside (W : V → V → ℝ) (A : Finset V) : ℝ := flow W A A / 2

def slack (W : V → V → ℝ) (n : ℝ) (A : Finset V) : ℝ :=
  n * ((A.card:ℝ) - 1) - inside W A

structure Graph (W : V → V → ℝ) (K : ℝ) : Prop where
  nn : ∀ x y, 0 ≤ W x y
  symm : ∀ x y, W x y = W y x
  loop : ∀ x, W x x = 0
  cap : ∀ x y, W x y ≤ K

variable {W : V → V → ℝ} {A B C S H X : Finset V} {K n β η : ℝ}

omit [DecidableEq V] in
lemma Graph.rev (h : Graph W K) (A B : Finset V) : flow W A B = flow W B A := by
  rw [flow, flow, sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => h.symm x y

omit [DecidableEq V] in
lemma Graph.mono (h : Graph W K) (h₁ : A ⊆ B) (h₂ : C ⊆ S) :
    flow W A C ≤ flow W B S := by
  apply le_trans (b:=flow W A S)
  · exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg h₂ fun y _ _ => h.nn x y
  exact sum_le_sum_of_subset_of_nonneg h₁ fun x _ _ => sum_nonneg fun y _ => h.nn x y

lemma flow_split (W : V → V → ℝ) (A : Finset V) (h : B ⊆ C) :
    flow W A C = flow W A B + flow W A (C \ B) := by
  rw [flow,flow,flow,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [add_comm, sum_sdiff h]

lemma Graph.inside_split (h : Graph W K) (ha : B ⊆ A) :
    inside W A = inside W B + inside W (A \ B) + flow W B (A \ B) := by
  have h₁ := flow_split W A ha
  rw [h.rev A B,h.rev A (A \ B),flow_split W B ha,flow_split W (A \ B) ha,
    h.rev (A \ B) B] at h₁
  unfold inside
  linarith

omit [DecidableEq V] in
lemma Graph.rectangle (h : Graph W K) (A B : Finset V) :
    flow W A B ≤ A.card * (B.card * K) := by
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, K := sum_le_sum fun x _ => sum_le_sum fun y _ => h.cap x y
    _ = _ := by simp [nsmul_eq_mul]

lemma Graph.internal (h : Graph W K) (A : Finset V) :
    2 * inside W A ≤ K * A.card * ((A.card:ℝ)-1) := by
  have hx (x : V) (hx : x ∈ A) : ∑ y ∈ A, W x y ≤ ((A.card:ℝ)-1)*K := by
    rw [← add_sum_erase A (fun y => W x y) hx,h.loop,zero_add]
    apply le_trans (b:=∑ _y ∈ A.erase x, K) (sum_le_sum fun y _ => h.cap x y)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one]
  unfold inside flow
  have hh := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at hh
  linarith

/-- Every candidate split removes a set of size at least 1.8 n/K. -/
lemma Graph.split_size (h : Graph W K) (hη : η ≤ 1/10) (hn : 0 ≤ n)
    (ht : 2 ≤ B.card) (hb : slack W n B ≤ η*n*((B.card:ℝ)-1)) :
    9*n ≤ 5*K*B.card := by
  have hp : 0 < (B.card:ℝ)-1 := by
    have hu : (2:ℝ) ≤ B.card := by exact_mod_cast ht
    linarith
  apply le_of_mul_le_mul_right _ hp
  unfold slack at hb
  linarith [h.internal B, mul_le_mul_of_nonneg_right hη (mul_nonneg hn hp.le)]

variable [Fintype V]

def cut (W : V → V → ℝ) (A : Finset V) := flow W A (univ \ A)
def vol (W : V → V → ℝ) (A : Finset V) := flow W A univ
def DegreeCap (W : V → V → ℝ) (n β : ℝ) : Prop :=
  ∀ x, ∑ y, W x y ≤ (2+β)*n

omit [DecidableEq V] in
lemma vol_bound (hd : DegreeCap W n β) (A : Finset V) :
    vol W A ≤ (2+β)*n*A.card := by
  apply le_trans (b:=∑ _x ∈ A, (2+β)*n) (sum_le_sum fun x _ => hd x)
  rw [sum_const,nsmul_eq_mul,mul_comm]

lemma cut_eq (W : V → V → ℝ) (A : Finset V) :
    cut W A = vol W A - 2*inside W A := by
  unfold vol cut inside
  linarith [flow_split W A (subset_univ A)]

lemma cut_bound (hd : DegreeCap W n β) (A : Finset V) :
    cut W A ≤ β*n*A.card+2*n+2*slack W n A := by
  rw [cut_eq,slack]
  linarith [vol_bound hd A]

theorem Graph.split_slack (h : Graph W K) (hd : DegreeCap W n β) (ha : B ⊆ A) :
    slack W n (A \ B) ≤ slack W n A + slack W n B + n + β*n*B.card := by
  have he : flow W B (A \ B) ≤ cut W B :=
    h.mono (Subset.refl _) (sdiff_subset_sdiff (subset_univ A) (Subset.refl _))
  unfold slack
  rw [card_sdiff_of_subset ha,Nat.cast_sub (card_le_card ha),h.inside_split ha]
  have hc := cut_bound hd B
  unfold slack at hc
  linarith

lemma Graph.vol_lower (h : Graph W K) (hd : DegreeCap W n β)
    (hV : (Fintype.card V : ℝ) = n+1) (ht : vol W univ = 2*n^2) (hb : 0 ≤ β*n)
    (A : Finset V) :
    2*n*A.card - (2*n+β*n*(n+1)) ≤ vol W A := by
  have hv : vol W univ = vol W A + vol W (univ \ A) := by
    unfold vol
    rw [flow_split W univ (subset_univ A),h.rev univ A,h.rev univ (univ \ A)]
  have hc := vol_bound hd (univ \ A)
  rw [card_sdiff_of_subset (subset_univ A),Nat.cast_sub (card_le_card (subset_univ A)),
    card_univ,hV] at hc
  linarith [mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) A.card)]

lemma Graph.deletion_lower (h : Graph W K) (ha : B ⊆ A) :
    vol W B - inside W B - cut W A ≤ inside W A - inside W (A \ B) := by
  have hc : flow W B (univ \ A) ≤ cut W A := h.mono ha (Subset.refl _)
  rw [h.inside_split ha]
  unfold vol
  rw [flow_split W B (subset_univ A),flow_split W B ha]
  unfold inside
  linarith

/-- Deleting a small set costs more than n per vertex, up to an explicit
error inherited from the outgoing and global degree deficits. -/
theorem Graph.removal_surplus (h : Graph W K) (hd : DegreeCap W n β)
    (hV : (Fintype.card V : ℝ) = n+1) (ht : vol W univ = 2*n^2) (hb : 0 ≤ β*n)
    (ha : B ⊆ A) (hs : inside W B ≤ (1-η)*n*B.card) :
    (1+η)*n*B.card - (2*n+β*n*(n+1)+cut W A) ≤
      inside W A - inside W (A \ B) := by
  linarith [h.deletion_lower ha, h.vol_lower hd hV ht hb B]


def Upper (W : V → V → ℝ) (n η : ℝ) (A : Finset V) : Prop :=
  ∀ X ⊆ A, X.Nonempty → 4*X.card ≤ 3*A.card →
    inside W X ≤ (1-η)*n*((X.card:ℝ)-1)

def Lower (W : V → V → ℝ) (n η : ℝ) (S : Finset V) : Prop :=
  ∀ X ⊆ S, 3*S.card ≤ 4*X.card →
    (1+η)*n*((S.card:ℝ)-X.card) ≤ inside W S - inside W X

def err (W : V → V → ℝ) (n β : ℝ) (A : Finset V) :=
  2*n+β*n*(n+1)+cut W A

omit [Fintype V] [DecidableEq V] in
lemma Upper.weaken (hu : Upper W n η A) (hs : S ⊆ A)
    {κ : ℝ} (hk : κ ≤ η) (hn : 0 ≤ n) : Upper W n κ S := by
  intro X hx hx' ht
  apply (hu X (hx.trans hs) hx' (by have := card_le_card hs; omega)).trans
  have hp : 0 ≤ (X.card:ℝ) - 1 := by
    have he : (1:ℝ) ≤ X.card := by exact_mod_cast (card_pos.mpr hx')
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hn) hp

/-- Maximise a penalised internal edge count over the large subsets.
The maximiser has small complement and slack. Both lower-rank and
higher-rank constraints hold with explicit constants. -/
theorem Graph.trim (h : Graph W K) (hd : DegreeCap W n β)
    (hV : (Fintype.card V : ℝ) = n+1) (ht : vol W univ = 2*n^2)
    (hb : 0 ≤ β*n) (hn : 0 ≤ n) (hη : η ∈ Set.Icc (0:ℝ) 1)
    (hA : A.Nonempty) (hu : Upper W n η A)
    (herr : slack W n A + err W n β A / 3 + η*n ≤ 3/8 * (η*n) * A.card) :
    ∃ S ⊆ A, 3*A.card ≤ 4*S.card ∧
      (3/4)*η*n*((A.card:ℝ)-S.card) ≤ err W n β A ∧
      slack W n S ≤ slack W n A + err W n β A / 3 ∧
      Upper W n (η/5) S ∧ Lower W n (η/5) S := by
  let T := A.powerset.filter (fun X => 3*A.card ≤ 4*X.card)
  let f := fun X : Finset V => inside W X - (1+η/4)*n*X.card
  have hmem : A ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by omega⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image T f ⟨A,hmem⟩
  obtain ⟨hs',hsize⟩ := mem_filter.mp hs
  have ha := mem_powerset.mp hs'
  have hv := hmax A hmem
  dsimp [f] at hv
  have ht' := card_le_card ha
  have hpos : 0 ≤ η*n := mul_nonneg hη.1 hn
  have hdif : inside W (A \ S) ≤ (1-η)*n*(A \ S).card := by
    by_cases hne : (A \ S).Nonempty
    · have hu' := hu (A \ S) sdiff_subset hne (by rw [card_sdiff_of_subset ha];omega)
      exact hu'.trans (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (sub_nonneg.mpr hη.2) hn))
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp [inside,flow]
  have dist : (3/4)*η*n*((A.card:ℝ)-S.card) ≤ err W n β A := by
    have hr := h.removal_surplus hd hV ht hb sdiff_subset hdif
    rw [Finset.sdiff_sdiff_eq_self ha,card_sdiff_of_subset ha,Nat.cast_sub ht'] at hr
    unfold err
    linarith
  have hsl : slack W n S ≤ slack W n A + err W n β A / 3 := by
    unfold slack;linarith
  refine ⟨S,ha,hsize,dist,hsl,hu.weaken ha (by linarith [hη.1]) hn,?_⟩
  intro X hx hc
  have hxs : (X.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card hx
  by_cases hlarge : 3*A.card ≤ 4*X.card
  · have hmax' := hmax X (mem_filter.mpr ⟨mem_powerset.mpr (hx.trans ha),hlarge⟩)
    dsimp [f] at hmax'
    linarith [mul_nonneg hpos (sub_nonneg.mpr hxs)]
  have hne : X.Nonempty := card_pos.mp (by have := card_pos.mpr hA; omega)
  have hu' := hu X (hx.trans ha) hne (by omega)
  have hsx : (3:ℝ)*S.card ≤ 4*X.card := by exact_mod_cast hc
  have has : (3:ℝ)*A.card ≤ 4*S.card := by exact_mod_cast hsize
  have hh := hsl.trans (le_sub_iff_add_le.mpr herr)
  unfold slack at hh
  linarith [mul_le_mul_of_nonneg_left hsx hpos,mul_le_mul_of_nonneg_left has hpos,
    mul_nonneg hpos (Nat.cast_nonneg (α:=ℝ) S.card)]

def heavy (W : V → V → ℝ) (S : Finset V) (b : ℝ) :=
  S.filter (fun x => b < ∑ y ∈ univ \ S, W x y)

lemma Graph.heavy_count (h : Graph W K) (S : Finset V) (b : ℝ) :
    (heavy W S b).card * b ≤ cut W S := by
  calc
    _ = ∑ _x ∈ heavy W S b, b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ flow W (heavy W S b) (univ \ S) :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ _ := h.mono (filter_subset _ _) (Subset.refl _)

lemma Graph.trimmed_degree (h : Graph W K) (S : Finset V) (b : ℝ)
    (x : V) (hx : x ∈ S \ heavy W S b) :
    ∑ y ∈ univ \ (S \ heavy W S b), W x y ≤ b + (heavy W S b).card * K := by
  obtain ⟨hs,hh⟩ := mem_sdiff.mp hx
  have he : ∑ y ∈ univ \ S, W x y ≤ b :=
    not_lt.mp (fun hx' => hh (mem_filter.mpr ⟨hs,hx'⟩))
  have hu : univ \ (S \ heavy W S b) ⊆ (univ \ S) ∪ heavy W S b := by
    intro z hz
    simp only [mem_sdiff,mem_union,mem_univ] at hz ⊢
    tauto
  apply le_trans (sum_le_sum_of_subset_of_nonneg hu (fun y _ _ => h.nn x y))
  have hsub : Disjoint (univ \ S) (heavy W S b) := by
    exact disjoint_left.mpr fun y hy hb => (mem_sdiff.mp hy).2 (mem_filter.mp hb).1
  rw [sum_union hsub]
  apply add_le_add he
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=heavy W S b) (fun y _ => h.cap x y))

omit [Fintype V] in
theorem Graph.clean_lower (h : Graph W K) (hl : Lower W n η S)
    (hh : H ⊆ S) {κ : ℝ} (hk : H.card*K ≤ (η-κ)*n) : Lower W n κ (S \ H) := by
  intro X hx hc
  have hv : (S \ H) \ X = S \ (X ∪ H) := by
    ext v; simp only [mem_sdiff,mem_union];tauto
  have hxh : X ∪ H ⊆ S := union_subset (hx.trans sdiff_subset) hh
  have hd : Disjoint X H := disjoint_left.mpr fun x hx' => (mem_sdiff.mp (hx hx')).2
  have hh' : H ⊆ X ∪ H := subset_union_right
  have hx' : (X ∪ H) \ H = X := by
    ext v
    have hn : v ∈ X → v ∉ H := fun hv' => (mem_sdiff.mp (hx hv')).2
    simp only [mem_sdiff,mem_union];tauto
  have hxsize := card_le_card hx
  rw [card_sdiff_of_subset hh] at hc hxsize
  have hll := hl _ hxh (by rw [card_union_of_disjoint hd]; have := card_le_card hh;omega)
  have hfl : flow W H S = flow W H (X ∪ H) + flow W H (S \ (X ∪ H)) := flow_split W H hxh
  rw [flow_split W H hh,flow_split W H hh',hx',← hv] at hfl
  have he := h.rectangle ((S \ H) \ X) H
  rw [h.rev _ H, card_sdiff_of_subset hx,Nat.cast_sub (card_le_card hx)] at he
  rw [card_union_of_disjoint hd,Nat.cast_add,h.inside_split hh,h.inside_split hh',hx'] at hll
  have hm := mul_le_mul_of_nonneg_left hk
    (show 0 ≤ ((S \ H).card:ℝ)-X.card from sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hx)))
  rw [card_sdiff_of_subset hh,Nat.cast_sub (card_le_card hh)] at he hm ⊢
  linarith

end RotaSeries.P05.Parts
