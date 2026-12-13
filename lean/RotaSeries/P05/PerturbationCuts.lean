module
public import RotaSeries.P05.PerturbationParts

/-! The two deterministic cut regimes. B is a largest block and X lists
the k remaining blocks. The costs in the perturbation estimates use the
number of vertices outside B, including when B is almost all of S. -/
@[expose] public section
noncomputable section
namespace RotaSeries.P05.Parts
open Finset
variable {V I : Type*} [Fintype I]

def outside (X : I → Finset V) : ℝ := ∑ i, ((X i).card : ℝ)

def crossing (W : V → V → ℝ) (S B : Finset V) (X : I → Finset V) :=
  inside W S - inside W B - ∑ i, inside W (X i)

structure Blocks (S B : Finset V) (X : I → Finset V) : Prop where
  big : B ⊆ S
  pos : B.Nonempty
  sub : ∀ i, X i ⊆ S
  nonempty : ∀ i, (X i).Nonempty
  largest : ∀ i, (X i).card ≤ B.card
  partition : ∀ f : V → ℝ, ∑ x ∈ S, f x = ∑ x ∈ B, f x + ∑ i, ∑ x ∈ X i, f x

variable {S B : Finset V} {X : I → Finset V} {W W' : V → V → ℝ}
variable {κ n K K' ε : ℝ}

lemma Blocks.card (h : Blocks S B X) : (S.card:ℝ) = B.card + outside X := by
  simpa [outside] using h.partition (fun _ => 1)

lemma Blocks.big_lower (h : Blocks S B X) : (1:ℝ) ≤ B.card := by
  exact_mod_cast card_pos.mpr h.pos

lemma Blocks.outside_lower (h : Blocks S B X) : (Fintype.card I : ℝ) ≤ outside X := by
  have h₁ (i : I) : (1:ℝ) ≤ (X i).card := by exact_mod_cast card_pos.mpr (h.nonempty i)
  simpa [outside] using sum_le_sum (s:=univ) (fun i _ => h₁ i)

lemma Blocks.small (h : Blocks S B X) (i : I) : 4*(X i).card ≤ 3*S.card := by
  have hv : ((X i).card:ℝ) ≤ outside X :=
    single_le_sum (f:=fun j => ((X j).card:ℝ)) (fun _ _ => by positivity) (mem_univ i)
  have hr : ((X i).card:ℝ) ≤ B.card := by exact_mod_cast h.largest i
  suffices (4:ℝ)*(X i).card ≤ 3*S.card by exact_mod_cast this
  linarith [h.card,Nat.cast_nonneg (α:=ℝ) S.card]

lemma Blocks.inner_sum (h : Blocks S B X) (hu : Upper W n κ S) :
    ∑ i, inside W (X i) ≤ (1-κ)*n*(outside X - Fintype.card I) := by
  have hsum := sum_le_sum (s:=univ) fun i _ => hu (X i) (h.sub i) (h.nonempty i) (h.small i)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at hsum
  exact hsum

/-- A finite version of the crossing surplus. This is before deleting
exceptional vertices, reweighting and removing occupied colours. -/
theorem Blocks.crossing_lower (h : Blocks S B X) (hu : Upper W n κ S)
    (hl : Lower W n κ S) (hn : 0 ≤ n) (hk : 0 ≤ κ)
    (hr : 2*(Fintype.card I:ℝ) ≤ (S.card:ℝ)-1)
    (hs : slack W n S ≤ κ*n*((S.card:ℝ)-1)/4) :
    n * Fintype.card I + κ*n*outside X/4 ≤ crossing W S B X := by
  have hkn : 0 ≤ κ*n := mul_nonneg hk hn
  have hh := h.inner_sum hu
  have hm := congrArg (fun x : ℝ => n*x) h.card
  have hm' := congrArg (fun x : ℝ => κ*n*x) h.card
  unfold crossing
  by_cases ht : 3*S.card ≤ 4*B.card
  · have ho : 0 ≤ outside X :=
      le_trans (Nat.cast_nonneg _) h.outside_lower
    linarith [hl B h.big ht, mul_nonneg hkn ho,
      mul_le_mul_of_nonneg_left h.outside_lower hkn]
  have hb := hu B h.big h.pos (by omega)
  have hsr : outside X ≤ (S.card:ℝ)-1 := by linarith [h.card,h.big_lower]
  unfold slack at hs
  linarith [mul_le_mul_of_nonneg_left hr hkn, mul_le_mul_of_nonneg_left hsr hkn]

variable [DecidableEq V]

lemma half_cut (W : V → V → ℝ) {A : Finset V} (ha : A ⊆ S) :
    flow W A (S \ A) = flow W A S - 2*inside W A := by
  unfold inside
  linarith [flow_split W A ha]

lemma Blocks.twice_crossing (h : Blocks S B X) (W : V → V → ℝ) :
    2 * crossing W S B X =
      flow W B (S \ B) + ∑ i, flow W (X i) (S \ X i) := by
  have he : flow W S S = flow W B S + ∑ i, flow W (X i) S :=
    h.partition (fun x => ∑ y ∈ S, W x y)
  have hs := sum_congr (s₁:=univ) rfl fun i _ => half_cut W (h.sub i)
  rw [half_cut W h.big,hs,sum_sub_distrib,← mul_sum, crossing]
  have hw : flow W S S = 2 * inside W S := by unfold inside;ring
  linarith

def CutError (W W' : V → V → ℝ) (S : Finset V) (ε : ℝ) : Prop :=
  ∀ A ⊆ S, |flow W' A (S \ A) - flow W A (S \ A)| ≤ ε * A.card

theorem Blocks.crossing_change (h : Blocks S B X) (hw : Graph W K) (hw' : Graph W' K')
    (hc : CutError W W' S ε) :
    |crossing W' S B X - crossing W S B X| ≤ ε * outside X := by
  have hb := hc (S \ B) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self h.big,hw'.rev _ B,hw.rev _ B,
    card_sdiff_of_subset h.big,Nat.cast_sub (card_le_card h.big),h.card,add_sub_cancel_left] at hb
  have hx : |(∑ i, flow W' (X i) (S \ X i)) - ∑ i, flow W (X i) (S \ X i)| ≤ ε * outside X := by
    rw [← sum_sub_distrib,outside,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hc _ (h.sub i))
  have he := add_le_add hb hx
  rw [abs_le] at hb hx ⊢
  constructor <;> linarith [h.twice_crossing W,h.twice_crossing W']

lemma interior_change (hc : CutError W W' S ε) {A : Finset V} (ha : A ⊆ S)
    (hv : |flow W' A S - flow W A S| ≤ ε*A.card) :
    |inside W' A - inside W A| ≤ ε*A.card := by
  have hh := hc A ha
  rw [half_cut W' ha,half_cut W ha,abs_le] at hh
  rw [abs_le] at hv ⊢
  constructor <;> linarith

/-- Internal edge mass over small blocks, measured after perturbation. -/
theorem inner_change_sum (hc : CutError W W' S ε) (hu : Upper W n κ S)
    (ha : ∀ i, X i ⊆ S) (hn : ∀ i, (X i).Nonempty)
    (ht : ∀ i, 4*(X i).card ≤ 3*S.card)
    (hv : ∀ A ⊆ S, |flow W' A S - flow W A S| ≤ ε*A.card) :
    ∑ i, inside W' (X i) ≤
      (1-κ)*n*(outside X - Fintype.card I) + ε*outside X := by
  have hh (i : I) : inside W' (X i) ≤ (1-κ)*n*(((X i).card:ℝ)-1) + ε*(X i).card := by
    have he := (abs_le.mp (interior_change hc (ha i) (hv _ (ha i)))).2
    linarith [hu _ (ha i) (hn i) (ht i)]
  apply le_trans (sum_le_sum (s:=univ) fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one]
  exact le_rfl

end RotaSeries.P05.Parts
