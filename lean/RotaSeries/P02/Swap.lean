module
public import RotaSeries.P02.Mask

/-!
# Pairwise negative correlation by symmetric basis exchanges

We give a finite, algebraic swap-rounding argument. The masses add up
to the number of rows, so their one-coordinate marginals are counts.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {β ι : Type*} [DecidableEq β] [DecidableEq ι]

def inc (A : Finset β) (e : β) : ℝ := if e ∈ A then 1 else 0

lemma inc_nn (A : Finset β) (e : β) : 0 ≤ inc A e := by
  unfold inc
  split <;> simp

def mass (F : Finset (Finset β)) (p f : Finset β → ℝ) : ℝ :=
  ∑ A ∈ F, p A * f A

def HasLaw (F : Finset (Finset β)) (m : ℝ) (x : β → ℝ) : Prop :=
  ∃ p : Finset β → ℝ, (∀ A ∈ F, 0 ≤ p A) ∧ mass F p (fun _ => 1) = m ∧
    (∀ e, mass F p (fun A => inc A e) = x e) ∧
    (∀ e f, e ≠ f → m * mass F p (fun A => inc A e * inc A f) ≤ x e * x f)

variable {F : Finset (Finset β)} {m a : ℝ} {x : β → ℝ}

lemma mass_mix (F : Finset (Finset β)) (p q f : Finset β → ℝ) (a : ℝ) :
    mass F (fun A => (p A + a * q A) / (1 + a)) f =
      (mass F p f + a * mass F q f) / (1 + a) := by
  unfold mass
  rw [mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro A _
  ring

/-- A mean-preserving step along a coordinate difference. The product
of any two distinct coordinates is concave on that line. -/
lemma HasLaw.mix (d : β → ℝ) (ha : 0 ≤ a) (hd : ∀ e f, e ≠ f → d e * d f ≤ 0)
    (hp : HasLaw F m (fun e => x e + a*d e))
    (hq : HasLaw F m (fun e => x e - d e)) : HasLaw F m x := by
  obtain ⟨p,hp0,hp1,hpi,hpij⟩ := hp
  obtain ⟨q,hq0,hq1,hqi,hqij⟩ := hq
  have hpos : 0 < 1 + a := by linarith
  refine ⟨fun A => (p A + a*q A) / (1 + a), ?_, ?_, ?_, ?_⟩
  · exact fun A hA => div_nonneg (add_nonneg (hp0 A hA) (mul_nonneg ha (hq0 A hA))) hpos.le
  · rw [mass_mix,hp1,hq1,div_eq_iff hpos.ne']
    ring
  · intro e
    rw [mass_mix,hpi,hqi,div_eq_iff hpos.ne']
    ring
  · intro e f hef
    rw [mass_mix, ← mul_div_assoc, div_le_iff₀ hpos]
    have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hpos.le) (hd e f hef)
    linarith only [hpij e f hef, mul_le_mul_of_nonneg_left (hqij e f hef) ha, hprod]

noncomputable def basisFamily (M : Matroid β) (D : Finset β) : Finset (Finset β) :=
  D.powerset.filter (fun A => M.IsBase (A : Set β))

@[simp] lemma mem_basisFamily {M : Matroid β} {D A : Finset β} :
    A ∈ basisFamily M D ↔ A ⊆ D ∧ M.IsBase (A : Set β) := by
  simp [basisFamily]

lemma swap_inc {A : Finset β} {u v : β} (hu : u ∈ A) (hv : v ∉ A) (e : β) :
    inc (insert v (A.erase u)) e =
      inc A e + ((if e = v then 1 else 0) - (if e = u then 1 else 0)) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  by_cases he : e = u
  · subst e; simp [inc,hu,huv]
  by_cases hf : e = v
  · subst e; simp [inc,hv,he]
  simp [inc,he,hf]

/-- Merge a basis of mass a with a basis of mass 1. Each branch of the
recursion reduces the number of elements of the first missing in the second. -/
lemma merge_two {M : Matroid β} [M.Finite] {D : Finset β} (ha : 0 ≤ a)
    {z : β → ℝ} (hs : ∀ C ∈ basisFamily M D,
      HasLaw (basisFamily M D) m (fun e => (a + 1)*inc C e + z e))
    {A B : Finset β} (hA : A ∈ basisFamily M D) (hB : B ∈ basisFamily M D) :
    HasLaw (basisFamily M D) m (fun e => a * inc A e + inc B e + z e) := by
  induction h : (A \ B).card using Nat.strong_induction_on generalizing A B with
  | ind k ih =>
    obtain ⟨hAD,hAb⟩ := mem_basisFamily.mp hA
    obtain ⟨hBD,hBb⟩ := mem_basisFamily.mp hB
    have hAc := card_eq_rank_of_isBase hAb
    have hBc := card_eq_rank_of_isBase hBb
    by_cases sub : A ⊆ B
    · have eq := Finset.eq_of_subset_of_card_le sub (hBc.trans hAc.symm).le
      subst B
      convert hs A hA using 1
      funext e
      ring
    obtain ⟨u,huA,huB⟩ := Finset.not_subset.mp sub
    obtain ⟨v,hvB,hA',hB'⟩ := symmetric_basis_exchange hAb hBb (x:=u) huA
    change v ∈ B at hvB
    let A' := insert v (A.erase u)
    let B' := insert u (B.erase v)
    have hA'b : M.IsBase (A' : Set β) := by simpa [A'] using hA'
    have hB'b : M.IsBase (B' : Set β) := by simpa [B'] using hB'
    have hvA : v ∉ A := by
      intro hv
      have hne : v ≠ u := fun h => huB (h ▸ hvB)
      have hc := card_eq_rank_of_isBase hA'b
      rw [show A' = A.erase u by exact insert_eq_of_mem (mem_erase.mpr ⟨hne,hv⟩),
        card_erase_of_mem huA] at hc
      have hu := card_pos.mpr (show A.Nonempty from ⟨u,huA⟩)
      omega
    have hAL : A' ∈ basisFamily M D :=
      mem_basisFamily.mpr ⟨insert_subset (hBD hvB) ((erase_subset _ _).trans hAD), hA'b⟩
    have hBR : B' ∈ basisFamily M D :=
      mem_basisFamily.mpr ⟨insert_subset (hAD huA) ((erase_subset _ _).trans hBD), hB'b⟩
    have hl : A' \ B = (A \ B).erase u := by
      ext e
      simp only [A',mem_sdiff,mem_insert,mem_erase]
      grind
    have hr : A \ B' = (A \ B).erase u := by
      ext e
      simp only [B',mem_sdiff,mem_insert,mem_erase]
      grind
    have lt : ((A \ B).erase u).card < k := h ▸ card_erase_lt_of_mem (mem_sdiff.mpr ⟨huA,huB⟩)
    let d : β → ℝ := fun e => (if e = v then 1 else 0) - (if e = u then 1 else 0)
    apply HasLaw.mix d ha
    · intro e f hef
      unfold d
      split_ifs <;> norm_num <;> grind
    · convert ih _ lt hAL hB (congrArg Finset.card hl) using 1
      funext e
      simp only [A',swap_inc huA hvA,d]
      ring
    · convert ih _ lt hA hBR (congrArg Finset.card hr) using 1
      funext e
      simp only [B',swap_inc hvB huB,d]
      ring

lemma merge_rows {M : Matroid β} [M.Finite] {D : Finset β}
    (B : ι → Finset β) (hB : ∀ i, B i ∈ basisFamily M D)
    (I : Finset ι) {A : Finset β} (hA : A ∈ basisFamily M D) (ha : 0 ≤ a) :
    HasLaw (basisFamily M D) (a + I.card)
      (fun e => a * inc A e + ∑ i ∈ I, inc (B i) e) := by
  induction I using Finset.induction_on generalizing A a with
  | empty =>
    refine ⟨fun C => if C = A then a else 0, fun C _ => by by_cases h : C = A <;> simp [h,ha], ?_, ?_, ?_⟩
    · simp [mass,hA]
    · intro e
      simp [mass,ite_mul,hA]
    · intro e f _
      simp [mass,ite_mul,hA]
      exact le_of_eq (by ring)
  | @insert i I hi ih =>
    simp only [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, sum_insert hi, ← add_assoc]
    apply merge_two ha (z:=fun e => ∑ j ∈ I, inc (B j) e) _ hA (hB i)
    intro C hC
    rw [add_right_comm a _ (1:ℝ)]
    exact ih hC (by linarith)

/-- A finite random basis with prescribed single-coordinate marginals
and pairwise negative correlation, with all masses scaled by n. -/
theorem pairwise_law {M : Matroid β} [M.Finite] {D : Finset β} {n : ℕ}
    (hn : 0 < n) (B : Fin n → Finset β) (hs : ∀ i, B i ⊆ D)
    (hb : ∀ i, M.IsBase (B i : Set β)) :
    HasLaw (basisFamily M D) n (fun e => frequency B e) := by
  have hB : ∀ i, B i ∈ basisFamily M D :=
    fun i => mem_basisFamily.mpr ⟨hs i,hb i⟩
  have h := merge_rows B hB univ (hB ⟨0,hn⟩) (le_refl (0:ℝ))
  simpa [inc,frequency,sum_boole] using h

end RotaSeries.P02
