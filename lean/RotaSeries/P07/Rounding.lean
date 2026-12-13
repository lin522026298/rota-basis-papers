module
public import RotaSeries.P02.Swap

/-! Higher joint inclusion bounds for the exchange rounding used in paper 02.
We work with finite laws and real weights. All swap-concave tests hold at
once for the same law. -/
@[expose] public section
namespace RotaSeries.P07.Rounding
open Finset RotaSeries.P02 RotaSeries.Common RotaSeries.Common.FinMatroid
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {β ι : Type*} [DecidableEq β] [DecidableEq ι]

def Cube (x : β → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

structure Step (x y z : β → ℝ) (t : ℝ) (u v : β) : Prop where
  ty : 0 ≤ t
  tz : 0 ≤ 1-t
  ne : u ≠ v
  cy : Cube y
  cz : Cube z
  mean : ∀ i, x i = t*y i + (1-t)*z i
  same : ∀ i, i ≠ u → i ≠ v → y i = z i
  total : y u + y v = z u + z v

def ConcaveTest (f : (β → ℝ) → ℝ) :=
  ∀ x y z t u v, Step x y z t u v → t * f y + (1-t)*f z ≤ f x

def Rounded (F : Finset (Finset β)) (x : β → ℝ) :=
  Cube x ∧ ∃ p : Finset β → ℝ, (∀ A ∈ F, 0 ≤ p A) ∧
    (∑ A ∈ F, p A) = 1 ∧ (∀ i, ∑ A ∈ F, p A * inc A i = x i) ∧
    ∀ f, ConcaveTest f → ∑ A ∈ F, p A * f (inc A) ≤ f x

variable {F : Finset (Finset β)} {x y z : β → ℝ} {t : ℝ} {u v : β}

lemma Step.cube (h : Step x y z t u v) : Cube x := by
  intro i
  rw [h.mean]
  constructor
  · exact add_nonneg (mul_nonneg h.ty (h.cy i).1) (mul_nonneg h.tz (h.cz i).1)
  · nlinarith only [mul_le_mul_of_nonneg_left (h.cy i).2 h.ty,
      mul_le_mul_of_nonneg_left (h.cz i).2 h.tz]

theorem combine (hy : Rounded F y) (hz : Rounded F z)
    (h : Step x y z t u v) : Rounded F x := by
  obtain ⟨_,p,hp,sp,ep,fp⟩ := hy
  obtain ⟨_,q,hq,sq,eq,fq⟩ := hz
  refine ⟨h.cube,fun A => t*p A + (1-t)*q A, fun A hA =>
    add_nonneg (mul_nonneg h.ty (hp A hA)) (mul_nonneg h.tz (hq A hA)), ?_,?_,?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sp,sq]; ring
  · intro i
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ep, eq]
    exact (h.mean i).symm
  · intro f hf
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (fp f hf) h.ty)
      (mul_le_mul_of_nonneg_left (fq f hf) h.tz)).trans (hf _ _ _ _ _ _ h)

lemma leaf {A : Finset β} (h : A ∈ F) : Rounded F (inc A) := by
  refine ⟨fun i => by unfold inc; split <;> simp,
    fun C => if A = C then 1 else 0, fun C _ => by dsimp; split <;> simp, ?_,?_,?_⟩
  · simp [h]
  · intro i; simp [ite_mul,h]
  · intro f _; simp [ite_mul,h]

lemma merge {M : Matroid β} [M.Finite] {D : Finset β} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : β → ℝ} (hs : ∀ C ∈ basisFamily M D,
      Rounded (basisFamily M D) (fun e => (a + b)*inc C e + z e))
    {A B : Finset β} (hA : A ∈ basisFamily M D) (hB : B ∈ basisFamily M D) :
    Rounded (basisFamily M D) (fun e => a * inc A e + b * inc B e + z e) := by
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
    by_cases h : a + b = 0
    · have h1 : a = 0 := by linarith
      have h2 : b = 0 := by linarith
      simpa [h1,h2] using hs A hA
    have hab : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    have hL := ih _ lt hAL hB (congrArg Finset.card hl)
    have hR := ih _ lt hA hBR (congrArg Finset.card hr)
    apply combine hL hR (t := b / (a+b)) (u:=u) (v:=v)
    have huv : u ≠ v := by grind
    refine ⟨div_nonneg hb hab.le, sub_nonneg.mpr ((div_le_iff₀ hab).mpr (by linarith)),
      huv, hL.1, hR.1, ?_, ?_, ?_⟩
    · intro e
      simp only [A',B',swap_inc huA hvA, swap_inc hvB huB]
      field_simp
      ring
    · intro i hi hj
      simp [A',B',swap_inc huA hvA, swap_inc hvB huB,hi,hj]
    · simp only [A',B',swap_inc huA hvA, swap_inc hvB huB,ite_eq_right huv,ite_eq_right huv.symm]
      ring

theorem mixture {M : Matroid β} [M.Finite] {D : Finset β}
    (B : ι → Finset β) (w : ι → ℝ) (I : Finset ι)
    (hB : ∀ i ∈ I, B i ∈ basisFamily M D) (hw : ∀ i ∈ I, 0 ≤ w i)
    {A : Finset β} (hA : A ∈ basisFamily M D) {a : ℝ} (ha : 0 ≤ a)
    (hu : a + ∑ i ∈ I, w i = 1) :
    Rounded (basisFamily M D) (fun e => a * inc A e + ∑ i ∈ I, w i * inc (B i) e) := by
  induction I using Finset.induction_on generalizing A a with
  | empty =>
    simp at hu
    simpa [hu] using leaf hA
  | @insert i I hi ih =>
    rw [sum_insert hi] at hu
    simp only [sum_insert hi, ← add_assoc]
    apply merge ha (hw i (mem_insert_self _ _)) (z:=fun e => ∑ j ∈ I, w j * inc (B j) e)
      _ hA (hB i (mem_insert_self _ _))
    intro C hC
    exact ih (fun j hj => hB j (mem_insert_of_mem hj)) (fun j hj => hw j (mem_insert_of_mem hj))
      hC (add_nonneg ha (hw i (mem_insert_self _ _))) (by linarith)

/-- Every point of a finite matroid base polytope admits one law
simultaneously dominated on every swap-concave test. -/
theorem base_law (M : Matroid β) [M.Finite] (D : Finset β) (hD : M.E = (D : Set β))
    (x : β → ℝ) (hout : ∀ e ∉ D, x e = 0)
    (hx : ∀ A ⊆ D, ∑ e ∈ A, x e ≤ (rk M (A : Set β) : ℝ))
    (ht : ∑ e ∈ D, x e = (rank M : ℝ)) :
    Rounded (basisFamily M D) x := by
  obtain ⟨T,w,_,hB,hw,hs,hm⟩ := edmonds_intersection_caratheodory M M D hD hD rfl x hx hx ht
  have hF : ∀ A ∈ T, A ∈ basisFamily M D := by
    intro A hA
    refine mem_basisFamily.mpr ⟨coe_subset.mp ?_,(hB A hA).1⟩
    rw [← hD]
    exact (hB A hA).1.subset_ground
  obtain ⟨A,ha⟩ : T.Nonempty := by
    by_contra! he
    simp [he] at hs
  have h := mixture id w T hF hw (hF A ha) (le_refl 0) (by simpa)
  convert h using 1
  funext e
  simp only [zero_mul,zero_add,id_eq]
  by_cases he : e ∈ D
  · exact hm e he
  rw [hout e he]
  symm
  apply sum_eq_zero
  intro B hB'
  have hnot : e ∉ B := fun heB => he ((mem_basisFamily.mp (hF B hB')).1 heB)
  simp [inc,hnot]

end
end RotaSeries.P07.Rounding
