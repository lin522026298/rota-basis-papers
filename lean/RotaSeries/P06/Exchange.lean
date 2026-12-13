module
public import RotaSeries.P06.Induction

/-! # The rank-three case. In a hypothetical obstruction, all exchanges
    between the first two rows must be symmetric exchanges. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α : Type*} [DecidableEq α] {P Q X H G : Finset α} {M : Matroid α} [M.Finite]

/-- A failed exchange makes the three selected pairs sufficiently rich
in every contraction, so a third row would complete them. -/
lemma failed_gain {p q : α} (hp : p ∉ H)
    (ha : M.IsBase (↑(insert p H : Finset α) : Set α))
    (hb : M.IsBase (↑(insert q G : Finset α) : Set α))
    (hn : ¬M.IsBase (↑(insert q H : Finset α) : Set α)) (T : Finset α) :
    2 * (rank M - rk M (T : Set α)) ≤
      gain M T H + gain M T G + gain M T {p,q} := by
  have hq : q ∈ M.E := hb.subset_ground (by simp)
  have hc : q ∈ M.closure (H : Set α) := by
    by_contra h
    have hqH : q ∉ H := fun h' => h (M.mem_closure_of_mem' h' hq)
    have hI : M.Indep (H : Set α) :=
      ha.indep.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    apply hn
    apply (isBase_iff_indep_ncard (insert q H : Finset α).finite_toSet).mpr
    constructor
    · rw [Finset.coe_insert]
      exact hI.insert_indep_iff.mpr (Or.inl ⟨hq,h⟩)
    · rw [Set.ncard_coe_finset, ← card_eq_rank_of_isBase ha,
        Finset.card_insert_of_notMem hp, Finset.card_insert_of_notMem hqH]
  let A := (T : Set α) ∪ (H : Set α)
  let B := (T : Set α) ∪ (↑({p,q} : Finset α) : Set α)
  have hs := rk_submod (M := M) (insert q A) B
  have hleft : (T : Set α) ∪ (↑({q} : Finset α) : Set α) ⊆ (insert q A ∩ B) := by
    unfold A B
    simp only [Finset.coe_singleton, Finset.coe_insert]
    intro x
    simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_inter_iff,Set.mem_singleton_iff]
    tauto
  have hright : (↑(insert p H : Finset α) : Set α) ⊆ insert q A ∪ B := by
    unfold A B
    simp only [Finset.coe_singleton, Finset.coe_insert]
    intro x
    simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_singleton_iff]
    tauto
  have h₁ := rk_mono (M := M) hleft
  have h₂ := rk_mono (M := M) hright
  rw [rk_eq_card_of_indep ha.indep, card_eq_rank_of_isBase ha] at h₂
  rw [rk_insert_eq_of_mem_closure (M.closure_mono (show (H : Set α) ⊆ A from
    Set.subset_union_right) hc)] at hs
  have h₃ := gain_single (X := {q}) (Y := G) T (by simpa using hb)
  have h₄ := gain_add M T H
  have h₅ := gain_add M T {p,q}
  have h₆ := gain_add M T {q}
  have h₇ := rk_le_rank (M := M) (T : Set α)
  unfold A B at *
  omega

/-- Three specified singletons form a block when their union has size three. -/
def sing3 (a b c : α) (i : Fin 3) : Finset α :=
  if i = 0 then {a} else if i = 1 then {b} else {c}

lemma sing3_block {a b c : α} (h : P = {a,b,c}) (hc : P.card = 3) :
    Block P 1 (sing3 a b c) := by
  subst P
  have ab : a ≠ b := by rintro rfl; simp at hc; grind
  have ac : a ≠ c := by rintro rfl; simp at hc; grind
  have bc : b ≠ c := by rintro rfl; simp at hc; grind
  refine ⟨fun i => ?_, fun i => ?_, fun x hx => ?_⟩
  · unfold sing3; split_ifs <;> simp
  · unfold sing3; split_ifs <;> simp
  · simp only [mult, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [sing3,ab,ac,bc,ab.symm,ac.symm,bc.symm]

lemma pack3 {a b c d e f : α} (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hX : M.IsBase (X : Set α)) (hpq : Disjoint P Q) (hxp : Disjoint X P)
    (hxq : Disjoint X Q) (h3 : 3 = rank M) (h : P = {a,b,c}) (k : Q = {d,e,f})
    (hg : ∀ T : Finset α, 2 * (rank M - rk M (T : Set α)) ≤
      gain M T {a,d} + gain M T {b,e} + gain M T {c,f}) :
    Packed M P Q X 1 1 1 := by
  apply assemble hP hQ hX hpq hxp hxq h3 (by simp)
    (sing3_block h ((card_eq_rank_of_isBase hP).trans h3.symm))
    (sing3_block k ((card_eq_rank_of_isBase hQ).trans h3.symm))
  intro T _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simpa [sing3,add_assoc] using hg T

lemma third {a b : α} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) (hc : P.card = 3) :
    ∃ c ∈ P, c ≠ a ∧ c ≠ b ∧ P = {a,b,c} := by
  have h : ({a,b} : Finset α).card < P.card := by simp [hab,hc]
  obtain ⟨c,hcP,hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp at hc'
  refine ⟨c,hcP,hc'.1,hc'.2,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab,Ne.symm hc'.1]), Finset.card_insert_of_notMem (by simp [Ne.symm hc'.2]),Finset.card_singleton, hc]

def SymEx (M : Matroid α) (P Q : Finset α) (p q : α) : Prop :=
  M.IsBase (↑(insert q (P.erase p) : Finset α) : Set α) ∧
  M.IsBase (↑(insert p (Q.erase q) : Finset α) : Set α)

lemma switch {p q a b : α} (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hX : M.IsBase (X : Set α)) (hpq : Disjoint P Q) (hxp : Disjoint X P)
    (hxq : Disjoint X Q) (h3 : 3 = rank M) (ns : ¬ Packed M P Q X 1 1 1)
    (hp : p ∈ P) (hq : q ∈ Q) (ha : a ∈ P) (hb : b ∈ Q)
    (hpa : p ≠ a) (hqb : q ≠ b) (he : SymEx M P Q p q) :
    SymEx M P Q a b := by
  obtain ⟨c,hc,cp,ca,hP'⟩ := third hp ha hpa ((card_eq_rank_of_isBase hP).trans h3.symm)
  obtain ⟨d,hd,dq,db,hQ'⟩ := third hq hb hqb ((card_eq_rank_of_isBase hQ).trans h3.symm)
  have hu : insert q (P.erase p) = ({c,a,q} : Finset α) := by
    rw [hP'];ext x;simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton];grind
  have hv : insert p (Q.erase q) = ({d,p,b} : Finset α) := by
    rw [hQ'];ext x;simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton];grind
  have hu' : insert b (P.erase a) = ({c,p,b} : Finset α) := by
    rw [hP'];ext x;simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton];grind
  have hv' : insert a (Q.erase b) = ({d,a,q} : Finset α) := by
    rw [hQ'];ext x;simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton];grind
  unfold SymEx at *
  rw [hu,hv] at he
  rw [hu',hv']
  have e : P = {a,p,c} := hP'.trans (Finset.insert_comm _ _ _)
  have hc' : c ∉ ({a,q} : Finset α) := by simp [ca,show c ≠ q from fun h => Finset.disjoint_left.mp hpq hc (h.symm ▸ hq)]
  have hd' : d ∉ ({p,b} : Finset α) := by simp [db,show d ≠ p from fun h => Finset.disjoint_left.mp hpq.symm hd (h.symm ▸ hp)]
  constructor
  · by_contra hn
    apply ns
    apply pack3 hP hQ hX hpq hxp hxq h3 e hQ'
    intro T
    have h := failed_gain hd' he.2 he.1 hn T
    rwa [Finset.pair_comm d c, add_comm (gain M T {p,b})] at h
  · by_contra hn
    exact ns (pack3 hP hQ hX hpq hxp hxq h3 e hQ' (failed_gain hc' he.1 he.2 hn))

lemma skip_two (a b : α) (h : P.card = 3) : ∃ c ∈ P, a ≠ c ∧ c ≠ b := by
  have hl : ({a,b} : Finset α).card < P.card := by
    by_cases ha : a=b <;> simp [ha,h]
  obtain ⟨c,hc,hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  simp at hc'
  exact ⟨c,hc,Ne.symm hc'.1,hc'.2⟩

theorem force_exchange (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hX : M.IsBase (X : Set α)) (hpq : Disjoint P Q) (hxp : Disjoint X P)
    (hxq : Disjoint X Q) (h3 : 3 = rank M) (ns : ¬ Packed M P Q X 1 1 1)
    {p q : α} (hp : p ∈ P) (hq : q ∈ Q) : SymEx M P Q p q := by
  obtain ⟨z,hz,ha,hb⟩ := symmetric_basis_exchange hP hQ (show p ∈ (P : Set α) from hp)
  have he : SymEx M P Q p z := by
    simp only [SymEx, Finset.coe_insert, Finset.coe_erase]
    exact ⟨ha,hb⟩
  obtain ⟨a,ha',hpa,hap⟩ := skip_two p p ((card_eq_rank_of_isBase hP).trans h3.symm)
  obtain ⟨b,hb',hzb,hbq⟩ := skip_two z q ((card_eq_rank_of_isBase hQ).trans h3.symm)
  exact switch hP hQ hX hpq hxp hxq h3 ns ha' hb' hp hq hap hbq
    (switch hP hQ hX hpq hxp hxq h3 ns hp hz ha' hb' hpa hzb he)

end RotaSeries.P06
