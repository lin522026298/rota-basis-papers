module
public import RotaSeries.P02.Reserve
public import RotaSeries.P02.Intermediate

/-!
# Simultaneous partial array for all infrequent symbols

We assemble the reserve and switching arguments on actual input rows.
The output chooses bases on every column and places every requested
infrequent symbol, without collisions. The frequent symbols are left
to a dense tripartite completion argument.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset Permutations
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {β : Type*} [DecidableEq β] {M : Matroid β} [M.Finite] {n : ℕ}
    {B A : Fin n → Finset β} {D R H : Finset β} {L : Finset (Fin n)}
    {C : Fin n → Finset (Fin n × β)}

def requests (B : Fin n → Finset β) (e : β) : Finset (Fin n) :=
  univ.filter fun i => e ∈ B i

@[simp] lemma requests_mem {e : β} {i : Fin n} : i ∈ requests B e ↔ e ∈ B i := by
  simp [requests]

lemma request_count (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hi : ∀ i, Set.InjOn Prod.snd (C i : Set (Fin n × β)))
    (L : Finset (Fin n)) (e : β) :
    (requests (fun i => (C i).image Prod.snd) e ∩ L).card =
    (fibre (L.biUnion C) Prod.snd e).card := by
  let F := fun i => fibre (C i) Prod.snd e
  have he : fibre (L.biUnion C) Prod.snd e = L.biUnion F := by
    ext x
    simp only [fibre,F,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨i,hi,h⟩,he⟩
      exact ⟨i,hi,h,he⟩
    · rintro ⟨i,hi,h,he⟩
      exact ⟨⟨i,hi,h⟩,he⟩
  have hc (i : Fin n) : (F i).card = if e ∈ (C i).image Prod.snd then 1 else 0 := by
    split
    · rename_i hm
      obtain ⟨x,hx,hxe⟩ := mem_image.mp hm
      have h0 : 0 < (F i).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxe⟩⟩
      have h1 : (F i).card ≤ 1 := by
        apply card_le_one.mpr
        intro x h y h'
        exact hi i (mem_filter.mp h).1 (mem_filter.mp h').1
          ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
      omega
    · rename_i hm
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hm (mem_image.mpr ⟨x,mem_filter.mp hx⟩)
  rw [he,card_biUnion (t:=F) (fun i _ j _ hij => (hd hij).mono (filter_subset _ _) (filter_subset _ _))]
  simp only [hc,sum_boole,Nat.cast_id]
  congr 1
  ext i
  simp [and_comm]

lemma base_image (hn : 0 < n) (hb : ∀ i, M.IsBase (B i : Set β))
    {U : Finset (Fin n × β)}
    (hu : (M.comapOn (stock B : Set (Fin n × β)) Prod.snd).IsBase (U : Set (Fin n × β))) :
    M.IsBase (U.image Prod.snd : Set β) := by
  obtain ⟨hi,hinj,_⟩ := Matroid.comapOn_indep_iff.mp hu.indep
  rw [isBase_iff_indep_ncard (U.image Prod.snd).finite_toSet, Set.ncard_coe_finset,
      card_image_of_injOn hinj,card_eq_rank_of_isBase hu,stock_rank hn B hb,coe_image]
  exact ⟨hi,rfl⟩

lemma requests_perm (hc : ∀ e, (requests B e).card = (requests A e).card) :
    ∃ τ : β → Equiv.Perm (Fin n), ∀ e, (requests B e).image (τ e) = requests A e := by
  let f (e : β) : {x // x ∈ requests B e} ≃ {x // x ∈ requests A e} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe,hc])
  refine ⟨fun e => (f e).extendSubtype,?_⟩
  intro e
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (f e).extendSubtype_mem i hi
  · rw [card_image_of_injective _ (f e).extendSubtype.injective,hc]

lemma placement (hc : ∀ e, (requests B e).card = (requests A e).card)
    (hR : ∀ e ∈ rare B D, (requests A e ∩ L).card = frequency B e)
    (hN : ∀ e ∉ rare B D, ((requests A e ∩ L).card : ℝ) ≤ 0.03 * frequency B e + 1)
    (hcol : ∀ j, (A j ∩ rare B D).card ≤ 1 ∧ kappa B D (A j) ≤ 0.0155) :
    ∃ σ : β → Equiv.Perm (Fin n),
      (∀ e, (requests B e).image (σ e) = requests A e) ∧
      (∀ e ∈ low B D, ∀ f ∈ low B D, ∀ i : Fin n, e ≠ f → e ∈ B i → f ∈ B i →
        σ e i ≠ σ f i) := by
  obtain ⟨τ,hτ⟩ := requests_perm hc
  let block (i j : Fin n) := ∃ e ∈ rare B D, e ∈ B i ∧ τ e i = j
  have hmem (e : β) (i : Fin n) (hi : e ∈ B i) : e ∈ A (τ e i) := by
    apply requests_mem.mp
    rw [← hτ]
    exact mem_image_of_mem _ (requests_mem.mpr hi)
  have hR' : ∀ i j, block i j → j ∈ L := by
    rintro i _ ⟨e,he,hi,rfl⟩
    have heq : requests A e ∩ L = requests A e :=
      Finset.eq_of_subset_of_card_le inter_subset_left
        ((hc e).symm.trans (hR e he).symm).le
    exact (mem_inter.mp (show τ e i ∈ requests A e ∩ L by
      rw [heq]; exact requests_mem.mpr (hmem e i hi))).2
  have hcol' : ∀ i k j, block i j → block k j → i = k := by
    rintro i k j ⟨e,he,hi,hj⟩ ⟨f,hf,hk,hj'⟩
    have heA : e ∈ A j := hj ▸ hmem e i hi
    have hfA : f ∈ A j := hj' ▸ hmem f k hk
    have h := card_le_one.mp (hcol j).1 e (mem_inter.mpr ⟨heA,he⟩) f (mem_inter.mpr ⟨hfA,hf⟩)
    subst f
    exact (τ e).injective (hj.trans hj'.symm)
  let H := low B D \ rare B D
  let I := fun e : ↥H => requests B e.val
  let J := fun e : ↥H => requests A e.val
  have hk : ∀ j, ∑ f ∈ users J j, unitCost I f ≤ 0.0155 := by
    intro j
    have he : A j ∩ H = (users J j).image Subtype.val := by
      ext e
      constructor
      · intro h
        obtain ⟨h1,h2⟩ := mem_inter.mp h
        exact mem_image.mpr ⟨⟨e,h2⟩,mem_filter.mpr ⟨mem_univ _,requests_mem.mpr h1⟩,rfl⟩
      · intro h
        obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨requests_mem.mp (mem_filter.mp hf).2,f.property⟩
    have h := (hcol j).2
    unfold kappa at h
    rw [he,sum_image Subtype.val_injective.injOn] at h
    simp only [one_div] at h
    exact h
  have hlarge (e : ↥H) : 100 ≤ (I e).card := by
    obtain ⟨hl,hr⟩ := mem_sdiff.mp e.property
    change 100 ≤ frequency B e.val
    exact le_of_not_gt (fun hlt => hr (mem_filter.mpr ⟨(mem_filter.mp hl).1,hlt⟩))
  obtain ⟨ρ,hρ,hn,hd⟩ := lemma_inter (I:=I) (J:=J) (fun e => hc e.val) hlarge
    hR' hcol' (fun e => hN e.val (mem_sdiff.mp e.property).2) hk
  let σ := fun e : β => if h : e ∈ H then ρ ⟨e,h⟩ else τ e
  refine ⟨σ,?_,?_⟩
  · intro e
    unfold σ
    split
    · rename_i h
      exact hρ ⟨e,h⟩
    · exact hτ e
  intro e he f hf i hne hei hfi
  unfold σ
  by_cases hr : e ∈ rare B D
  · rw [dite_eq_right (show e ∉ H from fun h => (mem_sdiff.mp h).2 hr)]
    by_cases hs : f ∈ rare B D
    · rw [dite_eq_right (show f ∉ H from fun h => (mem_sdiff.mp h).2 hs)]
      intro eq
      exact hne (card_le_one.mp (hcol (τ f i)).1 e
        (mem_inter.mpr ⟨eq ▸ hmem _ _ hei,hr⟩) f (mem_inter.mpr ⟨hmem _ _ hfi,hs⟩))
    · have hfm : f ∈ H := mem_sdiff.mpr ⟨hf,hs⟩
      rw [dite_eq_left hfm]
      intro eq
      exact hn ⟨f,hfm⟩ i (requests_mem.mpr hfi) ⟨e,hr,hei,eq⟩
  · have hem : e ∈ H := mem_sdiff.mpr ⟨he,hr⟩
    rw [dite_eq_left hem]
    by_cases hs : f ∈ rare B D
    · rw [dite_eq_right (show f ∉ H from fun h => (mem_sdiff.mp h).2 hs)]
      intro eq
      exact hn ⟨e,hem⟩ i (requests_mem.mpr hei) ⟨f,hs,hfi,eq.symm⟩
    · have hfm : f ∈ H := mem_sdiff.mpr ⟨hf,hs⟩
      rw [dite_eq_left hfm]
      exact hd ⟨e,hem⟩ ⟨f,hfm⟩ i (fun h => hne (congrArg Subtype.val h))
        (requests_mem.mpr hei) (requests_mem.mpr hfi)

/-- The conclusion reached at the end of Section 3. All chosen column
requests are bases. The maps send input row labels bijectively to the
corresponding column labels. Their restrictions to infrequent symbols
are pairwise collision-free, even if rare occurrences concentrate in one row. -/
def PartialArray (M : Matroid β) (D : Finset β) (B : Fin n → Finset β) : Prop :=
  ∃ A : Fin n → Finset β, ∃ σ : β → Equiv.Perm (Fin n),
    (∀ i, M.IsBase (A i : Set β)) ∧
    (∀ e, (requests B e).image (σ e) = requests A e) ∧
    (∀ e ∈ low B D, ∀ f ∈ low B D, ∀ i : Fin n, e ≠ f → e ∈ B i → f ∈ B i →
        σ e i ≠ σ f i)

theorem partial_frequency (hn : 1000 ≤ n) (hb : ∀ i, M.IsBase (B i : Set β))
    (hfreq : 10000 * (low B D).card ≤ n) : PartialArray M D B := by
  obtain ⟨J,_,hJ⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=n/50)
    (by simp; omega)
  obtain ⟨C,hC,hd,hu,hR,hN,hcol⟩ := lemma_reserve hn hb hfreq J hJ
  let A := fun i => (C i).image Prod.snd
  have hi : ∀ i, Set.InjOn Prod.snd (C i : Set (Fin n × β)) :=
    fun i => (Matroid.comapOn_indep_iff.mp (hC i).indep).2.1
  have hc (e : β) : (requests B e).card = (requests A e).card := by
    have hh := request_count hd hi univ e
    rw [inter_univ,hu,fibre_stock] at hh
    exact hh.symm
  have hR' : ∀ e ∈ rare B D, (requests A e ∩ J).card = frequency B e :=
    fun e he => (request_count hd hi J e).trans (hR e he)
  have hN' : ∀ e ∉ rare B D, ((requests A e ∩ J).card : ℝ) ≤ 0.03 * frequency B e + 1 := by
    intro e he
    unfold A
    rw [request_count hd hi]
    exact hN e he
  obtain ⟨σ,hσ,hp⟩ := placement hc hR' hN' hcol
  exact ⟨A,σ,fun i => base_image (by omega) hb (hC i),hσ,hp⟩

/-- The same conclusion under the original support hypothesis. -/
theorem partial_support (hn : 1000 ≤ n) (hr : rank M = n)
    (hs : ∀ i, B i ⊆ D) (hb : ∀ i, M.IsBase (B i : Set β))
    (hex : 1000000 * D.card ≤ 1000001 * n) : PartialArray M D B :=
  partial_frequency hn hb (rare_bound (by omega) hs
    (fun i => (card_eq_rank_of_isBase (hb i)).trans hr) hex)

end RotaSeries.P02
