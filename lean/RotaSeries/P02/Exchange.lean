module
public import RotaSeries.P02.Mask

/-!
# An exchange through one extra element

A proof of Akrami–Liu–Raj–Végh, *Matroids are equitable*, Theorem 1.4
(arXiv:2507.12100). We use Edmonds' partition theorem on two masks.
A failed mask gives a tight set. Cutting the distinguished subset
along that tight set gives two smaller exchange problems.
-/

@[expose] public section
namespace RotaSeries.P02
open RotaSeries.Common RotaSeries.Common.FinMatroid
open Matroid Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
    {B D S E : Finset α}

structure Blocks (M : Matroid α) (E B D : Finset α) : Prop where
  left : M.IsBase (B : Set α)
  right : M.IsBase (D : Set α)
  disj : Disjoint B D
  cover : B ∪ D = E

lemma Blocks.swap (h : Blocks M E B D) : Blocks M E D B :=
  ⟨h.right,h.left,h.disj.symm,(union_comm _ _).trans h.cover⟩

lemma Blocks.count (h : Blocks M E B D) {X : Finset α} (hx : X ⊆ E) :
    (B ∩ X).card + (D ∩ X).card = X.card := by
  rw [← card_union_of_disjoint (h.disj.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right, h.cover, inter_eq_right.mpr hx]

lemma indep_le_rank {A X : Finset α} (ha : M.Indep (A : Set α)) (hs : A ⊆ X) :
    A.card ≤ rk M (X : Set α) := by
  rw [← rk_eq_card_of_indep ha]
  exact rk_mono (coe_subset.mpr hs)

/-- A distinguished element in D outside S augments B minus S.
It can be replaced in D by some element of S. -/
lemma pick_extra (h : Blocks M E B D) (hmore : (D ∩ S).card < (B ∩ S).card) :
    ∃ t ∈ D \ S, ∃ x ∈ B ∩ S,
      M.Indep (↑(insert t (B \ S))) ∧ M.Indep (↑(insert x (D.erase t))) := by
  let A := (B \ S) ∪ (D ∩ S)
  have hA : A.card < B.card := by
    have hcard := card_union_le (B \ S) (D ∩ S)
    have hcount := card_sdiff_add_card_inter B S
    unfold A
    omega
  have hex : ¬ (B : Set α) ⊆ M.closure (A : Set α) := by
    intro he
    have hh := rk_mono (M:=M) he
    rw [rk_eq_card_of_indep h.left.indep,rk_closure] at hh
    exact hA.not_ge (hh.trans (rk_le_card _))
  obtain ⟨x,hxB,hxcl⟩ := Set.not_subset.mp hex
  have hAE : (A : Set α) ⊆ M.E := by
    intro y hy
    rcases mem_union.mp hy with h' | h'
    · exact h.left.subset_ground (mem_sdiff.mp h').1
    · exact h.right.subset_ground (mem_inter.mp h').1
  have hxS : x ∈ S := by
    by_contra hn
    exact hxcl (M.subset_closure _ hAE (mem_union_left _ (mem_sdiff.mpr ⟨hxB,hn⟩)))
  have hxD : x ∉ (D : Set α) := Finset.disjoint_left.mp h.disj hxB
  have hxE := h.left.subset_ground hxB
  have hxC : x ∈ M.closure (D : Set α) := by rwa [h.right.closure_eq]
  have hc := h.right.fundCircuit_isCircuit hxE hxD
  have he : ¬ (M.fundCircuit x (D : Set α) \ {x}) ⊆ M.closure (A : Set α) := by
    intro hsub
    exact hxcl ((M.closure_subset_closure_of_subset_closure hsub)
      (hc.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x (D : Set α))))
  obtain ⟨t,ht,htcl⟩ := Set.not_subset.mp he
  have hne : t ≠ x := ht.2
  have htD : t ∈ D := (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert x _ ht.1)).resolve_left hne
  have htS : t ∉ S := fun hs => htcl
    (M.subset_closure _ hAE (mem_union_right _ (mem_inter.mpr ⟨htD,hs⟩)))
  refine ⟨t,mem_sdiff.mpr ⟨htD,htS⟩,x,mem_inter.mpr ⟨hxB,hxS⟩,?_,?_⟩
  · rw [coe_insert]
    have hI := h.left.indep.subset
      (coe_subset.mpr (show B \ S ⊆ B from sdiff_subset))
    exact hI.insert_indep_iff.mpr (.inl ⟨h.right.subset_ground htD,
      fun hn => htcl (M.closure_subset_closure (coe_subset.mpr (subset_union_left)) hn)⟩)
  · rw [coe_insert,coe_erase,Set.insert_sdiff_singleton_comm hne.symm]
    exact (h.right.indep.mem_fundCircuit_iff hxC hxD).mp ht.1

lemma split_masks (h : Blocks M E B D) (L R : Finset α)
    (hr : ∀ X ⊆ E, X.card ≤ rk M ((X ∩ L : Finset α) : Set α) +
                                rk M ((X ∩ R : Finset α) : Set α)) :
    ∃ B' D', Blocks M E B' D' ∧ B' ⊆ L ∧ D' ⊆ R := by
  let P : Fin 2 → Finset α := fun i => if i = 0 then L else R
  let N := fun i => mask M E (P i)
  have : ∀ i, (N i).Finite := fun i => ⟨E.finite_toSet⟩
  obtain ⟨C,hC,hd,hu⟩ := (edmonds_matroid_partition E N (fun _ => rfl)).mpr (by
    intro X hX
    simpa [Fin.sum_univ_two,N,P,mask_rk M E L hX, mask_rk M E R hX] using hr X hX)
  have hi (i : Fin 2) : M.Indep (C i : Set α) ∧ C i ⊆ P i := by
    have hI := hC i
    simp only [N,mask,restrict_indep_iff,coe_subset] at hI
    exact hI.1
  have hu' : C 0 ∪ C 1 = E := by
    rw [show (univ : Finset (Fin 2)) = {0,1} by decide] at hu
    simpa using hu
  have hd' := hd 0 1 (by decide)
  have hcard : (C 0).card + (C 1).card = rank M + rank M := by
    rw [← card_union_of_disjoint hd',hu',← h.cover,card_union_of_disjoint h.disj,
      card_eq_rank_of_isBase h.left,card_eq_rank_of_isBase h.right]
  have hle (i : Fin 2) : (C i).card ≤ rank M :=
    (indep_le_rank (hi i).1 (Finset.Subset.refl _)).trans (rk_le_rank _)
  have hb (i : Fin 2) : M.IsBase (C i : Set α) := by
    rw [isBase_iff_indep_ncard (C i).finite_toSet, Set.ncard_coe_finset]
    refine ⟨(hi i).1,?_⟩
    have h0 := hle 0
    have h1 := hle 1
    fin_cases i <;> simp <;> omega
  exact ⟨C 0,C 1,⟨hb 0,hb 1,hd',hu'⟩,by simpa [P] using (hi 0).2,by simpa [P] using (hi 1).2⟩

def Exchange (M : Matroid α) (E B D S : Finset α) : Prop :=
  ∃ t ∈ D \ S, ∃ B' D', Blocks M E B' D' ∧ B' ⊆ insert t (B ∪ S) ∧ D' ⊆ (D ∪ S).erase t

/-- A failed exchange identifies a tight cut that splits S. -/
lemma tight_cut (h : Blocks M E B D) (hmore : (D ∩ S).card < (B ∩ S).card)
    (hf : ¬ Exchange M E B D S) :
    ∃ X ⊆ E, (S ∩ X).Nonempty ∧ (S \ X).Nonempty ∧
      rk M ((X ∩ (B ∪ S) : Finset α) : Set α) ≤ (B ∩ X).card ∧
      rk M ((X ∩ (D ∪ S) : Finset α) : Set α) ≤ (D ∩ X).card := by
  obtain ⟨t,ht,x,hx,htI,hxI⟩ := pick_extra h hmore
  obtain ⟨htD,htS⟩ := mem_sdiff.mp ht
  obtain ⟨hxB,hxS⟩ := mem_inter.mp hx
  have htB := Finset.disjoint_left.mp h.disj.symm htD
  have hxD := Finset.disjoint_left.mp h.disj hxB
  let L := insert t (B ∪ S)
  let R := (D ∪ S).erase t
  have he : ¬ ∀ X ⊆ E, X.card ≤ rk M ((X ∩ L : Finset α) : Set α) +
                                rk M ((X ∩ R : Finset α) : Set α) := by
    intro hr
    obtain ⟨B',D',hp,hL,hR⟩ := split_masks h L R hr
    exact hf ⟨t,ht,B',D',hp,hL,hR⟩
  push Not at he
  obtain ⟨X,hX,hlt⟩ := he
  have hsum := h.count hX
  have l : (B ∩ X).card ≤ rk M ((X ∩ L : Finset α) : Set α) := by
    apply indep_le_rank (h.left.indep.subset (coe_subset.mpr inter_subset_left))
    unfold L
    grind
  have r : ((D ∩ X).erase t).card ≤ rk M ((X ∩ R : Finset α) : Set α) := by
    apply indep_le_rank (h.right.indep.subset (coe_subset.mpr ((erase_subset _ _).trans inter_subset_left)))
    unfold R
    grind
  have htX : t ∈ X := by
    by_contra hn
    rw [erase_eq_of_notMem (by simp [hn])] at r
    omega
  have hcard := card_erase_add_one (mem_inter.mpr ⟨htD,htX⟩)
  refine ⟨X,hX,?_,?_,?_,?_⟩
  · by_contra hn
    have hsub : insert t (B ∩ X) ⊆ insert t (B \ S) := by
      intro e he
      rcases mem_insert.mp he with rfl | hy
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,
        fun hs => hn ⟨e,mem_inter.mpr ⟨hs,(mem_inter.mp hy).2⟩⟩⟩)
    have hle := indep_le_rank (htI.subset (coe_subset.mpr hsub))
      (show insert t (B ∩ X) ⊆ X ∩ L by unfold L; grind)
    rw [card_insert_of_notMem (by simp [htB])] at hle
    omega
  · refine ⟨x,mem_sdiff.mpr ⟨hxS,?_⟩⟩
    intro hxX
    have hsub : insert x ((D ∩ X).erase t) ⊆ insert x (D.erase t) := by grind
    have hle := indep_le_rank (hxI.subset (coe_subset.mpr hsub))
      (show insert x ((D ∩ X).erase t) ⊆ X ∩ R by unfold R; grind)
    rw [card_insert_of_notMem (by simp [hxD])] at hle
    omega
  · apply (rk_mono (M:=M) (coe_subset.mpr
      (show X ∩ (B ∪ S) ⊆ X ∩ L by unfold L; grind))).trans
    omega
  · have hm := rk_mono (M:=M) (coe_subset.mpr
      (show X ∩ (D ∪ S) ⊆ insert t (X ∩ R) by unfold R; grind))
    rw [coe_insert] at hm
    exact hm.trans ((rk_insert_le _ _).trans (by omega))


lemma lift_exchange {T B' D' : Finset α} {t : α}
    (h : Blocks M E B' D') (htD : t ∈ D) (htS : t ∉ S) (hsub : T ⊆ S)
    (hb : B' ⊆ insert t (B ∪ T)) (hd : D' ⊆ (D ∪ T).erase t) : Exchange M E B D S := by
  refine ⟨t,mem_sdiff.mpr ⟨htD,htS⟩,B',D',h,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp (hb hy) with rfl | hm
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((union_subset_union (Subset.refl _) hsub) hm)
  · intro y hy
    obtain ⟨hne,hm⟩ := mem_erase.mp (hd hy)
    exact mem_erase.mpr ⟨hne,union_subset_union (Subset.refl _) hsub hm⟩

theorem exchange_through (h : Blocks M E B D) (hmore : (D ∩ S).card < (B ∩ S).card) :
    Exchange M E B D S := by
  induction hh : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_contra hf
    obtain ⟨X,hX,h1,h2,l,r⟩ := tight_cut h hmore hf
    have hcard (U : Finset α) :
        (U ∩ (S \ X)).card + (U ∩ (S ∩ X)).card = (U ∩ S).card := by
      rw [show U ∩ (S \ X) = (U ∩ S) \ X by ext; simp; tauto,
        ← inter_assoc, card_sdiff_add_card_inter]
    have hB := hcard B
    have hD := hcard D
    have hS := card_sdiff_add_card_inter S X
    have h1' := card_pos.mpr h1
    have h2' := card_pos.mpr h2
    by_cases hp : (D ∩ (S ∩ X)).card < (B ∩ (S ∩ X)).card
    · obtain ⟨t,ht,B',D',hb,hb',hd'⟩ := ih _ (by omega : (S ∩ X).card < k) hp rfl
      obtain ⟨htD,hn⟩ := mem_sdiff.mp ht
      by_cases htS : t ∈ S
      · have htX : t ∉ X := fun hh => hn (mem_inter.mpr ⟨htS,hh⟩)
        have hsub : D' \ X ⊆ (D \ X).erase t := by
          intro y hy
          obtain ⟨hyD,hyX⟩ := mem_sdiff.mp hy
          obtain ⟨hne,hm⟩ := mem_erase.mp (hd' hyD)
          exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨(mem_union.mp hm).resolve_right
            (fun hh => hyX (mem_inter.mp hh).2),hyX⟩⟩
        have hlt := lt_of_le_of_lt (card_le_card hsub)
          (card_erase_lt_of_mem (mem_sdiff.mpr ⟨htD,htX⟩))
        have hle := indep_le_rank
          (hb.right.indep.subset (coe_subset.mpr (show D' ∩ X ⊆ D' from inter_subset_left)))
          (show D' ∩ X ⊆ X ∩ (D ∪ S) by
            intro y hy
            obtain ⟨hyD,hyX⟩ := mem_inter.mp hy
            exact mem_inter.mpr ⟨hyX,union_subset_union (Subset.refl _) inter_subset_left
              (mem_erase.mp (hd' hyD)).2⟩)
        have he := (card_eq_rank_of_isBase hb.right).trans (card_eq_rank_of_isBase h.right).symm
        have hC := card_sdiff_add_card_inter D X
        have hC' := card_sdiff_add_card_inter D' X
        omega
      · exact hf (lift_exchange hb htD htS inter_subset_left hb' hd')
    · have hq : (D ∩ (S \ X)).card < (B ∩ (S \ X)).card := by omega
      obtain ⟨t,ht,B',D',hb,hb',hd'⟩ := ih _ (by omega : (S \ X).card < k) hq rfl
      obtain ⟨htD,hn⟩ := mem_sdiff.mp ht
      by_cases htS : t ∈ S
      · have htX : t ∈ X := by by_contra hn'; exact hn (mem_sdiff.mpr ⟨htS,hn'⟩)
        have htB := Finset.disjoint_left.mp h.disj.symm htD
        have he := h.cover.trans hb.cover.symm
        have hsub : insert t (B ∩ X) ⊆ B' := by
          intro y hy
          have hm : y ∈ B ∪ D := by
            rcases mem_insert.mp hy with rfl | hm
            · exact mem_union_right _ htD
            exact mem_union_left _ (mem_inter.mp hm).1
          rw [he] at hm
          apply (mem_union.mp hm).resolve_right
          intro hD'
          obtain ⟨hne,hu⟩ := mem_erase.mp (hd' hD')
          obtain ⟨hyB,hyX⟩ := mem_inter.mp ((mem_insert.mp hy).resolve_left hne)
          exact (mem_sdiff.mp ((mem_union.mp hu).resolve_left
            (Finset.disjoint_left.mp h.disj hyB))).2 hyX
        have hle := indep_le_rank
          (hb.left.indep.subset (coe_subset.mpr hsub))
          (show insert t (B ∩ X) ⊆ X ∩ (B ∪ S) by
            intro y hy
            rcases mem_insert.mp hy with rfl | hm
            · exact mem_inter.mpr ⟨htX,mem_union_right _ htS⟩
            exact mem_inter.mpr ⟨(mem_inter.mp hm).2,mem_union_left _ (mem_inter.mp hm).1⟩)
        rw [card_insert_of_notMem (by simp [htB])] at hle
        omega
      · exact hf (lift_exchange hb htD htS sdiff_subset hb' hd')

end RotaSeries.P02
