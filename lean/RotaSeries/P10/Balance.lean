module
public import RotaSeries.P10.Quotas
public import RotaSeries.Common.MatroidPolytope

/-! Joint partitions for two systems of laminar constraints.
The proof uses matroid intersection on the two families of removable bases. -/
@[expose] public section
namespace RotaSeries.P10

open Finset RotaSeries.Common RotaSeries.Common.FinMatroid
variable {α : Type*} [DecidableEq α]
variable {E S : Finset α} {L : Finset (Finset α)} {lo hi : Finset α → ℕ}
variable {F G : Finset α → Prop}

theorem matroid_of_exchange (hex : Exchanges F) (hne : ∃ B, F B)
    (hs : ∀ B, F B → B ⊆ S) :
    ∃ M : Matroid α, M.E = (S : Set α) ∧
      ∀ B, M.IsBase B ↔ ∃ P, F P ∧ (P : Set α) = B := by
  classical
  let base := fun B : Set α => ∃ P, F P ∧ (P : Set α) = B
  obtain ⟨B,hB⟩ := hne
  have he : Matroid.ExchangeProperty base := by
    rintro _ _ ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩ x hx
    obtain ⟨y,hy,hyp,hr⟩ := hex P Q hP hQ x hx.1 hx.2
    refine ⟨y,⟨hy,hyp⟩,_,hr,?_⟩
    rw [coe_insert,coe_erase]
  have hsub : ∀ B, base B → B ⊆ (S : Set α) := by
    rintro _ ⟨P,hP,rfl⟩
    exact coe_subset.mpr (hs P hP)
  exact ⟨Matroid.ofExistsFiniteIsBase S base
    ⟨B,⟨B,hB,rfl⟩,B.finite_toSet⟩ he hsub,rfl,fun _ => Iff.rfl⟩

/-- Every part can be brought to the front without changing the inventory. -/
lemma move_front {m : ℕ} {P B : Finset α} (hp : P ⊆ S) (hf : F P)
    (hb : Removable F m (S \ P) B) : Removable F (m+1) S B := by
  obtain ⟨hsub,hb,hr⟩ := hb
  refine ⟨hsub.trans sdiff_subset,hb,P,?_,hf,?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨hp hx, fun h => (mem_sdiff.mp (hsub h)).2 hx⟩
  · have eq : (S \ B) \ P = (S \ P) \ B := by
      ext e; simp only [mem_sdiff]; tauto
    rw [eq]; exact hr

/-- A double count in any ordered partition. -/
lemma total_bound {m : ℕ} (h : Packs F (m+1) S) (U : Finset α) (l u : ℕ)
    (ht : ∀ P, Removable F m S P → l ≤ (P ∩ U).card ∧ (P ∩ U).card ≤ u) :
    l*(m+1) ≤ (S ∩ U).card ∧ (S ∩ U).card ≤ u*(m+1) := by
  induction m generalizing S with
  | zero =>
    obtain ⟨P,hp,hf,hr⟩ := h
    have b := ht P ⟨hp,hf,hr⟩
    change S \ P = ∅ at hr
    have he := split_count hp U
    rw [hr,empty_inter,card_empty,zero_add] at he
    simpa [← he] using b
  | succ m ih =>
    obtain ⟨P,hp,hf,hr⟩ := h
    have a := ht P ⟨hp,hf,hr⟩
    have b := ih hr (fun B hb => ht B (move_front hp hf hb))
    rw [Nat.mul_succ l (m+1),Nat.mul_succ u (m+1),← split_count hp U]
    exact ⟨Nat.add_le_add b.1 a.1,Nat.add_le_add b.2 a.2⟩

theorem rank_bound {M : Matroid α} [M.Finite] {m : ℕ} (h : Packs F (m+1) S)
    (hb : ∀ P, Removable F m S P → M.IsBase (P : Set α)) :
    S.card = rank M * (m+1) ∧
    ∀ U : Finset α, (S ∩ U).card ≤ rk M (U : Set α) * (m+1) := by
  constructor
  · have ht := total_bound h S (rank M) (rank M) (fun P hp => by
      rw [inter_eq_left.mpr hp.1,card_eq_rank_of_isBase (hb P hp)]
      exact ⟨le_rfl,le_rfl⟩)
    rw [inter_self] at ht
    exact ht.2.antisymm ht.1
  · intro U
    refine (total_bound h U 0 (rk M (U : Set α)) (fun P hp => ⟨Nat.zero_le _,?_⟩)).2
    have hi := (hb P hp).indep.subset
      (coe_subset.mpr (show P ∩ U ⊆ P from inter_subset_left))
    rw [← rk_eq_card_of_indep hi]
    exact rk_mono (coe_subset.mpr inter_subset_right)

/-- A common removable part exists whenever both removable families
satisfy exchange. Equal ranks follow from counting the same stock. -/
theorem joint_step {m : ℕ} (hf : Packs F (m+1) S) (hg : Packs G (m+1) S)
    (ef : Exchanges (Removable F m S)) (eg : Exchanges (Removable G m S)) :
    ∃ P, Removable F m S P ∧ Removable G m S P := by
  classical
  obtain ⟨M,hM,hbM⟩ := matroid_of_exchange ef (S:=S) (by
    obtain ⟨P,hp,hb,hr⟩ := hf;exact ⟨P,hp,hb,hr⟩) (fun _ h => h.1)
  obtain ⟨N,hN,hbN⟩ := matroid_of_exchange eg (S:=S) (by
    obtain ⟨P,hp,hb,hr⟩ := hg;exact ⟨P,hp,hb,hr⟩) (fun _ h => h.1)
  let : M.Finite := ⟨hM.symm ▸ S.finite_toSet⟩
  let : N.Finite := ⟨hN.symm ▸ S.finite_toSet⟩
  have a := rank_bound (M:=M) hf (fun P h => (hbM _).mpr ⟨P,h,rfl⟩)
  have b := rank_bound (M:=N) hg (fun P h => (hbN _).mpr ⟨P,h,rfl⟩)
  have er := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) (a.1.symm.trans b.1)
  have cut : ∀ A ⊆ M.E, rank M ≤ rk M A + rk N (M.E \ A) := by
    rw [hM]
    intro A hA
    let X := (S.finite_toSet.subset hA).toFinset
    have he : (X : Set α) = A := Set.Finite.coe_toFinset _
    have hXS : X ⊆ S := coe_subset.mp (he.symm ▸ hA)
    have h₁ := a.2 X
    have h₂ := b.2 (S \ X)
    rw [inter_eq_right.mpr hXS,he] at h₁
    rw [inter_eq_right.mpr sdiff_subset,coe_sdiff,he] at h₂
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    rw [← a.1,Nat.add_mul,← card_sdiff_add_card_eq_card hXS,Nat.add_comm]
    exact Nat.add_le_add h₁ h₂
  obtain ⟨P,hp,hq⟩ := (exists_common_isBase_iff M N (hM.trans hN.symm) er).mpr cut
  obtain ⟨B,hb,rfl⟩ := (hbM P).mp hp
  obtain ⟨C,hc,he⟩ := (hbN _).mp hq
  exact ⟨B,hb,coe_injective he ▸ hc⟩


/-- Two laminar systems may have entirely unrelated inclusion trees. -/
theorem joint_packs {K : Finset (Finset α)} {l u : Finset α → ℕ}
    (hl : Nested L) (el : E ∈ L) (fixL : lo E = hi E)
    (hk : Nested K) (ek : E ∈ K) (fixK : l E = u E)
    (hse : S ⊆ E) (m : ℕ)
    (hf : Packs (Feasible L lo hi) m S)
    (hg : Packs (Feasible K l u) m S) :
    Packs (fun B => Feasible L lo hi B ∧ Feasible K l u B) m S := by
  induction m generalizing S with
  | zero => exact (show S = ∅ from hf)
  | succ m ih =>
    obtain ⟨P,⟨hp,hpa,hr⟩,_,hpb,hr'⟩ := joint_step hf hg
      (removable_exchange hl el fixL hse m hf)
      (removable_exchange hk ek fixK hse m hg)
    exact ⟨P,hp,⟨hpa,hpb⟩,ih (sdiff_subset.trans hse) hr hr'⟩

/-- Corollary on simultaneous balance. Each part takes either the floor or
the ceiling of the average from every member of the second family. -/
theorem laminar_balance {K : Finset (Finset α)} {m : ℕ} (hm : 0 < m)
    (hl : Nested L) (el : E ∈ L) (fixL : lo E = hi E)
    (hk : Nested K) (hkE : ∀ U ∈ K, U ⊆ E)
    (hf : Packs (Feasible L lo hi) m E) :
    Packs (fun B => Feasible L lo hi B ∧ ∀ U ∈ K,
      U.card / m ≤ (B ∩ U).card ∧ (B ∩ U).card ≤ (U.card+m-1) / m) m E := by
  classical
  let l := fun U : Finset α => U.card/m
  let u := fun U : Finset α => (U.card+m-1)/m
  have hfix : l E = u E := by
    have he := (pack_iff hl el (Subset.refl E) m).mp hf E el
    rw [inter_self,fixL] at he
    have eq := he.2.antisymm he.1
    dsimp only [l,u]
    rw [eq,Nat.mul_div_cancel _ hm, Nat.add_sub_assoc (by omega : 1 ≤ m),
      Nat.mul_comm (hi E) m, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m-1<m),Nat.add_zero]
  have nest : Nested (insert E K) := by
    intro U hu V hv
    have sub : ∀ W ∈ insert E K, W ⊆ E := fun W h =>
      (mem_insert.mp h).elim (fun e => e.subset) (hkE W)
    rcases mem_insert.mp hu with e|huK
    · exact Or.inr (Or.inl (e.symm ▸ sub V hv))
    rcases mem_insert.mp hv with e|hvK
    · exact Or.inl (e.symm ▸ sub U hu)
    exact hk U huK V hvK
  have hir : ∀ U ∈ insert E K, U ⊆ E := by
    intro U h
    exact (mem_insert.mp h).elim (fun eq => eq.subset) (hkE U)
  have hg : Packs (Feasible (insert E K) l u) m E := by
    rw [pack_iff nest (mem_insert_self _ _) (Subset.refl E)]
    intro U h
    rw [inter_eq_right.mpr (hir U h)]
    refine ⟨Nat.div_mul_le_self _ _,?_⟩
    have h₁ := Nat.mod_add_div (U.card+m-1) m
    have h₂ := Nat.mod_lt (U.card+m-1) hm
    dsimp only [u]; rw [Nat.mul_comm]; omega
  have hp := joint_packs hl el fixL nest (mem_insert_self _ _) hfix (Subset.refl E) m hf hg
  suffices ∀ (j : ℕ) (T : Finset α),
      Packs (fun B => Feasible L lo hi B ∧ Feasible (insert E K) l u B) j T →
      Packs (fun B => Feasible L lo hi B ∧ Feasible K l u B) j T from this m E hp
  intro j
  induction j with
  | zero => exact fun _ h => h
  | succ j ih =>
    rintro T ⟨P,hp',⟨ha,hb⟩,hr⟩
    exact ⟨P,hp',⟨ha,fun U h => hb U (mem_insert_of_mem h)⟩,ih _ hr⟩

end RotaSeries.P10
