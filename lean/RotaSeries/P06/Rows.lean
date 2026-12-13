module
public import RotaSeries.P06.Profiles

/-! # Restoring labelled rows, and the two-kind case. -/

@[expose] public section
open RotaSeries.Common RotaSeries.Common.FinMatroid Matroid
namespace RotaSeries.P06
variable {α ι : Type*} [DecidableEq α] [Fintype ι] {a b c : ℕ}

/-- Columns indexed by ι take a elements of P, using each member of P
exactly a times. -/
structure Block (P : Finset α) (a : ℕ) (V : ι → Finset α) : Prop where
  sub : ∀ i, V i ⊆ P
  size : ∀ i, (V i).card = a
  count : ∀ x ∈ P, mult V x = a

theorem Block.reindex {κ : Type*} [Fintype κ] {P : Finset α} {V : ι → Finset α}
    (h : Block P a V) (e : κ ≃ ι) : Block P a (V ∘ e) := by
  refine ⟨fun i => h.sub _, fun i => h.size _, fun x hx => ?_⟩
  exact (Equiv.sum_comp e (fun i => if x ∈ V i then 1 else 0)).trans (h.count x hx)

/-- Restore a row of each copy of P, as a bijection from the
columns to P. This includes the case of zero copies. -/
theorem Block.restore {P : Finset α} {V : ι → Finset α} (h : Block P a V)
    (hsize : Fintype.card ι = P.card) :
    ∃ f : Fin a → ι → α,
      (∀ r, Set.BijOn (f r) Set.univ (P : Set α)) ∧
      (∀ i, Set.range (fun r => f r i) = (V i : Set α)) := by
  classical
  by_cases ha : a = 0
  · subst a
    refine ⟨fun r => Fin.elim0 r,fun r => Fin.elim0 r,fun i => ?_⟩
    rw [Finset.card_eq_zero.mp (h.size i)]
    simp
  let m := fun (x : P) i => if x.val ∈ V i then 1 else 0
  have hrow : ∀ x : P, ∑ i, m x i = a := fun x => h.count x x.property
  have hcol : ∀ i, ∑ x : P, m x i = 1*a := by
    intro i
    dsimp only [m]
    rw [Finset.sum_coe_sort P (fun x => if x ∈ V i then 1 else 0)]
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (h.sub i),h.size]
    simp
  obtain ⟨z,hr,hc,hs⟩ := tickets (Nat.pos_of_ne_zero ha) m (fun _ => 1) hrow hcol
  have hex : ∀ r i, ∃ x : P, z r x i ≠ 0 := by
    intro r i
    by_contra! hn
    have := hc r i
    simp [hn] at this
  choose f hf using hex
  have hun (r : Fin a) (i : ι) (x : P) (hx : z r x i ≠ 0) : f r i = x := by
    by_contra hne
    have hle : z r (f r i) i + z r x i ≤ ∑ y, z r y i := by
      have hl := Finset.sum_le_sum_of_subset (f := fun y => z r y i)
        (Finset.subset_univ ({f r i,x} : Finset P))
      simpa [hne] using hl
    rw [hc] at hle
    have := hf r i
    omega
  have hinj (r : Fin a) : Function.Injective (f r) := by
    intro i j hij
    by_contra hne
    have hle : z r (f r j) i + z r (f r j) j ≤ ∑ k, z r (f r j) k := by
      have hl := Finset.sum_le_sum_of_subset (f := fun k => z r (f r j) k)
        (Finset.subset_univ ({i,j} : Finset ι))
      simpa [hne] using hl
    rw [hr] at hle
    have hi := hf r i
    rw [hij] at hi
    have hj := hf r j
    omega
  refine ⟨fun r i => (f r i).val, fun r => ?_, fun i => ?_⟩
  · have hb := (Fintype.bijective_iff_injective_and_card (f r)).mpr
      ⟨hinj r, by simpa using hsize⟩
    refine ⟨fun i _ => (f r i).property, fun i _ j _ hij =>
      hinj r (Subtype.ext hij), fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hb.2 (⟨x,hx⟩ : P)
    exact ⟨i,Set.mem_univ _,congrArg Subtype.val hi⟩
  · ext x
    constructor
    · rintro ⟨r,rfl⟩
      by_contra hn
      have hz := hs (f r i) i
      have hx : (f r i).val ∉ V i := hn
      simp only [m,hx,ite_false] at hz
      exact hf r i ((Finset.sum_eq_zero_iff.mp hz) _ (Finset.mem_univ _))
    · intro hx
      let y : P := ⟨x,h.sub i hx⟩
      have hup : ∃ r, z r y i ≠ 0 := by
        by_contra! hc'
        have hsy := hs y i
        have hx' : y.val ∈ V i := hx
        simp [hc',m,hx'] at hsy
      obtain ⟨r,hr'⟩ := hup
      exact ⟨r,congrArg Subtype.val (hun r i y hr')⟩

variable {M : Matroid α} [M.Finite] {P Q X : Finset α} {n : ℕ}

/-- Complete any partition into a uniform family of subsets of Q, independent
of how the repeated copies were chosen. -/
theorem two_blocks (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hd : Disjoint Q P) (hn : rank M = n) (hn' : 0 < n) (hab : a+b=n) :
    ∃ F G : Fin n → Finset α, Block P a F ∧ Block Q b G ∧
      ∀ j, M.IsBase ((F j : Set α) ∪ (G j : Set α)) := by
  have hcard := (card_eq_rank_of_isBase hQ).trans hn
  obtain ⟨_,G,_,hs,_,hc,_,hm⟩ := nested_profiles Q hn' (a := b) (b := b)
    le_rfl (by omega) (fun _ => b) (fun _ => b)
      (fun _ _ => le_rfl) (fun _ _ => by omega)
      (by simp [hcard,mul_comm]) (by simp [hcard,mul_comm])
  obtain ⟨F,hFP,hmF,hb⟩ := cover_complete hQ hP hd hs (s := b) (c := a)
    (by omega) hm
  refine ⟨F,G,⟨hFP,?_,hmF⟩,⟨hs,hc,hm⟩,hb⟩
  intro j
  have hbj : M.IsBase ((F j ∪ G j : Finset α) : Set α) := by simpa using hb j
  have hj := card_eq_rank_of_isBase hbj
  rw [Finset.card_union_of_disjoint ((hd.symm.mono_left (hFP j)).mono_right (hs j)),
    hc, hn] at hj
  omega

/-- The two-kind array. Input elements are labelled to separate the two
kinds, as in Section 2. -/
theorem two_kinds (hP : M.IsBase (P : Set α)) (hQ : M.IsBase (Q : Set α))
    (hd : Disjoint Q P) (hn : rank M = n) (hn' : 0 < n) (hab : a+b=n) :
    ∃ (f : Fin a → Fin n → α) (g : Fin b → Fin n → α),
      (∀ r, Set.BijOn (f r) Set.univ (P : Set α)) ∧
      (∀ r, Set.BijOn (g r) Set.univ (Q : Set α)) ∧
      ∀ j, M.IsBase (Set.range (fun r => f r j) ∪ Set.range (fun r => g r j)) := by
  obtain ⟨F,G,hF,hG,hb⟩ := two_blocks hP hQ hd hn hn' hab
  obtain ⟨f,hf,cf⟩ := hF.restore (by rw [card_eq_rank_of_isBase hP, hn,Fintype.card_fin])
  obtain ⟨g,hg,cg⟩ := hG.restore (by rw [card_eq_rank_of_isBase hQ, hn,Fintype.card_fin])
  exact ⟨f,g,hf,hg,fun j => by rw [cf,cg];exact hb j⟩

end RotaSeries.P06
