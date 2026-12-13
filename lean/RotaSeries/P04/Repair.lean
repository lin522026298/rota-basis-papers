module
public import RotaSeries.P04.Move

/-! # All minimal layouts with a defect have exactly one offending cell. -/
@[expose] public section
namespace RotaSeries.P04.Cuts
open Finset
variable {α : Type*} [DecidableEq α] {m r : ℕ} {col : α → Fin m} {X Y H K J E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b c : α} {A : Cuts α r}

lemma Bad.forces (h : A.Bad X H) (hx : X.card = r) (hk : A.Blocks X K a b) :
    H = K := Classical.byContradiction (fun hne =>
  (Nat.not_lt.mpr hk.high) (h.slack hx hk.mem hne))

/-- Two different violated cuts would admit an exchange reducing both. -/
theorem Best.same (l : A.Best E col C) (hi : A.Bad (C i) H) (hj : A.Bad (C j) K) :
    H = K := by
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    have := hi.slack (l.size _) hj.mem hne
    have := hj.high
    omega
  let U := C i ∩ H
  let V := C j ∩ K
  have uh : A.cap H < U.card := hi.high
  have vk : A.cap K < V.card := hj.high
  have hd : Disjoint (U ∩ K) (V ∩ H) :=
    ((l.disj hij).mono_left (inter_subset_left.trans inter_subset_left)).mono_right
      (inter_subset_left.trans inter_subset_left)
  have hs : (U ∩ K ∪ V ∩ H) ⊆ H ∩ K := by
    intro x hx
    simp only [U,V,mem_union,mem_inter] at hx ⊢
    tauto
  have he := card_le_card hs
  rw [card_union_of_disjoint hd] at he
  obtain ⟨I,hI,f,_,hf,ht⟩ := match_pairs (l.size i) (l.size j) (l.rainbow i) (l.rainbow j)
    (U := U \ K) (V := V \ H) (sdiff_subset.trans inter_subset_left)
    (sdiff_subset.trans inter_subset_left)
  have hp : 0 < I.card := by
    have := A.link _ hi.mem _ hj.mem hne
    have hu := card_sdiff_add_card_inter U K
    have hv := card_sdiff_add_card_inter V H
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hp
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hI ha)
  obtain ⟨h₃,h₄⟩ := mem_sdiff.mp (hf a ha).1
  obtain ⟨hix,hix'⟩ := mem_inter.mp h₁
  obtain ⟨hjx,_⟩ := mem_inter.mp h₃
  obtain ⟨J,hJ⟩ := (l.transfer hij hi hix hjx hix' h₄ (hf a ha).2).1
  exact h₂ ((hj.forces (l.size _) hJ).symm ▸ hJ.enter)

/-- Candidates taking an excess element of H to a column where H is slack. -/
structure Candidate (A : Cuts α r) (col : α → Fin m)
    (X Y H : Finset α) (a b : α) : Prop where
  left : a ∈ X
  right : b ∈ Y
  enter : a ∈ H
  leave : b ∉ H
  possible : Allowed col X Y a b

lemma candidate_of_pair (ha : a ∈ X ∩ H) (hb : b ∈ Y \ H) (h : Allowed col X Y a b) :
    A.Candidate col X Y H a b :=
  ⟨(mem_inter.mp ha).1,(mem_sdiff.mp hb).1,(mem_inter.mp ha).2,(mem_sdiff.mp hb).2,h⟩

lemma Best.blocked (l : A.Best E col C) (hij : i ≠ j)
    (hi : A.Bad (C i) H) (hp : A.Candidate col (C i) (C j) H a b) :
    ∃ K, A.Blocks (C j) K a b :=
  (l.transfer hij hi hp.left hp.right hp.enter hp.leave hp.possible).1

lemma Best.matching (l : A.Best E col C) (hi : A.Bad (C i) H)
    (hs : (C j ∩ H).card ≤ A.cap H) :
    ∃ I : Finset α, ∃ f : α → α, Set.InjOn f (I : Set α) ∧
      (∀ a ∈ I, A.Candidate col (C i) (C j) H a (f a)) ∧
      A.cap H - (C j ∩ H).card < I.card := by
  obtain ⟨I,hI,f,if',hf,ht⟩ := match_pairs (l.size i) (l.size j) (l.rainbow i) (l.rainbow j)
    (U := C i ∩ H) (V := C j \ H) inter_subset_left sdiff_subset
  refine ⟨I,f,if',fun a ha => candidate_of_pair (hI ha) (hf a ha).1 (hf a ha).2,?_⟩
  have := hi.high
  have h' := card_sdiff_add_card_inter (C j) H
  rw [l.size] at h'
  omega

/-- Avoid any two prescribed blockers. A blocker pays for at most
half the slack, whereas the matching is larger than the slack. -/
theorem Best.avoid (l : A.Best E col C) (hij : i ≠ j)
    (hi : A.Bad (C i) H) (hs : (C j ∩ H).card < A.cap H) (U V : Finset α) :
    ∃ a b K, A.Candidate col (C i) (C j) H a b ∧ A.Blocks (C j) K a b ∧ K ≠ U ∧ K ≠ V := by
  classical
  obtain ⟨I,f,if',hf,ht⟩ := l.matching hi hs.le
  let B := fun K => I.filter (fun x => A.Blocks (C j) K x (f x))
  let d := A.cap H - (C j ∩ H).card
  have bound (K : Finset α) : (B K).card ≤ d/2 := by
    by_cases he : B K = ∅
    · simp [he]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    have hk := (mem_filter.mp hx).2
    have hne : H ≠ K := by
      rintro rfl
      exact (not_lt_of_ge hk.high) hs
    have sub : B K ⊆ I := filter_subset _ _
    apply blocker_bound (l.size j) (A.link H hi.mem K hk.mem hne)
      (show (C j ∩ H).card+d=A.cap H by unfold d;omega) hk.high
      (B K) id f Function.injective_id.injOn (if'.mono (coe_subset.mpr sub))
    · intro y hy
      have h := hf y (sub hy)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h.enter,(mem_filter.mp hy).2.enter⟩,
        disjoint_left.mp (l.disj hij) h.left⟩
    · intro y hy
      have h := hf y (sub hy)
      exact mem_sdiff.mpr ⟨h.right,fun hc =>
        (mem_union.mp hc).elim h.leave (mem_filter.mp hy).2.leave⟩
  by_contra hn
  have sub : I ⊆ B U ∪ B V := by
    intro y hy
    obtain ⟨K,hk⟩ := l.blocked hij hi (hf y hy)
    by_cases e : K = U
    · subst K;exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy,hk⟩))
    by_cases e' : K = V
    · subst K;exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy,hk⟩))
    exact False.elim (hn ⟨y,f y,K,hf y hy,hk,e,e'⟩)
  have hl := (card_le_card sub).trans (card_union_le (B U) (B V))
  have hu := bound U
  have hv := bound V
  unfold d at *
  omega

lemma Best.good_slack (l : A.Best E col C) (hi : A.Bad (C i) H)
    (hs : (C j ∩ H).card ≤ A.cap H) : A.Good (C j) := by
  apply good_of_not_bad
  rintro ⟨K,hK⟩
  have := l.same hi hK
  subst K
  exact (not_lt_of_ge hs) hK.high

/-- At a minimum a transfer to a different cut leaves no violation
behind. In particular the source had excess one. -/
theorem Best.last (l : A.Best E col C) (hij : i ≠ j)
    (hi : A.Bad (C i) H) (hs : (C j ∩ H).card < A.cap H) :
    A.debt (C i) = 1 ∧ ∀ k, k ≠ i → A.Good (C k) := by
  obtain ⟨a,b,K,hp,hk,_,_⟩ := l.avoid hij hi hs H H
  obtain ⟨D,ld,di,dj,dk⟩ := (l.transfer hij hi hp.left hp.right hp.enter hp.leave hp.possible).2
  have hn : H ≠ K := by rintro rfl;exact (not_lt_of_ge hk.high) hs
  have hj : A.Bad (D j) K := by
    rw [dj]; exact hk.new_bad hp.right (disjoint_left.mp (l.disj hij) hp.left)
  constructor
  · have hl := hi.repair (l.size i) hp.left (disjoint_left.mp (l.disj hij.symm) hp.right)
      hp.enter hp.leave
    have hg : A.Good (D i) := by
      apply good_of_not_bad
      rintro ⟨J,hJ⟩
      have he := ld.same hJ hj
      subst J
      rw [di] at hJ
      have ht := hi.slack (l.size i) hk.mem hn
      have hh := sw_load K hp.left (disjoint_left.mp (l.disj hij.symm) hp.right)
      have := hJ.high
      rw [ite_eq_left hk.enter, ite_eq_right hk.leave] at hh
      omega
    rw [← di,hg.zero] at hl
    exact hl.symm
  · intro k ki
    by_cases kj : k=j
    · subst k; exact l.good_slack hi hs.le
    apply good_of_not_bad
    rintro ⟨J,hJ⟩
    have he := l.same hi hJ
    rw [← dk k ki kj] at hJ
    exact hn (he.trans (ld.same hJ hj))

end RotaSeries.P04.Cuts
