module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Removable bases. The laminar exchange argument is independent
of the way in which the bounds are obtained from a matroid. -/

@[expose] public section

namespace RotaSeries.P10
open Finset
variable {α : Type*} [DecidableEq α]

def Nested (L : Finset (Finset α)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Feasible (L : Finset (Finset α)) (lo hi : Finset α → ℕ) (P : Finset α) : Prop :=
  ∀ U ∈ L, lo U ≤ (P ∩ U).card ∧ (P ∩ U).card ≤ hi U

def Exchanges (F : Finset α → Prop) : Prop :=
  ∀ P Q, F P → F Q → ∀ x ∈ P, x ∉ Q →
    ∃ y ∈ Q, y ∉ P ∧ F (insert y (P.erase x))

private theorem inter_sdiff_card {P U V : Finset α} (h : V ⊆ U) :
    (P ∩ (U \ V)).card + (P ∩ V).card = (P ∩ U).card := by
  have e : P ∩ (U \ V) = (P ∩ U) \ (P ∩ V) := by
    ext a
    simp only [mem_inter, mem_sdiff]
    tauto
  rw [e, card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl _) h)]

/-- Remove maximal tight upper blocks. The remaining set still contains
the element to be moved, so it has a new element available to receive. -/
theorem avoid_blocks {D : Finset (Finset α)} (hd : Nested D)
    {P Q A : Finset α} {x : α} (hx : x ∈ A) (hxp : x ∈ P) (hxq : x ∉ Q)
    (hcnt : (P ∩ A).card ≤ (Q ∩ A).card)
    (hblocks : ∀ U ∈ D, U ⊆ A ∧ x ∉ U ∧ (Q ∩ U).card ≤ (P ∩ U).card) :
    ∃ y ∈ Q, y ∉ P ∧ y ∈ A ∧ ∀ U ∈ D, y ∉ U := by
  classical
  let good := fun C : Finset α => x ∈ C ∧ (P ∩ C).card ≤ (Q ∩ C).card ∧
    ∀ U ∈ D, U ⊆ C ∨ Disjoint U C
  have has : (A.powerset.filter good).Nonempty :=
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hx, hcnt,
       fun U hU => Or.inl (hblocks U hU).1⟩⟩
  obtain ⟨C,hC,hmin⟩ := exists_min_image _ card has
  have hCA := mem_powerset.mp (mem_filter.mp hC).1
  obtain ⟨hxc, hpq, hcomp⟩ := (mem_filter.mp hC).2
  have no : ∀ U ∈ D, U.Nonempty → ¬ U ⊆ C := by
    intro U hU hu huc
    let S := D.filter (fun V => U ⊆ V ∧ V ⊆ C)
    have hs : S.Nonempty := ⟨U, mem_filter.mpr ⟨hU, Subset.refl _, huc⟩⟩
    obtain ⟨V,hV,hmax⟩ := exists_max_image S card hs
    obtain ⟨hv,hUV,hVC⟩ := mem_filter.mp hV
    obtain ⟨_,hxv,hvle⟩ := hblocks V hv
    have hg : good (C \ V) := by
      refine ⟨mem_sdiff.mpr ⟨hxc,hxv⟩, ?_, ?_⟩
      · have h₁ := inter_sdiff_card (P := P) hVC
        have h₂ := inter_sdiff_card (P := Q) hVC
        omega
      · intro W hW
        rcases hcomp W hW with hw | hw
        · rcases hd W hW V hv with hwv | hvw | hdis
          · exact Or.inr (disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he').2 (hwv he))
          · have heq : W = V := (eq_of_subset_of_card_le hvw
              (hmax W (mem_filter.mpr ⟨hW,hUV.trans hvw,hw⟩))).symm
            subst W
            exact Or.inr (disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he').2 he)
          · exact Or.inl (fun _ he => mem_sdiff.mpr ⟨hw he, disjoint_left.mp hdis he⟩)
        · exact Or.inr (hw.mono_right sdiff_subset)
    have hle := hmin (C \ V) (mem_filter.mpr
      ⟨mem_powerset.mpr (sdiff_subset.trans hCA), hg⟩)
    obtain ⟨a,ha⟩ := hu
    have hproper : C \ V ⊂ C := ⟨sdiff_subset, fun h =>
      (mem_sdiff.mp (h (huc ha))).2 (hUV ha)⟩
    exact (not_lt_of_ge hle) (card_lt_card hproper)
  have hsub : ¬ Q ∩ C ⊆ P ∩ C := by
    intro h
    have eq := eq_of_subset_of_card_le h hpq
    exact hxq (mem_inter.mp (eq.symm ▸ (show x ∈ P ∩ C from mem_inter.mpr ⟨hxp,hxc⟩) :
      x ∈ Q ∩ C)).1
  obtain ⟨y,hy,hyp⟩ := not_subset.mp hsub
  obtain ⟨hyq,hyc⟩ := mem_inter.mp hy
  refine ⟨y,hyq,fun he => hyp (mem_inter.mpr ⟨he,hyc⟩),hCA hyc,?_⟩
  intro U hU hyu
  exact no U hU ⟨y,hyu⟩ ((hcomp U hU).resolve_right fun h =>
    disjoint_left.mp h hyu hyc)


/-- The laminar basis exchange lemma, with both lower and upper quotas.
The root is included in the constraints. -/
theorem laminar_exchange {S : Finset α} {L : Finset (Finset α)} {lo hi : Finset α → ℕ}
    {E : Finset α} (hl : Nested L) (root : E ∈ L) (fixed : lo E = hi E) (hse : S ⊆ E) :
    Exchanges (fun P => P ⊆ S ∧ Feasible L lo hi P) := by
  classical
  intro P Q hP hQ x hx hxq
  let S := L.filter (fun B => x ∈ B ∧ (P ∩ B).card = lo B)
  have hs : S.Nonempty := by
    obtain ⟨h₁,h₂⟩ := hP.2 E root
    exact ⟨E, mem_filter.mpr ⟨root,hse (hP.1 hx),by omega⟩⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image _ card hs
  obtain ⟨haL,hxa,heq⟩ := mem_filter.mp ha
  let D := L.filter (fun U => U ⊆ A ∧ x ∉ U ∧ (P ∩ U).card = hi U)
  have hn : Nested D := fun U hU W hW => hl U (mem_filter.mp hU).1 W (mem_filter.mp hW).1
  have hd : ∀ U ∈ D, U ⊆ A ∧ x ∉ U ∧ (Q ∩ U).card ≤ (P ∩ U).card := by
    intro U hU
    obtain ⟨hu,hsub,hx',he⟩ := mem_filter.mp hU
    exact ⟨hsub,hx',he.symm ▸ (hQ.2 U hu).2⟩
  obtain ⟨y,hy,hyp,hya,havoid⟩ := avoid_blocks hn hxa hx hxq
    (heq.symm ▸ (hQ.2 A haL).1) hd
  refine ⟨y,hy,hyp,insert_subset (hQ.1 hy) ((erase_subset x P).trans hP.1),?_⟩
  intro B hb
  have hsize : (insert y (P.erase x) ∩ B).card + (if x ∈ B then 1 else 0) =
      (P ∩ B).card + (if y ∈ B then 1 else 0) := by
    have eq : P.erase x ∩ B = (P ∩ B).erase x := by
      ext a; simp
    have hnoy : y ∉ P.erase x ∩ B := fun h => hyp (mem_of_mem_erase (mem_inter.mp h).1)
    have he : (P.erase x ∩ B).card + (if x ∈ B then 1 else 0) = (P ∩ B).card := by
      rw [eq]
      by_cases h : x ∈ B
      · rw [ite_eq_left h, card_erase_add_one (mem_inter.mpr ⟨hx,h⟩)]
      · rw [ite_eq_right h, erase_eq_of_notMem (fun h' => h (mem_inter.mp h').2), Nat.add_zero]
    by_cases h : y ∈ B
    · rw [insert_inter_of_mem h, card_insert_of_notMem hnoy, ite_eq_left h]
      omega
    · rw [insert_inter_of_notMem h, ite_eq_right h, Nat.add_zero]
      exact he
  obtain ⟨lb,ub⟩ := hP.2 B hb
  by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> simp only [hxB, hyB, ite_true, ite_false] at hsize
  · omega
  · have hn' : (P ∩ B).card ≠ lo B := by
      intro h
      rcases hl A haL B hb with h₁ | h₂ | h₃
      · exact hyB (h₁ hya)
      · have eq := eq_of_subset_of_card_le h₂ (hmin B (mem_filter.mpr ⟨hb,hxB,h⟩))
        exact hyB (eq.symm ▸ hya)
      · exact disjoint_left.mp h₃ hxa hxB
    omega
  · have hn' : (P ∩ B).card ≠ hi B := by
      intro h
      rcases hl A haL B hb with h₁ | h₂ | h₃
      · exact hxB (h₁ hxa)
      · exact havoid B (mem_filter.mpr ⟨hb,h₂,hxB,h⟩) hyB
      · exact disjoint_left.mp h₃ hya hyB
    omega
  · omega


/-- An interval of length k in the cyclic distribution contributes this
many entries to a fixed residue class (offset encoded by its start). -/
def portion (m start k : ℕ) : ℕ := (start+k)/m - start/m

theorem portion_bounds {m : ℕ} (hm : 0 < m) (s k : ℕ) :
    portion m s k * m < k + m ∧ k < portion m s k * m + m := by
  have h₁ := Nat.mod_add_div s m
  have h₂ := Nat.mod_add_div (s+k) m
  have h₃ := Nat.mod_lt s hm
  have h₄ := Nat.mod_lt (s+k) hm
  unfold portion
  rw [Nat.sub_mul, Nat.mul_comm _ m, Nat.mul_comm _ m]
  omega

theorem portion_join (m s a b : ℕ) :
    portion m s a + portion m (s+a) b = portion m s (a+b) := by
  unfold portion
  have h := Nat.div_le_div_right (Nat.le_add_right s a) (c := m)
  have h' := Nat.div_le_div_right (Nat.le_add_right (s+a) b) (c := m)
  rw [← Nat.add_assoc]
  omega

/-- A single cyclic deal on a laminar system. The arithmetic form
keeps track of the remainder when subtrees are concatenated. -/
theorem deal {m : ℕ} (hm : 0 < m) {L : Finset (Finset α)}
    (hl : Nested L) (S : Finset α) (s : ℕ) :
    ∃ P ⊆ S, P.card = portion m s S.card ∧
      ∀ U ∈ L, ∃ a, (P ∩ U).card = portion m a (S ∩ U).card := by
  classical
  let F := L.filter (fun U => (S ∩ U).Nonempty ∧ S ∩ U ≠ S)
  by_cases hn : F.Nonempty
  · obtain ⟨A,ha,hmax⟩ := exists_max_image F (fun U => (S ∩ U).card) hn
    obtain ⟨haL,hne,hproper⟩ := mem_filter.mp ha
    let B := S ∩ A
    let C := S \ B
    have hbs : B ⊆ S := inter_subset_left
    have hcs : C ⊆ S := sdiff_subset
    have hbc : Disjoint B C := disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp hc).2 hb
    have hlt : B.card < S.card := card_lt_card
      ⟨hbs,fun h => hproper (Subset.antisymm hbs h)⟩
    have hsum : B.card + C.card = S.card :=
      (Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card hbs)
    have hlt' : C.card < S.card := by
      have : 0 < B.card := card_pos.mpr hne
      omega
    obtain ⟨P,hp,hpnum,hpall⟩ := deal hm hl B s
    obtain ⟨Q,hq,hqnum,hqall⟩ := deal hm hl C (s+B.card)
    have hsub : P ∪ Q ⊆ S := union_subset (hp.trans hbs) (hq.trans hcs)
    have hnum : (P ∪ Q).card = portion m s S.card := by
      rw [card_union_of_disjoint (hbc.mono hp hq),hpnum,hqnum,portion_join,hsum]
    refine ⟨_,hsub,hnum,?_⟩
    intro U hu
    by_cases hc : S ∩ U = S
    · have hsu : S ⊆ U := fun a h => (mem_inter.mp (hc.symm ▸ h : a ∈ S ∩ U)).2
      exact ⟨s,by rw [inter_eq_left.mpr (hsub.trans hsu),hc,hnum]⟩
    have side : S ∩ U ⊆ B ∨ S ∩ U ⊆ C := by
      rcases hl A haL U hu with hai | hui | had
      · have hbu : B ⊆ S ∩ U := inter_subset_inter (Subset.refl _) hai
        have huF : U ∈ F := mem_filter.mpr ⟨hu,hne.mono hbu,hc⟩
        exact Or.inl (eq_of_subset_of_card_le hbu (hmax U huF)).symm.subset
      · exact Or.inl (inter_subset_inter (Subset.refl _) hui)
      · exact Or.inr (fun a h => mem_sdiff.mpr ⟨(mem_inter.mp h).1, fun he =>
          disjoint_left.mp had (mem_inter.mp he).2 (mem_inter.mp h).2⟩)
    rcases side with h | h
    · obtain ⟨a,hh⟩ := hpall U hu
      have h₁ : B ∩ U = S ∩ U := Subset.antisymm
        (inter_subset_inter hbs (Subset.refl _)) (subset_inter h inter_subset_right)
      have h₂ : (P ∪ Q) ∩ U = P ∩ U := by
        apply Subset.antisymm _ (inter_subset_inter subset_union_left (Subset.refl _))
        intro e he
        obtain ⟨heu,hU⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨(mem_union.mp heu).resolve_right (fun heQ =>
          disjoint_left.mp hbc (h (mem_inter.mpr ⟨hsub heu,hU⟩)) (hq heQ)),hU⟩
      exact ⟨a,by rw [h₂,hh,h₁]⟩
    · obtain ⟨a,hh⟩ := hqall U hu
      have h₁ : C ∩ U = S ∩ U := Subset.antisymm
        (inter_subset_inter hcs (Subset.refl _)) (subset_inter h inter_subset_right)
      have h₂ : (P ∪ Q) ∩ U = Q ∩ U := by
        apply Subset.antisymm _ (inter_subset_inter subset_union_right (Subset.refl _))
        intro e he
        obtain ⟨heu,hU⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨(mem_union.mp heu).resolve_left (fun heP =>
          disjoint_left.mp hbc (hp heP) (h (mem_inter.mpr ⟨hsub heu,hU⟩))),hU⟩
      exact ⟨a,by rw [h₂,hh,h₁]⟩
  · have le : portion m s S.card ≤ S.card := by
      have h := (portion_bounds hm s S.card).1
      by_contra! hlt
      have h' := Nat.mul_le_mul_right m hlt
      rw [Nat.succ_mul] at h'
      have : S.card ≤ S.card * m := Nat.le_mul_of_pos_right _ hm
      omega
    obtain ⟨P,hp,he⟩ := exists_subset_card_eq le
    refine ⟨P,hp,he,?_⟩
    intro U hu
    by_cases h : S ∩ U = S
    · have hsu : S ⊆ U := fun a h' => (mem_inter.mp (h.symm ▸ h' : a ∈ S ∩ U)).2
      exact ⟨s,by rw [inter_eq_left.mpr (hp.trans hsu),h,he]⟩
    · have e : S ∩ U = ∅ := not_nonempty_iff_eq_empty.mp
        fun h' => hn ⟨U,mem_filter.mpr ⟨hu,h',h⟩⟩
      have e' : P ∩ U = ∅ := Subset.antisymm (by rw [← e];exact inter_subset_inter hp (Subset.refl _)) (empty_subset _)
      exact ⟨s,by simp [e,e',portion]⟩
termination_by S.card
decreasing_by all_goals first | exact hlt | exact hlt'


/-- A partition into m parts is given by successively removing its first part. -/
def Packs (F : Finset α → Prop) : ℕ → Finset α → Prop
  | 0, S => S = ∅
  | m+1, S => ∃ P ⊆ S, F P ∧ Packs F m (S \ P)

def Removable (F : Finset α → Prop) (m : ℕ) (S P : Finset α) : Prop :=
  P ⊆ S ∧ F P ∧ Packs F m (S \ P)

variable {L : Finset (Finset α)} {lo hi : Finset α → ℕ} {S E : Finset α}

lemma split_count {P : Finset α} (h : P ⊆ S) (U : Finset α) :
    ((S \ P) ∩ U).card + (P ∩ U).card = (S ∩ U).card := by
  have eq : (S \ P) ∩ U = (S ∩ U) \ (P ∩ U) := by
    ext x; simp only [mem_inter,mem_sdiff];tauto
  rw [eq,card_sdiff_add_card_eq_card (inter_subset_inter h (Subset.refl _))]

lemma round_cut {n l u c m : ℕ} (hlo : l*(m+1) ≤ n) (hhi : n ≤ u*(m+1))
    (ha : c*(m+1) < n+(m+1)) (hb : n < c*(m+1)+(m+1)) :
    (l ≤ c ∧ c ≤ u) ∧ (l*m+c ≤ n ∧ n ≤ u*m+c) := by
  have l1 : l ≤ c := by
    by_contra! he
    have h := Nat.mul_le_mul_right (m+1) he
    rw [Nat.succ_mul] at h
    omega
  have u1 : c ≤ u := by
    by_contra! he
    have h := Nat.mul_le_mul_right (m+1) he
    rw [Nat.succ_mul] at h
    omega
  refine ⟨⟨l1,u1⟩,?_,?_⟩
  · rcases eq_or_lt_of_le l1 with e | e
    · rw [Nat.mul_succ] at hlo;omega
    have h := Nat.mul_le_mul_right m e
    rw [Nat.succ_mul] at h
    rw [Nat.mul_succ] at ha
    omega
  · rcases eq_or_lt_of_le u1 with e | e
    · rw [Nat.mul_succ] at hhi;omega
    have h := Nat.mul_le_mul_right m e
    rw [Nat.succ_mul] at h
    rw [Nat.mul_succ] at hb
    omega

theorem pack_iff (hl : Nested L) (root : E ∈ L) (hse : S ⊆ E) (m : ℕ) :
    Packs (Feasible L lo hi) m S ↔
      ∀ U ∈ L, lo U*m ≤ (S ∩ U).card ∧ (S ∩ U).card ≤ hi U*m := by
  induction m generalizing S with
  | zero =>
    simp only [Packs]
    constructor
    · rintro rfl U _; simp
    · intro h
      have := (h E root).2
      rw [inter_eq_left.mpr hse, Nat.mul_zero] at this
      exact card_eq_zero.mp (Nat.eq_zero_of_le_zero this)
  | succ m ih =>
    rw [Packs]
    constructor
    · rintro ⟨P,hp,hf,hr⟩ U hU
      obtain ⟨a,b⟩ := hf U hU
      obtain ⟨c,d⟩ := (ih (sdiff_subset.trans hse)).mp hr U hU
      rw [Nat.mul_succ, Nat.mul_succ, ← split_count hp U]
      exact ⟨Nat.add_le_add c a,Nat.add_le_add d b⟩
    · intro h
      obtain ⟨P,hp,_,hdeal⟩ := deal (Nat.succ_pos m) hl S 0
      have all : ∀ U ∈ L, (lo U ≤ (P ∩ U).card ∧ (P ∩ U).card ≤ hi U) ∧
          (lo U*m+(P ∩ U).card ≤ (S ∩ U).card ∧
          (S ∩ U).card ≤ hi U*m+(P ∩ U).card) := by
        intro U hu
        obtain ⟨a,ha⟩ := hdeal U hu
        rw [ha]
        exact round_cut (h U hu).1 (h U hu).2
          (portion_bounds (Nat.succ_pos m) a _).1 (portion_bounds (Nat.succ_pos m) a _).2
      refine ⟨P,hp,fun U hu => (all U hu).1,(ih (sdiff_subset.trans hse)).mpr ?_⟩
      intro U hu
      obtain ⟨a,b⟩ := (all U hu).2
      have := split_count hp U
      omega

/-- The tightened bounds for removing a basis from a stock of m+1 bases. -/
theorem removable_iff (hl : Nested L) (root : E ∈ L) (hse : S ⊆ E) (m : ℕ)
    (hs : Packs (Feasible L lo hi) (m+1) S) (P : Finset α) :
    Removable (Feasible L lo hi) m S P ↔
      P ⊆ S ∧ Feasible L
        (fun U => max (lo U) ((S ∩ U).card - hi U*m))
        (fun U => min (hi U) ((S ∩ U).card - lo U*m)) P := by
  constructor
  · rintro ⟨hp,hf,hr⟩
    refine ⟨hp,?_⟩
    intro U hu
    obtain ⟨a,b⟩ := hf U hu
    obtain ⟨c,d⟩ := (pack_iff hl root (sdiff_subset.trans hse) m).mp hr U hu
    have := split_count hp U
    simp only [max_le_iff,le_min_iff]
    omega
  · rintro ⟨hp,hf⟩
    simp only [Feasible, max_le_iff,le_min_iff] at hf
    refine ⟨hp,?_,(pack_iff hl root (sdiff_subset.trans hse) m).mpr ?_⟩
    · intro U hu
      obtain ⟨a,b⟩ := hf U hu
      omega
    · intro U hu
      obtain ⟨a,b⟩ := hf U hu
      have c := ((pack_iff hl root hse (m+1)).mp hs U hu).1
      rw [Nat.mul_succ] at c
      have := split_count hp U
      omega

/-- All removable bases satisfy the exchange axiom whenever the supplied basis
constraints are lower and upper bounds on a laminar family of labelled sets. -/
theorem removable_exchange (hl : Nested L) (root : E ∈ L)
    (fixed : lo E = hi E) (hse : S ⊆ E) (m : ℕ)
    (hs : Packs (Feasible L lo hi) (m+1) S) :
    Exchanges (Removable (Feasible L lo hi) m S) := by
  have h := (pack_iff hl root hse _).mp hs E root
  rw [Nat.mul_succ,Nat.mul_succ, fixed] at h
  have he : max (lo E) ((S ∩ E).card - hi E*m) =
      min (hi E) ((S ∩ E).card - lo E*m) := by rw [fixed];omega
  have ht := laminar_exchange (lo := fun U => max (lo U) ((S ∩ U).card - hi U*m))
    (hi := fun U => min (hi U) ((S ∩ U).card - lo U*m)) hl root he hse
  have iff := removable_iff hl root hse m hs
  intro P Q hP hQ x hx hxq
  obtain ⟨y,hy,hyp,hf⟩ := ht P Q ((iff P).mp hP) ((iff Q).mp hQ) x hx hxq
  exact ⟨y,hy,hyp,(iff _).mpr hf⟩


end RotaSeries.P10

