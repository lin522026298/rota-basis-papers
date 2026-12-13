module
public import RotaSeries.P04.Repair

/-! # Choosing transfers that preserve specified entries -/
@[expose] public section
namespace RotaSeries.P04.Cuts
open Finset
variable {α : Type*} [DecidableEq α] {m r : ℕ} {col : α → Fin m} {X Y H K J E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b c : α} {A : Cuts α r}

lemma tight_unique (hg : A.Good X) (hx : X.card = r)
    (hH : H ∈ A.sets) (hh : A.cap H ≤ (X ∩ H).card)
    (hK : K ∈ A.sets) (hk : A.cap K ≤ (X ∩ K).card)
    (h : (a ∉ X ∧ a ∈ H ∧ a ∈ K) ∨ (a ∈ X ∧ a ∉ H ∧ a ∉ K)) : H = K := by
  by_contra hn
  obtain ⟨hp,hq⟩ := double_tight hx (A.link H hH K hK hn)
    (le_antisymm (hg H hH) hh) (le_antisymm (hg K hK) hk)
  rcases h with ⟨ha,ha',ha''⟩|⟨ha,ha',ha''⟩
  · exact ha (hp (mem_inter.mpr ⟨ha',ha''⟩))
  · exact (mem_union.mp (hq ha)).elim ha' ha''

omit [DecidableEq α] in
private lemma at_most_one (P : Finset α → Prop) (h : ∀ J K, P J → P K → J = K) :
    ∃ U, ∀ J, P J → J = U := by
  by_cases hp : ∃ J, P J
  · obtain ⟨U,hu⟩ := hp
    exact ⟨U,fun J hJ => h J U hJ hu⟩
  exact ⟨∅,fun J hJ => False.elim (hp ⟨J,hJ⟩)⟩

/-- We can insist on a blocker containing an entry of the target column
and missing any specified external entry. -/
lemma Best.select (l : A.Best E col C) (hij : i ≠ j) (hi : A.Bad (C i) H)
    (hs : (C j ∩ H).card < A.cap H) (hx : a ∈ C j) (hy : c ∉ C j) :
    ∃ u v J, A.Candidate col (C i) (C j) H u v ∧ A.Blocks (C j) J u v ∧ a ∈ J ∧ c ∉ J := by
  have hg := l.good_slack hi hs.le
  obtain ⟨U,hU⟩ := at_most_one (fun K => K ∈ A.sets ∧ A.cap K ≤ (C j ∩ K).card ∧ a ∉ K)
    (fun J K hJ hK => tight_unique hg (l.size j) hJ.1 hJ.2.1 hK.1 hK.2.1
      (Or.inr ⟨hx,hJ.2.2,hK.2.2⟩))
  obtain ⟨V,hV⟩ := at_most_one (fun K => K ∈ A.sets ∧ A.cap K ≤ (C j ∩ K).card ∧ c ∈ K)
    (fun J K hJ hK => tight_unique hg (l.size j) hJ.1 hJ.2.1 hK.1 hK.2.1
      (Or.inl ⟨hy,hJ.2.2,hK.2.2⟩))
  obtain ⟨u,v,J,hp,hJ,nu,nv⟩ := l.avoid hij hi hs U V
  exact ⟨u,v,J,hp,hJ,Classical.byContradiction
    (fun hn => nu (hU J ⟨hJ.mem,hJ.high,hn⟩)),
    fun hn => nv (hV J ⟨hJ.mem,hJ.high,hn⟩)⟩

/-- If every candidate has two exclusive colours, one arrival can be
paired with all departures. They have a common blocker, which would
consume more than the available slack. -/
theorem Best.same_colour (l : A.Best E col C) (hij : i ≠ j) (hi : A.Bad (C i) H)
    (hs : (C j ∩ H).card < A.cap H) :
    ∃ a b, A.Candidate col (C i) (C j) H a b ∧ col a = col b := by
  by_contra hn
  obtain ⟨I,f,if',hf,ht⟩ := l.matching hi hs.le
  have ex (x) (hx : x ∈ I) : col x ∉ (C j).image col ∧ col (f x) ∉ (C i).image col :=
    (hf x hx).possible.resolve_left (fun e => hn ⟨x,f x,hf x hx,e⟩)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < I.card by omega)
  have hp := hf a ha
  have na := disjoint_left.mp (l.disj hij) hp.left
  obtain ⟨K,hK⟩ := l.blocked hij hi hp
  have hne : H ≠ K := by rintro rfl;exact (not_lt_of_ge hK.high) hs
  have hb : I.image f ⊆ C j \ (H ∪ K) := by
    refine image_subset_iff.mpr ?_
    intro x hx
    have hu := hf x hx
    obtain ⟨J,hJ⟩ := l.blocked hij hi (a:=a) (b:=f x)
      ⟨hp.left,hu.right,hp.enter,hu.leave,Or.inr ⟨(ex a ha).1,(ex x hx).2⟩⟩
    have he := tight_unique (l.good_slack hi hs.le) (l.size j) hJ.mem hJ.high
      hK.mem hK.high (Or.inl ⟨na,hJ.enter,hK.enter⟩)
    subst J
    exact mem_sdiff.mpr ⟨hu.right,fun h => (mem_union.mp h).elim hu.leave hJ.leave⟩
  have := blocker_charges (l.size j) (A.link H hi.mem K hK.mem hne)
    (show (C j ∩ H).card + (A.cap H - (C j ∩ H).card) = A.cap H by omega)
    hK.high (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp.enter,hK.enter⟩,na⟩)) hb
  rw [card_singleton,card_image_of_injOn if'] at this
  omega

/-- A repaired column can accept any other external element outside
the same violated cut at the repaired position. -/
structure Ready (A : Cuts α r) (X H : Finset α) (x : α) : Prop where
  inside : x ∈ X
  outside : x ∉ H
  stable : ∀ y, y ∉ H → y ∉ X → A.Good (sw X x y)

lemma Bad.ready (h : A.Bad X H) (hx : X.card = r) (he : A.debt X = 1)
    (ha : a ∈ X) (ha' : a ∈ H) (hb : b ∉ X) (hb' : b ∉ H) :
    A.Ready (sw X a b) H b := by
  refine ⟨mem_insert_self _ _,hb',fun y hy hy' => ?_⟩
  have hyx : y ∉ X := by
    intro hm
    exact hy' (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hy (h.symm ▸ ha'),hm⟩))
  have e : sw (sw X a b) b y = sw X a y := by
    rw [sw,sw,erase_insert (by simp [hb])];rfl
  rw [e]
  have hrep := h.repair hx ha hyx ha' hy
  intro K hk
  have := load_bound (sw X a y) hk
  omega

theorem Best.impossible (l : A.Best E col C) (hij : i ≠ j) (hi : A.Bad (C i) H)
    (ha : a ∈ C i) (ha' : a ∈ H) (hb : b ∈ C j) (hb' : b ∉ H) (he : col a = col b)
    (hg : A.Good (sw (C j) b a)) : False := by
  obtain ⟨K,hk⟩ := (l.transfer hij hi ha hb ha' hb' (Or.inl he)).1
  exact (not_lt_of_ge (hg K hk.mem)) (hk.new_bad hb (disjoint_left.mp (l.disj hij) ha)).high

end RotaSeries.P04.Cuts
