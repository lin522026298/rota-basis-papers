module
public import RotaSeries.P04.Select

/-! # The final unit of excess -/
@[expose] public section
namespace RotaSeries.P04.Cuts
open Finset
variable {α : Type*} [DecidableEq α] {m r : ℕ} {col : α → Fin m} {X Y H K J E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b c : α} {A : Cuts α r}

variable {d : α}

/-- Transfer a violation to the column holding d, preserving d. When
the new blocker contains d and misses c, the exchange of d and c
strictly reduces the minimum. -/
lemma Best.finish (l : A.Best E col C) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j)
    (hi : A.Bad (C i) K) (hj : A.Ready (C j) H c) (hd : d ∈ C k)
    (hdh : d ∉ H) (hc : col c = col d) (hp : A.Candidate col (C i) (C k) K a b)
    (hJ : A.Blocks (C k) J a b) (hdj : d ∈ J) (hcj : c ∉ J) : False := by
  obtain ⟨D,ld,_,dk,dj⟩ :=
    (l.transfer hik hi hp.left hp.right hp.enter hp.leave hp.possible).2
  have hk : A.Bad (D k) J := by
    rw [dk]
    exact hJ.new_bad hp.right (disjoint_left.mp (l.disj hik) hp.left)
  have hd' : d ∈ D k := by
    rw [dk]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun he => hJ.leave (he ▸ hdj),hd⟩)
  have hj' : A.Ready (D j) H c := by rw [dj j hij.symm hkj.symm];exact hj
  exact ld.impossible hkj hk hd' hdj hj'.inside hcj hc.symm
    (hj'.stable d hdh (disjoint_left.mp (ld.disj hkj) hd'))

lemma Best.slack_finish (l : A.Best E col C) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j)
    (hi : A.Bad (C i) K) (hj : A.Ready (C j) H c) (hd : d ∈ C k)
    (hdh : d ∉ H) (hc : col c = col d) (hs : (C k ∩ K).card < A.cap K) : False := by
  obtain ⟨u,v,J,hp,hJ,hdj,hcj⟩ :=
    l.select hik hi hs hd (disjoint_left.mp (l.disj hkj.symm) hj.inside)
  exact l.finish hik hij hkj hi hj hd hdh hc hp hJ hdj hcj

/-- The spare entry d either lies in a slack column, lies in the
tight cut, or can replace a in the offending column. In the last case
the roles of c and d are interchanged. -/
theorem Best.escape (l : A.Best E col C) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j)
    (hi : A.Bad (C i) K) (hj : A.Ready (C j) H c) (hs : (C j ∩ K).card < A.cap K)
    (ha : a ∈ C i) (hak : a ∈ K) (hck : c ∉ K) (hd : d ∈ C k)
    (hdh : d ∉ H) (hac : col a = col c) (hc : col c = col d) : False := by
  obtain ⟨he,hg⟩ := l.last hij hi hs
  have hl := hg k hik.symm K hi.mem
  by_cases hlt : (C k ∩ K).card < A.cap K
  · exact l.slack_finish hik hij hkj hi hj hd hdh hc hlt
  have ht : A.cap K ≤ (C k ∩ K).card := le_of_not_gt hlt
  by_cases hdk : d ∈ K
  · obtain ⟨I,f,_,hf,ht'⟩ := l.matching hi hl
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < I.card by omega)
    have hp := hf u hu
    exact l.finish hik hij hkj hi hj hd hdh hc hp
      ⟨hi.mem,ht,hp.enter,hp.leave⟩ hdk hck
  obtain ⟨D,ld,di,dk,dj⟩ := (l.transfer hik hi ha hd hak hdk (Or.inl (hac.trans hc))).2
  have hk : A.Bad (D k) K := by
    rw [dk]
    exact (show A.Blocks (C k) K a d from ⟨hi.mem,ht,hak,hdk⟩).new_bad hd
      (disjoint_left.mp (l.disj hik) ha)
  have hd' : A.Ready (D i) K d := by
    rw [di]; exact hi.ready (l.size i) he ha hak (disjoint_left.mp (l.disj hik.symm) hd) hdk
  have ej := dj j hij.symm hkj.symm
  exact ld.slack_finish hkj hik.symm hij.symm hk hd' (by rw [ej];exact hj.inside)
    hck hc.symm (by rw [ej];exact hs)

/-- Starting with a blocked same-colour transfer, the receiving colour
cannot have a second entry outside the initial violated cut. -/
lemma Best.unique_outsider (l : A.Best E col C) (hij : i ≠ j)
    (hi : A.Bad (C i) H) (hs : (C j ∩ H).card < A.cap H)
    (hp : A.Candidate col (C i) (C j) H a c) (hac : col a = col c)
    (hk : A.Blocks (C j) K a c) (hd : d ∈ E) (hcd : col c = col d)
    (hdh : d ∉ H) : d = c := by
  by_contra hdc
  have hn : H ≠ K := by rintro rfl; exact (not_lt_of_ge hk.high) hs
  have nd : d ∉ C i := by
    intro h
    exact hdh ((l.rainbow i hp.left h (hac.trans hcd)) ▸ hp.enter)
  have nd' : d ∉ C j := fun h => hdc (l.rainbow j h hp.right hcd.symm)
  rw [← l.cover] at hd
  obtain ⟨k,_,hd⟩ := mem_biUnion.mp hd
  have ki : k ≠ i := fun e => nd (e ▸ hd)
  have kj : k ≠ j := fun e => nd' (e ▸ hd)
  obtain ⟨D,ld,di,dj,dk⟩ := (l.transfer hij hi hp.left hp.right hp.enter hp.leave hp.possible).2
  have nc := disjoint_left.mp (l.disj hij.symm) hp.right
  have na := disjoint_left.mp (l.disj hij) hp.left
  have hi' : A.Ready (D i) H c := by
    rw [di]
    exact hi.ready (l.size i) (l.last hij hi hs).1 hp.left hp.enter nc hp.leave
  have hj' : A.Bad (D j) K := by rw [dj];exact hk.new_bad hp.right na
  have hs' : (D i ∩ K).card < A.cap K := by
    rw [di]
    have h₁ := hi.slack (l.size i) hk.mem hn
    have h₂ := sw_load K hp.left nc
    rw [ite_eq_left hk.enter,ite_eq_right hk.leave] at h₂
    omega
  exact ld.escape kj.symm hij.symm ki hj' hi' hs' (by rw [dj];exact mem_insert_self _ _)
    hk.enter hk.leave (by rw [dk k ki kj]; exact hd) hdh hac hcd

end RotaSeries.P04.Cuts
