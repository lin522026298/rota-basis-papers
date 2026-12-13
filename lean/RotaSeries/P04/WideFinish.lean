module

public import RotaSeries.P04.Wide

/-! # A missing point of a large hyperplane is impossible

Map the missing point backwards through the crossing pairing. Two
different returns to the same deleted support belong to one and the
same hyperplane. With three outsiders the intersection bound rules
this out. With more, two other crossing pairs contradict containment.
-/

@[expose] public section

namespace RotaSeries.P04.Wide
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {H J : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {A : Cuts α r}
  {F : Switching α m r}

private lemma equal_hyperplane (_w : Wide F A) {B K : Finset α} {x : α}
    (hb : B.card = r) (hj : J ∈ A.sets) (hk : K ∈ A.sets)
    (hs : B.erase x ⊆ J) (ht : B.erase x ⊆ K) : J = K := by
  by_contra hn
  have : (B.erase x).card ≤ (J ∩ K).card := card_le_card (subset_inter hs ht)
  have := A.link J hj K hk hn
  have := A.lt _ hj
  have := A.lt _ hk
  have := pred_card_le_card_erase (s := B) (a := x)
  omega

private lemma returned (w : Wide F A) (l : OneBad F A.Good C i) (hi : A.Bad (C i) H)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (d : 3 ≤ (C j \ H).card) (hk : (C k \ H).card = 1)
    {e : ↥(C j \ C k) ≃ ↥(C k \ C j)} (he : Coupled F C j k e)
    (x : ↥(C j \ C k)) (nx : x.val ∉ H) (hy : (e x).val ∈ H) :
    ∃ K ∈ A.sets, (C j).erase x.val ⊆ K ∧ (e x).val ∈ K := by
  obtain ⟨D,hd,dt,dj,dk⟩ := he.one x
  obtain ⟨xj,xk⟩ := mem_sdiff.mp x.property
  obtain ⟨yk,yj⟩ := mem_sdiff.mp (e x).property
  have ba := SparseContext.distance_switch xj yj H
  have bb := SparseContext.distance_switch yk xk H
  rw [ite_eq_right nx,ite_eq_left hy] at ba
  rw [ite_eq_left hy,ite_eq_right nx] at bb
  obtain ⟨K,hK⟩ := (w.bad_both l hi hij hik hjk hd dt
    (by rw [dj];omega) (by rw [dk];omega)).1
  have hs := hK.contained w.pav (F.size hd j)
  rw [dj] at hs
  exact ⟨K,hK.mem, (subset_insert _ _).trans hs, hs (mem_insert_self _ _)⟩

private lemma two_more {B T H : Finset α} {x : α} (d : 4 ≤ (B \ H).card)
    (ht : (T \ H).card = 1) :
    ∃ y z : ↥(B \ T), y ≠ z ∧ y.val ≠ x ∧ z.val ≠ x ∧ y.val ∉ H ∧ z.val ∉ H := by
  let R := (B \ H) \ (T \ H)
  have ht₁ : ((B \ H) ∩ (T \ H)).card ≤ (T \ H).card := card_le_card inter_subset_right
  have ht₂ : R.card + ((B \ H) ∩ (T \ H)).card = (B \ H).card :=
    card_sdiff_add_card_inter _ _
  have ht₃ := pred_card_le_card_erase (s := R) (a := x)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (R.erase x).card by omega)
  have h (u) (hu : u ∈ R.erase x) : u ∈ B \ T ∧ u ≠ x ∧ u ∉ H := by
    obtain ⟨hn,hr⟩ := mem_erase.mp hu
    obtain ⟨hh,ht⟩ := mem_sdiff.mp hr
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hh
    exact ⟨mem_sdiff.mpr ⟨h₁,fun e => ht (mem_sdiff.mpr ⟨e,h₂⟩)⟩,hn,h₂⟩
  exact ⟨⟨a,(h a ha).1⟩,⟨b,(h b hb).1⟩,fun e => hab (congrArg Subtype.val e),
    (h a ha).2.1,(h b hb).2.1,(h a ha).2.2,(h b hb).2.2⟩

theorem finish (w : Wide F A) (l : OneBad F A.Good C i) (hi : A.Bad (C i) H)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (d : 3 ≤ (C j \ H).card) (hk : (C k \ H).card = 1)
    (hmiss : ∃ z ∈ C k, z ∈ H ∧ z ∉ C i)
    {e : ↥(C j \ C k) ≃ ↥(C k \ C j)} (he : Coupled F C j k e)
    (cross : ∀ x, x.val ∈ H ↔ (e x).val ∉ H) : False := by
  obtain ⟨z,hzk,hzH,hzi⟩ := hmiss
  have hzj : z ∉ C j := fun h => hzi (w.inside l hi hij (by omega) (mem_inter.mpr ⟨h,hzH⟩))
  obtain ⟨x,hx⟩ := e.surjective ⟨z,mem_sdiff.mpr ⟨hzk,hzj⟩⟩
  have hez : (e x).val = z := congrArg Subtype.val hx
  have nx : x.val ∉ H := fun h => (cross x).mp h (hez.symm ▸ hzH)
  have ret (y : ↥(C j \ C k)) (ny : y.val ∉ H) :=
    w.returned l hi hij hik hjk d hk he y ny
      (Classical.byContradiction (fun h => ny ((cross y).mpr h)))
  obtain ⟨K,hK,sK,zk⟩ := ret x nx
  rw [hez] at zk
  have hsub := hi.contained w.pav (F.size l.ok i)
  have xj := (mem_sdiff.mp x.property).1
  have xi : x.val ∉ C i := fun h => nx (hsub h)
  -- Return to the original layout. Only columns j and i change now.
  obtain ⟨p,hp⟩ := w.cube.pair l.ok hij.symm
  let q : ↥(C j \ C i) := ⟨x.val,mem_sdiff.mpr ⟨xj,xi⟩⟩
  let a := (p q).val
  have ai : a ∈ C i := (mem_sdiff.mp (p q).property).1
  have aj : a ∉ C j := (mem_sdiff.mp (p q).property).2
  have az : z ≠ a := fun h => hzi (h.symm ▸ ai)
  obtain ⟨D,hd,dt,dj,di⟩ := hp.one q
  have ld := w.replace l hi hij.symm q.property (p q).property nx hd dt di
  obtain ⟨J,hJ⟩ : ∃ J, A.Bad (D j) J :=
    Classical.byContradiction (fun hn => ld.bad (Cuts.good_of_not_bad hn))
  have sb := hJ.contained w.pav (F.size hd _)
  change D j = insert a ((C j).erase x.val) at dj
  rw [dj] at sb
  have sJ : (C j).erase x.val ⊆ J := (subset_insert _ _).trans sb
  have eq := w.equal_hyperplane (F.size l.ok j) hJ.mem hK sJ sK
  subst K
  by_cases four : 4 ≤ (C j \ H).card
  · -- All other returned points avoid J by the two-deletion bound.
    obtain ⟨u,v,huv,hu,hv,nu,nv⟩ := two_more (x := x.val) four hk
    have out (y : ↥(C j \ C k)) (hy : y.val ≠ x.val) (ny : y.val ∉ H) :
        (e y).val ∈ D k \ J := by
      obtain ⟨L,hL,sL,yL⟩ := ret y ny
      rw [dt k hjk.symm hik.symm]
      obtain ⟨yk,yj⟩ := mem_sdiff.mp (e y).property
      exact mem_sdiff.mpr ⟨yk,fun yJ => w.pav.two_deletions (F.size l.ok j)
        (l.rest j hij.symm) hy hL hJ.mem sL sJ yj yL yJ⟩
    have many : 2 ≤ (D k \ J).card := one_lt_card.mpr
      ⟨_,out u hu nu,_,out v hv nv,fun h => huv (e.injective (Subtype.ext h))⟩
    have hzD : z ∈ D k := by rw [dt k hjk.symm hik.symm]; exact hzk
    have hz := w.inside ld hJ hjk many (mem_inter.mpr ⟨hzD,zk⟩)
    rw [dj] at hz
    exact hzj (mem_erase.mp ((mem_insert.mp hz).resolve_left az)).2
  · -- Three outsiders leave r-3 common points. The two distinct returns
    -- a and z enlarge the intersection H ∩ J beyond r-2.
    have hn : H ≠ J := by
      intro h
      have hs : (C j).erase x.val ⊆ H := h.symm ▸ sJ
      have sub : C j \ H ⊆ {x.val} := by
        intro y hy
        obtain ⟨hyj,hyH⟩ := mem_sdiff.mp hy
        exact mem_singleton.mpr (Classical.byContradiction fun ne => hyH (hs (mem_erase.mpr ⟨ne,hyj⟩)))
      have hle := card_le_card sub
      rw [card_singleton] at hle
      omega
    have sub : insert z (insert a (C j ∩ H)) ⊆ H ∩ J := by
      refine insert_subset (mem_inter.mpr ⟨hzH,zk⟩)
        (insert_subset (mem_inter.mpr ⟨hsub ai,sb (mem_insert_self _ _)⟩) ?_)
      intro y hy
      obtain ⟨hyj,hyH⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨hyH,sJ (mem_erase.mpr ⟨fun h => nx (h ▸ hyH),hyj⟩)⟩
    have hc := card_le_card sub
    rw [card_insert_of_notMem (by simp [az,hzj]),card_insert_of_notMem (by simp [aj])] at hc
    have := A.link H hi.mem J hJ.mem hn
    have := A.lt _ hi.mem
    have := A.lt _ hJ.mem
    have := card_sdiff_add_card_inter (C j) H
    have := F.size l.ok j
    omega

end RotaSeries.P04.Wide
