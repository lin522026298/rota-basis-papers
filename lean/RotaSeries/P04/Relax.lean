module
public import RotaSeries.P04.SparsePairs

/-! # Relaxing the large hyperplanes -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}

namespace PavingCuts

lemma full (_hp : PavingCuts A) (hx : X.card = r) (h : H ∈ A.sets) (hs : X ⊆ H) :
    A.Bad X H := by
  refine ⟨h,?_⟩
  rw [inter_eq_left.mpr hs,hx]
  exact A.lt H h

lemma unit (hp : PavingCuts A) (hx : X.card = r) (h : A.Bad X H) :
    A.debt X = 1 := by
  have h₁ := hp H h.mem
  have h₂ := h.excess hx
  rw [inter_eq_left.mpr (h.contained hp hx),hx] at h₂
  omega

lemma single (hp : PavingCuts A) (hx : X.card = r) : A.debt X ≤ 1 := by
  apply Cuts.debt_le
  intro H hH
  rw [hp H hH,← hx];exact card_le_card inter_subset_left

lemma fix (hp : PavingCuts A) (hx : X.card = r) (h : A.Bad X H)
    (ha : a ∈ X) (hb : b ∉ H) : A.Good (sw X a b) := by
  have hs := h.contained hp hx
  have hl := h.repair hx ha (fun e => hb (hs e)) (hs ha) hb
  rw [hp.unit hx h] at hl
  intro J hJ
  have := Cuts.load_bound (sw X a b) hJ
  omega

lemma pair_repair (hp : PavingCuts A) (l : F.legal C)
    (hij : i ≠ j) (hi : A.Bad (C i) H) (hj : A.Bad (C j) K) (hn : H ≠ K) :
    ∃ D, F.legal D ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧ A.Good (D i) ∧ A.Good (D j) := by
  obtain ⟨e,hs⟩ := F.switch l hij
  have hx := hi.contained hp (F.size l _)
  have hy := hj.contained hp (F.size l _)
  have hlt : (H ∩ K).card < (C i).card := by
    have h₁ := A.link H hi.mem K hj.mem hn
    have h₂ := A.lt _ hi.mem
    have h₃ := A.lt _ hj.mem
    rw [F.size l]
    omega
  obtain ⟨x,hxk,hyh⟩ := crossing_pair e hx hy hlt
  obtain ⟨D,hd,dk,di,dj⟩ := hs x
  refine ⟨D,hd,dk,?_,?_⟩
  · rw [di];exact hp.fix (F.size l _) hi (mem_sdiff.mp x.property).1 hyh
  · rw [dj];exact hp.fix (F.size l _) hj (mem_sdiff.mp (e x).property).1 hxk

/-- The relaxation excludes precisely the r-element hyperplanes. -/
def relaxed (A : Cuts α r) (X : Finset α) : Prop := X ∈ A.sets → r < X.card

lemma large (hp : PavingCuts A) (hx : X.card = r) (h : relaxed A X)
    (hb : A.Bad X H) : r < H.card := by
  by_contra! hn
  have e := eq_of_subset_of_card_le (hb.contained hp hx) (hn.trans hx.ge)
  subst H
  exact (not_lt_of_ge hx.le) (h hb.mem)

lemma relax_good (hp : PavingCuts A) (hx : X.card = r) (h : A.Good X) : relaxed A X :=
  fun hX => False.elim (not_lt_of_ge (h X hX) (hp.full hx hX (Subset.refl _)).high)

lemma sparse (hp : PavingCuts A) (hx : X.card = r) (hy : Y.card = r)
    (hd : (X \ Y).card = 1) (h : ¬ relaxed A X) : relaxed A Y := by
  intro hY
  have hX : X ∈ A.sets := Classical.byContradiction (fun a => h (fun b => False.elim (a b)))
  have hn : X ≠ Y := by rintro rfl;simp at hd
  have h₁ := A.link X hX Y hY hn
  have h₂ := hp X hX
  have h₃ := hp Y hY
  have h₄ := card_sdiff_add_card_inter X Y
  omega

structure CleanMin (F : Switching α m r) (A : Cuts α r) (C : Fin m → Finset α) : Prop where
  ok : F.legal C
  clean : ∀ i, relaxed A (C i)
  least : ∀ D, F.legal D → (∀ j, relaxed A (D j)) → A.total C ≤ A.total D

lemma clean_step (hp : PavingCuts A) (hd : F.legal D)
    (dk : ∀ k, k ≠ i → k ≠ j → D k = C k)
    (hi : A.Good (D i)) (hj : A.Good (D j))
    (h : ∀ k, k ≠ i → k ≠ j → relaxed A (C k)) : ∀ k, relaxed A (D k) := by
  intro k
  by_cases ki : k=i
  · subst k;exact hp.relax_good (F.size hd i) hi
  by_cases kj : k=j
  · subst k;exact hp.relax_good (F.size hd j) hj
  rw [dk k ki kj]; exact h k ki kj

lemma CleanMin.same (l : CleanMin F A C) (hp : PavingCuts A)
    (hi : A.Bad (C i) H) (hj : A.Bad (C j) K) : H = K := by
  by_contra hn
  have hij : i ≠ j := by
    rintro rfl
    exact (not_lt_of_ge hj.high.le) (hi.slack (F.size l.ok _) hj.mem hn)
  obtain ⟨D,hd,dk,di,dj⟩ := hp.pair_repair l.ok hij hi hj hn
  have hl := l.least D hd (hp.clean_step hd dk di dj (fun k _ _ => l.clean k))
  have ht := Cuts.total_pair (A:=A) hij dk
  rw [di.zero,dj.zero,hp.unit (F.size l.ok _) hi] at ht
  omega

lemma CleanMin.sole (l : CleanMin F A C) (hp : PavingCuts A) (su : Supply F A)
    (hi : A.Bad (C i) H) (k) (ki : k ≠ i) : A.Good (C k) := by
  apply Cuts.good_of_not_bad
  rintro ⟨K,hK⟩
  have eq := l.same hp hi hK
  subst K
  obtain ⟨j,hs⟩ : ∃ j, (C j ∩ H).card < A.cap H := by
    by_contra! h
    have hs := su l.ok _ hi.mem
    have ht : ∑ _ : Fin m, A.cap H < ∑ j, (C j ∩ H).card :=
      sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,hi.high⟩
    simp at ht
    omega
  have hij : i ≠ j := by rintro rfl;have := hi.high;omega
  have kj : k ≠ j := by rintro rfl;have := hK.high;omega
  have hx := hi.contained hp (F.size l.ok _)
  have hj : A.Good (C j) := by
    apply Cuts.good_of_not_bad
    rintro ⟨J,hJ⟩
    have e := l.same hp hi hJ
    subst J
    exact (not_lt_of_ge hs.le) hJ.high
  obtain ⟨y,hy⟩ : ∃ y ∈ C j, y ∉ H := by
    apply not_subset.mp
    intro h
    rw [inter_eq_left.mpr h,F.size l.ok] at hs
    exact (not_lt_of_ge hs.le) (A.lt _ hi.mem)
  obtain ⟨hy,hyn⟩ := hy
  obtain ⟨e,hm⟩ := F.switch l.ok hij
  obtain ⟨x,hx'⟩ := e.surjective ⟨y,mem_sdiff.mpr ⟨hy,fun h => hyn (hx h)⟩⟩
  obtain ⟨D,hd,dk,di,dj⟩ := hm x
  have hy' : (e x).val ∉ H := by rw [hx'];exact hyn
  have gd : A.Good (D i) := by
    rw [di];exact hp.fix (F.size l.ok _) hi (mem_sdiff.mp x.property).1 hy'
  have ht := Cuts.total_pair (A:=A) hij dk
  rw [gd.zero,hj.zero,hp.unit (F.size l.ok _) hi] at ht
  by_cases hgood : A.Good (D j)
  · have hl := l.least D hd (hp.clean_step hd dk gd hgood (fun k _ _ => l.clean k))
    rw [hgood.zero] at ht
    omega
  obtain ⟨J,hJ⟩ : ∃ J, A.Bad (D j) J := Classical.byContradiction
    (fun h => hgood (Cuts.good_of_not_bad h))
  have hn : H ≠ J := by
    rintro rfl
    have hl := hJ.high
    rw [dj] at hl
    have h' := sw_load H (mem_sdiff.mp (e x).property).1 (mem_sdiff.mp x.property).2
    rw [ite_eq_right hy',ite_eq_left (hx (mem_sdiff.mp x.property).1)] at h'
    omega
  rw [← dk k ki kj] at hK
  obtain ⟨T,hT,tt,tk,tj⟩ := hp.pair_repair hd kj hK hJ hn
  have hc : ∀ z, z ≠ k → z ≠ j → relaxed A (D z) := by
    intro z _ zj
    by_cases zi : z=i
    · subst z;exact hp.relax_good (F.size hd i) gd
    rw [dk z zi zj];exact l.clean z
  have hl := l.least T hT (hp.clean_step hT tt tk tj hc)
  have hf := Cuts.total_pair (A:=A) kj tt
  rw [tk.zero,tj.zero,hp.unit (F.size hd _) hK] at hf
  omega

theorem to_large (hp : PavingCuts A) (su : Supply F A)
    (hn : ∀ C, F.legal C → ¬∀ i, A.Good (C i))
    (init : ∃ C, F.legal C ∧ ∀ i, relaxed A (C i)) :
    ∃ C i H, OneBad F A.Good C i ∧ A.Bad (C i) H ∧ r < H.card := by
  classical
  let p := fun n => ∃ C, F.legal C ∧ (∀ i, relaxed A (C i)) ∧ A.total C = n
  obtain ⟨D,hd,hg⟩ := init
  have h : ∃ n, p n := ⟨_,D,hd,hg,rfl⟩
  obtain ⟨C,l,w,he⟩ := Nat.find_spec h
  have hl : CleanMin F A C :=
    ⟨l,w,fun U hu hw => he.le.trans (Nat.find_min' h ⟨U,hu,hw,rfl⟩)⟩
  obtain ⟨i,hi⟩ := not_forall.mp (hn C l)
  obtain ⟨H,hH⟩ : ∃ H, A.Bad (C i) H := Classical.byContradiction
    (fun e => hi (Cuts.good_of_not_bad e))
  exact ⟨C,i,H,⟨l,hi,hl.sole hp su hH⟩,hH,hp.large (F.size l i) (w i) hH⟩

end PavingCuts
end RotaSeries.P04
