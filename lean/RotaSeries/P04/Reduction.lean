module
public import RotaSeries.P04.WideCross
public import RotaSeries.P04.WideFinish
public import RotaSeries.P04.CubeDual

/-! # Reducing both paving and copaving to a sparse list of exclusions -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}

variable {B : Fin m → Finset α}

/-- The excluded supports form a stable set in the Johnson graph. -/
def Nonadj (E : Finset α) (r : ℕ) (good : Finset α → Prop) : Prop :=
  ∀ X ⊆ E, ∀ Y ⊆ E, X.card = r → Y.card = r → (X \ Y).card = 1 →
    ¬good X → good Y

def SparseGoal (F : Switching α m r) (E : Finset α) (B : Fin m → Finset α) : Prop :=
  ∀ good : Finset α → Prop, Nonadj E r good → (∀ i, good (B i)) →
    ∃ C, F.legal C ∧ ∀ i, good (C i)

/-- A legal support tuple uses exactly the same directions as its rows. -/
lemma Balanced.used (l : Balanced F E B) (h : F.legal C) :
    univ.biUnion C = univ.biUnion B := by
  have detect (x : α) (D : Fin m → Finset α) :
      x ∈ univ.biUnion D ↔ 0 < ∑ i, (D i ∩ {x}).card := by
    rw [sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le _),mem_biUnion]
    apply exists_congr
    intro i
    simp [card_pos,Finset.Nonempty]
  ext x
  rw [detect x C,detect x B,l.count h]

lemma SparseGoal.dual (h : SparseGoal F E B) (l : Balanced F E B) :
    SparseGoal (F.dual E l.inside) E (fun i => E \ B i) := by
  intro good ha hb
  have h' : Nonadj E r (fun X => good (E \ X)) := by
    intro X hx Y hy cx cy hd
    apply ha _ sdiff_subset _ sdiff_subset
    · rw [card_sdiff_of_subset hx,cx]
    · rw [card_sdiff_of_subset hy,cy]
    · rw [complement_difference hy,card_sdiff,inter_comm,cy]
      rw [card_sdiff,cx] at hd; exact hd
  obtain ⟨C,lc,hc⟩ := h _ h' hb
  exact ⟨_,⟨C,lc,rfl⟩,hc⟩

/-- On complementary supports there may be directions that never occur.
Intersect the cuts with the directions that actually occur. -/
lemma PavingCuts.restrict (hp : PavingCuts A) (U : Finset α) :
    ∃ L : Cuts α r, PavingCuts L ∧ (∀ H ∈ L.sets, H ⊆ U) ∧
      ∀ X ⊆ U, L.Good X ↔ A.Good X := by
  let S := A.sets.image (fun H => H ∩ U)
  have he (H) (h : H ∈ A.sets) : A.cap H = r - 1 := by have := hp H h;omega
  have hlt (H) (h : H ∈ S) : r - 1 < r := by
    obtain ⟨K,hk,_⟩ := mem_image.mp h
    have := hp K hk
    omega
  have hlink (H) (hH : H ∈ S) (K) (hK : K ∈ S) (hne : H ≠ K) :
      (H ∩ K).card + r ≤ r-1 + (r-1) := by
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hH
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hK
    have hne' : J ≠ L := fun h => hne (h ▸ rfl)
    have ht := A.link J hj L hl hne'
    rw [he J hj,he L hl] at ht
    exact (Nat.add_le_add_right
      (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)) _).trans ht
  let L : Cuts α r := ⟨S,fun _ => r-1,hlt,hlink⟩
  refine ⟨L,?_,?_,fun X hx => ?_⟩
  · intro H h
    dsimp [L]
    have := hlt H h
    omega
  · intro H h
    obtain ⟨J,_,rfl⟩ := mem_image.mp h
    exact inter_subset_right
  have eq (H : Finset α) : X ∩ (H ∩ U) = X ∩ H := by
    rw [inter_comm H,← inter_assoc,inter_eq_left.mpr hx]
  constructor
  · intro h H hH
    have hh := h (H ∩ U) (mem_image_of_mem (fun H => H ∩ U) hH)
    rw [eq] at hh
    rw [he H hH];exact hh
  · intro h H hH
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hH
    have hh := h K hK
    rw [he K hK] at hh
    rw [eq];exact hh

theorem Wide.impossible (w : Wide F A) (l : OneBad F A.Good C i)
    (hi : A.Bad (C i) H) (su : Supply F A) (large : r < H.card)
    (used : H ⊆ univ.biUnion C) : False := by
  obtain ⟨j,hs⟩ : ∃ j, (C j ∩ H).card < A.cap H := by
    by_contra! h
    have hs := su l.ok _ hi.mem
    have ht : ∑ _ : Fin m, A.cap H < ∑ j, (C j ∩ H).card :=
      sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,hi.high⟩
    simp at ht
    omega
  have hij : i ≠ j := by rintro rfl;have := hi.high;omega
  have d : 3 ≤ (C j \ H).card := by
    have h₁ := w.pav _ hi.mem
    have h₂ := card_sdiff_add_card_inter (C j) H
    rw [F.size l.ok] at h₂
    have := w.not_two l hi hij
    omega
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show (C i).card < H.card by rw [F.size l.ok];exact large)
  obtain ⟨k,_,hz'⟩ := mem_biUnion.mp (used hz)
  have hik : i ≠ k := fun e => nz (e.symm ▸ hz')
  have hjk : j ≠ k := by
    rintro rfl
    exact nz (w.inside l hi hij (by omega) (mem_inter.mpr ⟨hz',hz⟩))
  have hk : (C k \ H).card = 1 := by
    have h₁ := l.rest k hik.symm H hi.mem
    have h₂ := card_sdiff_add_card_inter (C k) H
    rw [F.size l.ok] at h₂
    have := A.lt _ hi.mem
    by_contra hn
    exact nz (w.inside l hi hik (by omega) (mem_inter.mpr ⟨hz',hz⟩))
  obtain ⟨e,he⟩ := w.cube.pair l.ok hjk
  exact w.finish l hi hij hik hjk d hk ⟨z,hz',hz,nz⟩ he (w.cross l hi hij hik hjk d hk he)

/-- The sparse theorem implies the paving theorem in the same switching
family. No additional condition on unused directions is needed. -/
theorem SparseGoal.paving (g : SparseGoal F E B) (l : Balanced F E B) (cube : Cube F)
    (hb : ∀ i, (B i).card = r) (hp : PavingCuts A) (hg : ∀ i, A.Good (B i)) :
    ∃ C, F.legal C ∧ ∀ i, A.Good (C i) := by
  obtain ⟨L,hL,hsub,he⟩ := hp.restrict (univ.biUnion B)
  have hB (i) : L.Good (B i) :=
    (he _ (fun x hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)).mpr (hg i)
  have hY (C) (hc : F.legal C) (i) : L.Good (C i) ↔ A.Good (C i) := by
    apply he
    rw [← l.used hc]
    exact fun x hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  by_contra hn
  have w : Wide F L := ⟨cube,hL,fun C hc h => hn ⟨C,hc,fun i => (hY C hc i).mp (h i)⟩⟩
  have su : Supply F L := l.supply hB
  obtain ⟨C,i,H,lc,hi,hl⟩ := hL.to_large su w.nosol
    (g (PavingCuts.relaxed L) (fun X _ Y _ cx cy d => hL.sparse cx cy d)
      (fun i => hL.relax_good (hb i) (hB i)))
  exact w.impossible lc hi su hl (by rw [l.used lc.ok];exact hsub H hi.mem)

end RotaSeries.P04
