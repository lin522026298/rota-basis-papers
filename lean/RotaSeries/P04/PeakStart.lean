module
public import RotaSeries.P04.Universal
public import RotaSeries.P04.SparseMax

/-! # A minimal obstruction to a sparse rainbow decomposition -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}
variable {F : Switching α m r} {D : Fin m → Finset α}

variable {good : Finset α → Prop} {B : Fin m → Finset α}

private lemma sparse_cuts (h : Nonadj E r good) (hr : 0 < r) :
    ∃ A : Cuts α r, PavingCuts A ∧
      ∀ X ⊆ E, X.card = r → (A.Good X ↔ good X) := by
  classical
  let L := E.powerset.filter (fun X => X.card = r ∧ ¬ good X)
  have link (X) (hx : X ∈ L) (Y) (hy : Y ∈ L) (hne : X ≠ Y) :
      (X ∩ Y).card + r ≤ r-1+(r-1) := by
    obtain ⟨sx,cx,nx⟩ := mem_filter.mp hx
    obtain ⟨sy,cy,ny⟩ := mem_filter.mp hy
    have h₀ : (X \ Y).card ≠ 0 := by
      intro e
      exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e))
        (cy.trans cx.symm).le)
    have h₁ : (X \ Y).card ≠ 1 := fun d =>
      ny (h _ (mem_powerset.mp sx) _ (mem_powerset.mp sy) cx cy d nx)
    have := card_sdiff_add_card_inter X Y
    omega
  let A : Cuts α r := ⟨L,fun _ => r-1,fun _ _ => by omega,link⟩
  have hp : PavingCuts A := fun _ _ => by dsimp [A];omega
  refine ⟨A,hp,fun X hX cX => ⟨?_,?_⟩⟩
  · intro hg
    by_contra hn
    have hx : X ∈ A.sets := mem_filter.mpr ⟨mem_powerset.mpr hX,cX,hn⟩
    exact (not_lt_of_ge (hg X hx)) (hp.full cX hx (Subset.refl _)).high
  · intro hg
    apply Cuts.good_of_not_bad
    rintro ⟨H,hH⟩
    obtain ⟨_,cH,nH⟩ := mem_filter.mp (show H ∈ L from hH.mem)
    have e := eq_of_subset_of_card_le (hH.contained hp cX) (cH.trans cX.symm).le
    exact nH (e ▸ hg)

theorem SparseContext.first_bad (ctx : SparseContext F E good)
    (l : Balanced F E B) (hc : ∀ i, (B i).card = r) (hg : ∀ i, good (B i)) :
    ∃ C i, OneBad F good C i := by
  have hr : 0 < r := by
    by_contra! h
    obtain ⟨C,hl⟩ := l.init
    apply ctx.nosol C hl
    intro i
    have e : C i = B i := by
      rw [card_eq_zero.mp ((F.size hl i).trans (Nat.eq_zero_of_le_zero h)),
        card_eq_zero.mp ((hc i).trans (Nat.eq_zero_of_le_zero h))]
    rw [e];exact hg i
  obtain ⟨A,hp,eq⟩ := sparse_cuts ctx.nonadj hr
  have su : Supply F A := l.supply (fun i => (eq _ (l.inB i) (hc i)).mpr (hg i))
  obtain ⟨C,mn⟩ := min_support A l.init
  obtain ⟨i,hi⟩ := not_forall.mp (ctx.nosol C mn.ok)
  have he (j) := eq _ (l.inside mn.ok j) (F.size mn.ok j)
  obtain ⟨H,hH⟩ : ∃ H, A.Bad (C i) H :=
    Classical.byContradiction (fun hn => hi ((he i).mp (Cuts.good_of_not_bad hn)))
  exact ⟨C,i,mn.ok,hi,fun j hj => (he j).mp (mn.near hp su hH _ hj)⟩

lemma Balanced.absent (l : Balanced F E B) (hfree : ∀ a ∈ E, ∃ i, a ∉ B i)
    (h : F.legal C) : ∀ a ∈ E, ∃ i, a ∉ C i := by
  intro x hx
  obtain ⟨j,hj⟩ := hfree x hx
  by_contra! h'
  have e (i) : C i ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr (h' i))
  have ht : ∑ i, (B i ∩ {x}).card < ∑ i, (C i ∩ {x}).card := by
    apply sum_lt_sum
    · intro i _
      rw [e]
      exact card_le_card inter_subset_right
    exact ⟨j,mem_univ _,by simp [e,hj]⟩
  exact ht.ne (l.count h _).symm

variable {β : Type*} [DecidableEq β]

/-- All data of a putative obstruction, keeping the incidence labels
and the original input rows. -/
structure Obstruction (E : Finset α) (col : α → Fin m) (v : α → β) (r : ℕ)
    (good : Finset β → Prop) : Prop where
  hc : ∀ i, (E.filter (fun x => col x = i)).card = r
  hr : r ≤ m
  hv : ∀ i, Set.InjOn v (↑(E.filter (fun x => col x = i)))
  hs : ∀ i, good (rows E col v i)
  free : ∀ a ∈ E.image v, ∃ i, a ∉ rows E col v i
  ctx : SparseContext (directions E col v r) (E.image v) good

namespace Obstruction
variable {col : α → Fin m} {v : α → β} {G : Finset β → Prop}
  {Z : Fin m → Finset β}

lemma balanced (o : Obstruction E col v r G) :
    Balanced (directions E col v r) (E.image v) (rows E col v) :=
  direction_balanced o.hc o.hr o.hv

lemma absent (o : Obstruction E col v r G) (h : (directions E col v r).legal Z) :
    ∀ a ∈ E.image v, ∃ i, a ∉ Z i := o.balanced.absent o.free h

lemma full (o : Obstruction E col v r G) (h : (directions E col v r).legal Z) :
    univ.biUnion Z = E.image v := by
  rw [o.balanced.used h]
  ext x
  simp only [mem_biUnion,rows,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,y,⟨hy,_⟩,he⟩
    exact ⟨y,hy,he⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨col y,y,⟨hy,rfl⟩,he⟩

theorem peak (o : Obstruction E col v r G) :
    ∃ Z i j, Peak (directions E col v r) G Z i j := by
  have hc (i) : (rows E col v i).card = r := by
    rw [rows,card_image_of_injOn (o.hv i),o.hc]
  exact o.ctx.exists_peak o.balanced hc o.hs (o.ctx.first_bad o.balanced hc o.hs)

end Obstruction

def ExcludePeak (α β : Type*) [DecidableEq α] [DecidableEq β] (m : ℕ) : Prop :=
  ∀ {E : Finset α} {col : α → Fin m} {v : α → β} {r : ℕ} {G : Finset β → Prop}
    {Z : Fin m → Finset β} {i j : Fin m}, Obstruction E col v r G →
    Peak (directions E col v r) G Z i j → False

theorem reduced_of_no_peak (solve : ExcludePeak α β m) : ReducedSparse α β m := by
  intro E col v r hc hr hv hf G hG hg
  by_contra! hn
  have l := direction_balanced hc hr hv
  have o : Obstruction E col v r G := ⟨hc,hr,hv,hg,hf,direction_cube,l.inside,
    hG,fun C hC hall => by obtain ⟨i,hi⟩ := hn C hC; exact hi (hall i)⟩
  obtain ⟨Z,i,j,p⟩ := o.peak
  exact solve o p

#print axioms Obstruction.peak
end RotaSeries.P04
