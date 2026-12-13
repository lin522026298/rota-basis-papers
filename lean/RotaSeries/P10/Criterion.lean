module
public import RotaSeries.P10.Labels

/-! The width-two test for presentations whose cuts admit simultaneous
exchanges on both sides. The two common completions need not be disjoint. -/
@[expose] public section
namespace RotaSeries.P10
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E A B C : Finset α} {F : Finset α → Prop} {r : ℕ}
variable {cap : Finset α → ℕ} {L : Finset (Finset α)}

def Realized (S : Finset β) (G : Finset β → Prop) : Prop :=
  ∃ M : Matroid β, M.E = (S : Set β) ∧
    ∀ B, M.IsBase B ↔ ∃ P, G P ∧ (P : Set β) = B

lemma Realized.exchanges {S : Finset β} {G : Finset β → Prop} (h : Realized S G) :
    Exchanges G := by
  obtain ⟨M,_,hm⟩ := h
  intro P Q hp hq x hx hxq
  have p := (hm _).mpr ⟨P,hp,rfl⟩
  have q := (hm _).mpr ⟨Q,hq,rfl⟩
  obtain ⟨y,hy,hy'⟩ := p.exchange q (e:=x) ⟨hx,hxq⟩
  obtain ⟨T,ht,he⟩ := (hm _).mp hy'
  have eq : T = insert y (P.erase x) := coe_injective (by rw [coe_insert,coe_erase];exact he)
  exact ⟨y,hy.1,hy.2,eq ▸ ht⟩

/-- The common completions supplied by connected restriction and contraction. -/
def Corners (E : Finset α) (F : Finset α → Prop) (A : Finset α) (k : ℕ) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ w ∈ E \ A, ∀ q ∈ E \ A, w ≠ q →
    ∃ C ⊆ E, u ∉ C ∧ v ∉ C ∧ w ∉ C ∧ q ∉ C ∧ (C ∩ A).card + 1 = k ∧
       F (insert u (insert q C)) ∧ F (insert v (insert w C))

def tag (b : Bool) (C : Finset α) := C.image (fun x => (x,b))

lemma tag_inj (b : Bool) (C : Finset α) : Set.InjOn Prod.fst (tag b C : Set (α × Bool)) := by
  rintro x hx y hy h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨c,_,rfl⟩ := mem_image.mp hy
  exact congrArg (fun t => (t,b)) h

lemma tag_image (b : Bool) (C : Finset α) : (tag b C).image Prod.fst = C := by
  simp [tag,image_image,Function.comp_def]

lemma lift_pair {S : Finset (α × Bool)} {a d : α} {b : Bool}
    (ha : a ∉ C) (hd : d ∉ C)
    (h : F (insert a (insert d C)))
    (hs : insert (a,false) (insert (d,false) (tag b C)) ⊆ S) :
    Lift S Prod.fst F (insert (a,false) (insert (d,false) (tag b C))) := by
  refine ⟨hs,?_,by simpa only [image_insert,tag_image] using h⟩
  have has : ∀ x ∈ tag b C, x.1 ≠ a ∧ x.1 ≠ d := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ⟨fun h => ha (h ▸ he),fun h => hd (h ▸ he)⟩
  intro x hx y hy eq
  simp only [mem_coe,mem_insert] at hx hy
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · rfl
  · exact congrArg (fun t => (t,false)) eq
  · exact False.elim ((has _ hy).1 eq.symm)
  · exact congrArg (fun t => (t,false)) eq
  · rfl
  · exact False.elim ((has _ hy).2 eq.symm)
  · exact False.elim ((has _ hx).1 eq)
  · exact False.elim ((has _ hx).2 eq)
  · exact tag_inj b C hx hy eq

lemma tag_upper {S : Finset (α × Bool)} {b : Bool}
    (hrep : Presented E F r L cap) (ha : A ∈ L) (hs : ∀ x ∈ S, x.1 ∈ E)
    (ht : tag b C ⊆ S) (hc : (C ∩ A).card + 1 = cap A) :
    ∀ T, Lift S Prod.fst F T →
    (T ∩ fibre S Prod.fst A).card ≤ (tag b C ∩ fibre S Prod.fst A).card + 1 := by
  rintro T ⟨h,i,g⟩
  rw [lift_card h i,lift_card ht (tag_inj b C),tag_image,hc]
  have sub : T.image Prod.fst ⊆ E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hs _ (h hz)
  exact ((hrep _ sub).mp g).2 A ha

def WidthTwo (E : Finset α) (F : Finset α → Prop) : Prop :=
  ∀ S : Finset (α × Bool), (∀ x ∈ S, x.1 ∈ E) →
    Packs (Lift S Prod.fst F) 2 S → Realized S (Removable (Lift S Prod.fst F) 1 S)


set_option maxHeartbeats 2000000 in
theorem test_implies_compatible (hrep : Presented E F r L cap)
    (hset : ∀ A ∈ L, A ⊆ E) (hcorn : ∀ A ∈ L, Corners E F A (cap A))
    (h : WidthTwo E F) (A : Finset α) (ha : A ∈ L) (B : Finset α) (hb : B ∈ L) :
    Compatible E A B := by
  by_contra bad
  unfold Compatible at bad
  simp only [not_or,not_disjoint_iff,not_subset] at bad
  obtain ⟨⟨u,ua,ub⟩,⟨w,wa,wb⟩,⟨v,vb,va⟩,q,qe,qab⟩ := bad
  obtain ⟨qa,qb⟩ := not_or.mp (mt mem_union.mpr qab)
  have eu := hset _ ha ua
  have ew := hset _ ha wa
  have ev := hset _ hb vb
  have huv : u ≠ v := fun e => va (e ▸ ua)
  have huw : u ≠ w := fun e => wb (e ▸ ub)
  have hvq : v ≠ q := fun e => qb (e ▸ vb)
  have hwq : w ≠ q := fun e => qa (e ▸ wa)
  obtain ⟨C,cs,uc,vc,wc,qc,cnt,ca,cb⟩ :=
    hcorn _ hb u ub v vb huv w (mem_sdiff.mpr ⟨ew,wb⟩) q (mem_sdiff.mpr ⟨qe,qb⟩) hwq
  obtain ⟨X,xs,ux,wx,vx,qx,xnt,xa,xb⟩ :=
    hcorn _ ha u ua w wa huw v (mem_sdiff.mpr ⟨ev,va⟩) q (mem_sdiff.mpr ⟨qe,qa⟩) hvq
  rw [insert_comm w v] at xb
  let S := insert (u,false) (insert (v,false) (insert (w,false) (insert (q,false)
    (tag false C ∪ tag true X))))
  have d : Disjoint (tag false C) (tag true X) := by
    refine disjoint_left.mpr ?_
    intro x h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    obtain ⟨j,_,e⟩ := mem_image.mp h2
    cases e
  have ds : ∀ x ∈ S, x.1 ∈ E := by
    intro x hx
    simp only [S,mem_insert,mem_union] at hx
    rcases hx with rfl|rfl|rfl|rfl|hx|hx
    · exact eu
    · exact ev
    · exact ew
    · exact qe
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact cs hi
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact xs hi
  have us : (u,false) ∈ S := by simp [S]
  have vs : (v,false) ∈ S := by simp [S]
  have ws : (w,false) ∈ S := by simp [S]
  have qs : (q,false) ∈ S := by simp [S]
  have ct : tag false C ⊆ S := by
    intro x hx
    simp [S,hx]
  have xt : tag true X ⊆ S := by
    intro x hx
    simp [S,hx]
  have nz : ∀ {T : Finset α} {b : Bool}, u ∉ T → v ∉ T → w ∉ T → q ∉ T →
      ∀ x ∈ tag b T, x ≠ (u,false) ∧ x ≠ (v,false) ∧ x ≠ (w,false) ∧ x ≠ (q,false) := by
    intro T b h1 h2 h3 h4 x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [ne_eq,Prod.mk.injEq]
    exact ⟨fun h => h1 (h.1 ▸ hi),fun h => h2 (h.1 ▸ hi),
      fun h => h3 (h.1 ▸ hi),fun h => h4 (h.1 ▸ hi)⟩
  have result := crossing_obstruction (u:=(u,false)) (v:=(v,false)) (w:=(w,false)) (q:=(q,false))
    (U:=fibre S Prod.fst A) (V:=fibre S Prod.fst B)
    (F:=Lift S Prod.fst F) d
    (mem_filter.mpr ⟨us,ua⟩) (mem_filter.mpr ⟨us,ub⟩)
    (fun a => va (mem_filter.mp a).2) (mem_filter.mpr ⟨vs,vb⟩)
    (mem_filter.mpr ⟨ws,wa⟩) (fun a => wb (mem_filter.mp a).2)
    (fun a => qa (mem_filter.mp a).2) (fun a => qb (mem_filter.mp a).2)
    (nz uc vc wc qc) (nz ux vx wx qx)
    (tag_upper hrep ha ds xt xnt) (tag_upper hrep hb ds ct cnt)
    (lift_pair uc qc ca (insert_subset us (insert_subset qs ct)))
    (lift_pair vx wx xb (insert_subset vs (insert_subset ws xt)))
    (lift_pair vc wc cb (insert_subset vs (insert_subset ws ct)))
    (lift_pair ux qx xa (insert_subset us (insert_subset qs xt)))
  exact result.2 (h S ds result.1).exchanges

/-- For a rank presentation with simultaneous completions in the two
minors, checking just two copies per element detects every obstruction. -/
theorem width_two_iff (hrep : Presented E F r L cap)
    (hset : ∀ A ∈ L, A ⊆ E) (hcorn : ∀ A ∈ L, Corners E F A (cap A)) :
    WidthTwo E F ↔ ∀ A ∈ L, ∀ B ∈ L, Compatible E A B := by
  refine ⟨test_implies_compatible hrep hset hcorn, ?_⟩
  intro h S hs hp
  exact all_labels hrep h hs 1 hp

theorem from_width_two (hrep : Presented E F r L cap)
    (hset : ∀ A ∈ L, A ⊆ E) (hcorn : ∀ A ∈ L, Corners E F A (cap A))
    (h : WidthTwo E F) {S : Finset β} {π : β → α} (he : ∀ x ∈ S, π x ∈ E)
    (m : ℕ) (hs : Packs (Lift S π F) (m+1) S) :
    Realized S (Removable (Lift S π F) m S) :=
  all_labels hrep ((width_two_iff hrep hset hcorn).mp h) he m hs

end RotaSeries.P10
