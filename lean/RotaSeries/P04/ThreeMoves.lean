module
public import RotaSeries.P04.ThreeBad

/-! The three-column reassignment as three legal swaps of individual labels. -/

@[expose] public section

namespace RotaSeries.P04.ThreeColumns

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m r : ℕ}
    {E : Finset α} {col : α → Fin m} {v : α → β}
    {X D : Fin m → Finset α} {Y Z : Fin m → Finset β}
    {i j k : Fin m} {good : Finset β → Prop} {t w : β}



private lemma absent_after {S : Finset α} {x y z : α} (h : col x ∉ S.image col)
    (hy : y ∈ S) (he : col y = col z) :
    col x ∉ (sw S y z).image col := by
  intro hh
  obtain ⟨a,ha,hc⟩ := mem_image.mp hh
  rcases mem_insert.mp ha with rfl|ha
  · exact h (mem_image.mpr ⟨y,hy,he.trans hc⟩)
  · exact h (mem_image.mpr ⟨_,(mem_erase.mp ha).2,hc⟩)

private lemma two_swaps {S : Finset β} {x y z : β} (hy : y ∉ S) :
    sw (sw S x y) y z = sw S x z := by
  simp [sw,erase_insert (show y ∉ S.erase x by simp [hy])]

/-- Reassign a,b,c,d with colours a=b and c=d. The first two swaps
are monochromatic. The last one trades the two missing colours. -/
theorem Realizes.reassign (p : Realizes E col v r X Y)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b c d : α}
    (ha : a ∈ X i) (hb : b ∈ X j) (hc : c ∈ X k) (hd : d ∈ X j)
    (aj : v a ∉ Y j) (cj : v c ∉ Y j)
    (bi : v b ∉ Y i) (bk : v b ∉ Y k) (di : v d ∉ Y i) (dk : v d ∉ Y k)
    (ac : v a ≠ v c) (bd : v b ≠ v d)
    (ab : col a = col b) (cd : col c = col d)
    (mb : col b ∉ (X k).image col) (md : col d ∉ (X i).image col) :
    ∃ T, (directions E col v r).legal T ∧
      T i = sw (Y i) (v a) (v d) ∧
      T j = sw (sw (Y j) (v b) (v a)) (v d) (v c) ∧
      T k = sw (Y k) (v c) (v b) ∧
      ∀ u, u ≠ i → u ≠ j → u ≠ k → T u = Y u := by
  obtain ⟨L,U,q,li,lj,lo,ui,uj,uo⟩ := p.move hij ha hb aj bi (Or.inl ab)
  have dl : d ∈ L j := by
    rw [lj]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => bd (congrArg v e.symm),hd⟩)
  have cl : c ∈ L k := by rw [lo k hik.symm hjk.symm];exact hc
  have ndu : v d ∉ U k := by rw [uo k hik.symm hjk.symm];exact dk
  have ncu : v c ∉ U j := by simp [uj,sw,cj,ac.symm]
  obtain ⟨M,V,s,_,mk,mo,vj,vk,vo⟩ := q.move hjk dl cl ndu ncu (Or.inl cd.symm)
  have bm : b ∈ M i := by rw [mo i hij hik,li];exact mem_insert_self _ _
  have dm : d ∈ M k := by rw [mk];exact mem_insert_self _ _
  have nbv : v b ∉ V k := by simp [vk,uo k hik.symm hjk.symm,sw,bk,bd]
  have ndv : v d ∉ V i := by simp [vo i hij hik,ui,sw,di,bd.symm]
  have hcan : Allowed col (M i) (M k) b d := by
    right
    rw [mo i hij hik,li,mk,lo k hik.symm hjk.symm]
    exact ⟨absent_after mb hc cd,absent_after md ha ab⟩
  obtain ⟨_,T,u,_,_,_,ti,tk,to'⟩ := s.move hik bm dm nbv ndv hcan
  refine ⟨T,u.legal,?_,?_,?_,?_⟩
  · rw [ti,vo i hij hik,ui,two_swaps bi]
  · rw [to' j hij.symm hjk,vj,uj]
  · rw [tk,vk,uo k hik.symm hjk.symm,two_swaps dk]
  · intro z zi zj zk
    rw [to' z zi zk,vo z zj zk,uo z zi zj]

/-- A finite list of each column's directions, including the special slot. -/
def withHead {ι : Type*} (t : β) (g : ι → β) : Option ι → β
  | none => t
  | some x => g x

def Lists {ι : Type*} (f : Option ι → β) (Y : Finset β) :=
  Function.Injective f ∧ ∀ a, a ∈ Y ↔ ∃ x, f x = a

lemma list_of {ι : Type*} {f : ι → β} {S : Finset β}
    (inj : Function.Injective f) (ht : t ∈ S) (hne : ∀ x, f x ≠ t)
    (mem : ∀ x, f x ∈ S) (all : ∀ a ∈ S, a ≠ t → ∃ x, f x = a) :
    Lists (withHead t f) S := by
  constructor
  · rintro (_|x) (_|y) e
    · rfl
    · exact (hne y e.symm).elim
    · exact (hne x e).elim
    · exact congrArg some (inj e)
  · intro a
    constructor
    · intro ha
      by_cases eq : a=t
      · exact ⟨none,eq.symm⟩
      obtain ⟨x,hx⟩ := all a ha eq
      exact ⟨some x,hx⟩
    · rintro ⟨_|x,rfl⟩
      · exact ht
      · exact mem x

lemma Frame.lists (f : Frame Y i j k t w) (e : Matching Y i j) :
    Lists (withHead t (fun x : Left Y i j => x.val)) (Y i) ∧
    Lists (withHead t (fun x => (e x).val)) (Y j) ∧
    Lists (withHead w (fun x : Left Y i j => x.val)) (Y k) := by
  have xi (x : Left Y i j) := (mem_sdiff.mp x.property).1
  have xj (x : Left Y i j) := (mem_sdiff.mp x.property).2
  have yi (x : Left Y i j) := (mem_sdiff.mp (e x).property).2
  have yj (x : Left Y i j) := (mem_sdiff.mp (e x).property).1
  refine ⟨list_of Subtype.val_injective f.ti (fun x h => xj x (h.symm ▸ f.tj)) xi ?_,
    list_of (fun _ _ h => e.injective (Subtype.ext h)) f.tj
      (fun x h => yi x (h.symm ▸ f.ti)) yj ?_,
    list_of Subtype.val_injective f.wk (fun x h => f.wi (h ▸ xi x)) f.ak ?_⟩
  · intro a ha ht
    have hn : a ∉ Y j := fun h => ht (mem_singleton.mp (f.inter ▸
      (mem_inter.mpr ⟨ha,h⟩ : a ∈ Y i ∩ Y j)))
    exact ⟨⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩,rfl⟩
  · intro a ha ht
    have hn : a ∉ Y i := fun h => ht (mem_singleton.mp (f.inter ▸
      (mem_inter.mpr ⟨h,ha⟩ : a ∈ Y i ∩ Y j)))
    obtain ⟨u,hu⟩ := e.surjective ⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩
    exact ⟨u,congrArg Subtype.val hu⟩
  · intro a ha hn
    have hj := disjoint_left.mp f.dis.symm ha
    rw [f.third] at ha
    exact ⟨⟨a,mem_sdiff.mpr ⟨(mem_erase.mp ((mem_insert.mp ha).resolve_left hn)).2,hj⟩⟩,rfl⟩

lemma Realizes.ink_list {ι : Type*} {f : Option ι → β}
    (p : Realizes E col v r X Y) (hf : Lists f (Y i)) :
    Function.Injective (ink X col v i ∘ f) ∧
    ∀ c, c ∈ (X i).image col ↔ c ∈ Set.range (ink X col v i ∘ f) := by
  have hm (x : Option ι) := (hf.2 (f x)).mpr ⟨x,rfl⟩
  constructor
  · exact fun x y h => hf.1 (p.colour_inj (hm x) (hm y) h)
  · intro c
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨x,hx⟩ := (hf.2 _).mp (p.mem ha)
      exact ⟨x,by rw [Function.comp_apply,hx,p.ink_eq ha]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨a,ha,_,hc⟩ := p.carrier (hm x)
      exact mem_image.mpr ⟨_,ha,hc⟩

end RotaSeries.P04.ThreeColumns
