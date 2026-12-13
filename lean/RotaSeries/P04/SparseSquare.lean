module
public import RotaSeries.P04.SparseCross
public import RotaSeries.P04.Square

/-!
# The square of two disjoint switches

A position is indexed by its original direction. A change outside
the bad column preserves the set of available partners, so the four
corners of a square can all use the same index type.
-/

@[expose] public section
namespace RotaSeries.P04.SparseContext
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι] {m r : ℕ}
    {A B T U E : Finset α} {F : Switching α m r} {good : Finset α → Prop}
    {C D : Fin m → Finset α} {i j k : Fin m} {x : ι → α} {a b : α}

structure Frame (A B T U : Finset α) (x : ι → α) : Prop where
  inj : Function.Injective x
  range_eq : univ.image x = B \ A
  common : A ∩ B = T
  available : A \ B = U

def invalid (E : Finset α) (r : ℕ) (good : Finset α → Prop) (X : Finset α) :=
  X ⊆ E ∧ X.card = r ∧ ¬good X

lemma invalid_separate (ctx : SparseContext F E good) :
    ∀ X Y, invalid E r good X → invalid E r good Y → (X \ Y).card ≠ 1 := by
  rintro X Y ⟨hx,hx',hbad⟩ ⟨hy,hy',hbad'⟩ hd
  exact hbad' (ctx.nonadj _ hx _ hy hx' hy' hd hbad)

lemma Frame.mem (fr : Frame A B T U x) (p : ι) : x p ∈ B \ A :=
  fr.range_eq ▸ mem_image_of_mem x (mem_univ p)

lemma Frame.remaining (fr : Frame A B T U x) (S : Finset ι) :
    B \ S.image x = T ∪ (univ \ S).image x := by
  rw [← fr.common]
  ext y
  constructor
  · intro h
    obtain ⟨hy,hn⟩ := mem_sdiff.mp h
    by_cases ha : y ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨ha,hy⟩)
    have he : y ∈ univ.image x := by rw [fr.range_eq]; exact mem_sdiff.mpr ⟨hy,ha⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,fun h => hn (mem_image_of_mem _ h)⟩))
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨ha,hb⟩ := mem_inter.mp h
      refine mem_sdiff.mpr ⟨hb,?_⟩
      intro hm
      obtain ⟨p,_,rfl⟩ := mem_image.mp hm
      exact (mem_sdiff.mp (fr.mem p)).2 ha
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp (fr.mem p)).1,?_⟩
      intro hm
      obtain ⟨q,hq,he⟩ := mem_image.mp hm
      exact (mem_sdiff.mp hp).2 (fr.inj he ▸ hq)

lemma corner (ctx : SparseContext F E good) (l : OneBad F good C i) (hij : i ≠ j)
    (fr : Frame (C i) (C j) T U x) :
    ∃ h, Corner T U (invalid E r good) x h := by
  obtain ⟨e,hs⟩ := ctx.cube.all l.ok hij
  let g (p : ι) := e.symm (⟨x p,fr.mem p⟩ : ↥(C j \ C i))
  let h (p : ι) := (g p).val
  have eg (p : ι) : (e (g p)).val = x p := by simp [g]
  have ig : Function.Injective g := fun p q he => fr.inj
    ((eg p).symm.trans ((congrArg (fun z => (e z).val) he).trans (eg q)))
  have sg : Function.Surjective g := by
    intro a
    have he : (e a).val ∈ univ.image x := by rw [fr.range_eq]; exact (e a).property
    obtain ⟨p,_,hp⟩ := mem_image.mp he
    exact ⟨p,e.injective (Subtype.ext ((eg p).trans hp))⟩
  have hm (p : ι) : h p ∈ C i \ C j := (g p).property
  refine ⟨h,⟨?_,?_,fr.inj⟩,?_,?_,?_,?_⟩
  · intro p hp
    rw [← fr.common] at hp
    exact (mem_sdiff.mp (fr.mem p)).2 (mem_inter.mp hp).1
  · intro p q he
    exact (mem_sdiff.mp (fr.mem p)).2 (he.symm ▸ (mem_sdiff.mp (hm q)).1)
  · intro p hp
    rw [← fr.common] at hp
    exact (mem_sdiff.mp (hm p)).2 (mem_inter.mp hp).2
  · exact fun p q he => ig (Subtype.ext he)
  · rw [← fr.available]
    ext a
    constructor
    · intro hh
      obtain ⟨p,_,rfl⟩ := mem_image.mp hh
      exact hm p
    · intro ha
      obtain ⟨p,hp⟩ := sg ⟨a,ha⟩
      exact mem_image.mpr ⟨p,mem_univ _,congrArg Subtype.val hp⟩
  · intro S hodd
    obtain ⟨D,hd,_,_,dj⟩ := hs (S.image g)
    have he : (S.image g).card % 2 = 1 := by rw [card_image_of_injective _ ig,hodd]
    have hbad := ((ctx.parity l hij e hs (S.image g)).2 he).2
    have eq1 : (S.image g).image (fun t => (e t).val) = S.image x := by
      rw [image_image]
      exact image_congr (fun p _ => eg p)
    have eq2 : (S.image g).image Subtype.val = S.image h := by rw [image_image];rfl
    have hbad' : ¬good (D j) := by rw [dj]; exact hbad
    rw [eq1,eq2,fr.remaining] at dj
    rw [← show D j = partnerSet T x h S from dj]
    exact ⟨ctx.inside hd _,F.size hd _,hbad'⟩

def replaceAt (x : ι → α) (p : ι) (a : α) (q : ι) := if q = p then a else x q

lemma Frame.replace (fr : Frame A B T U x) (p : ι)
    (ha : a ∉ A) (hb : a ∉ B) :
    Frame A (sw B (x p) a) T U (replaceAt x p a) ∧
    DiffersAt p x (replaceAt x p a) := by
  have hp : x p ∉ A := (mem_sdiff.mp (fr.mem p)).2
  have hne (q : ι) : x q ≠ a := fun he => hb (he ▸ (mem_sdiff.mp (fr.mem q)).1)
  refine ⟨⟨?_,?_,?_,?_⟩,by simp [DiffersAt,replaceAt,hne p];grind⟩
  · intro y z he
    unfold replaceAt at he
    split_ifs at he
    · exact ‹y = p›.trans ‹z = p›.symm
    · exact False.elim (hne z he.symm)
    · exact False.elim (hne y he)
    · exact fr.inj he
  · ext z
    constructor
    · intro hz
      obtain ⟨q,_,rfl⟩ := mem_image.mp hz
      by_cases hq : q = p
      · simp [replaceAt,hq,sw,ha]
      have hh := mem_sdiff.mp (fr.mem q)
      exact mem_sdiff.mpr (by
        simp only [replaceAt,ite_eq_right hq]
        exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨fr.inj.ne hq,hh.1⟩),hh.2⟩)
    · intro hz
      obtain ⟨hy,hzA⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp hy with rfl|h'
      · exact mem_image.mpr ⟨p,mem_univ _,by simp [replaceAt]⟩
      obtain ⟨hn,hb'⟩ := mem_erase.mp h'
      have hm : z ∈ univ.image x := by rw [fr.range_eq]; exact mem_sdiff.mpr ⟨hb',hzA⟩
      obtain ⟨q,_,rfl⟩ := mem_image.mp hm
      have hq : q ≠ p := fun he => hn (congrArg x he)
      exact mem_image.mpr ⟨q,mem_univ _,by simp [replaceAt,hq]⟩
  · rw [← fr.common]
    ext z
    simp only [sw,mem_insert,mem_erase,mem_inter]
    grind
  · rw [← fr.available]
    ext z
    simp only [sw,mem_insert,mem_erase,mem_sdiff]
    grind

structure Changed (F : Switching α m r) (C D : Fin m → Finset α)
    (j k : Fin m) (a b : α) : Prop where
  src : a ∈ C j \ C k
  dst : b ∈ C k \ C j
  ok : F.legal D
  same : ∀ t, t ≠ j → t ≠ k → D t = C t
  left : D j = sw (C j) a b
  right : D k = sw (C k) b a

lemma Changed.still {c d : α} (s : Changed F C D j k a b)
    (hc : c ∈ C j \ C k) (hd : d ∈ C k \ C j) (hne : c ≠ a) (hne' : d ≠ b) :
    c ∈ D j \ D k ∧ d ∈ D k \ D j := by
  have hcb : c ≠ b := fun h => (mem_sdiff.mp s.dst).2 (h ▸ (mem_sdiff.mp hc).1)
  have hda : d ≠ a := fun h => (mem_sdiff.mp s.src).2 (h ▸ (mem_sdiff.mp hd).1)
  rw [s.left,s.right]
  simp [sw,hne,hne',hcb,hda,(mem_sdiff.mp hc).1,(mem_sdiff.mp hc).2,
    (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2]

lemma Changed.single (h : a ∈ C j \ C k) (h' : b ∈ C k \ C j)
    (hd : F.legal D) (dk : ∀ t, t ≠ j → t ≠ k → D t = C t)
    (dj : D j = sw (C j) a b) (dk' : D k = sw (C k) b a) :
    Changed F C D j k a b := ⟨h,h',hd,dk,dj,dk'⟩

lemma square_contradiction (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hik : i ≠ k) {D' W : Fin m → Finset α} {c d : α}
    (s : Changed F C D j k a b) (t : Changed F C D' j k c d)
    (u : Changed F D W j k c d)
    (hne : a ≠ c) (ha : a ∉ C i) (hb : b ∉ C i) (hc : c ∉ C i) (hd : d ∉ C i) :
    False := by
  have l1 := ctx.outside l hij hik s.src s.dst ha hb s.ok s.same s.left s.right
  have l2 := ctx.outside l hij hik t.src t.dst hc hd t.ok t.same t.left t.right
  have l3 := ctx.outside l1 hij hik u.src u.dst
    (by rwa [s.same i hij hik]) (by rwa [s.same i hij hik]) u.ok u.same u.left u.right
  let I := ↥(C j \ C i)
  let p : I := ⟨a,mem_sdiff.mpr ⟨(mem_sdiff.mp s.src).1,ha⟩⟩
  let q : I := ⟨c,mem_sdiff.mpr ⟨(mem_sdiff.mp t.src).1,hc⟩⟩
  have hpq : p ≠ q := fun h => hne (congrArg Subtype.val h)
  let x : I → α := Subtype.val
  let y := replaceAt x p b
  let z := replaceAt x q d
  let w := replaceAt y q d
  let T := C i ∩ C j
  let U := C i \ C j
  have fr : Frame (C i) (C j) T U x :=
    ⟨Subtype.val_injective,by ext; simp [x,I],rfl,rfl⟩
  have fy : Frame (D i) (D j) T U y ∧ DiffersAt p x y := by
    rw [s.same i hij hik,s.left]
    exact fr.replace p hb (mem_sdiff.mp s.dst).2
  have fz : Frame (D' i) (D' j) T U z ∧ DiffersAt q x z := by
    rw [t.same i hij hik,t.left]
    exact fr.replace q hd (mem_sdiff.mp t.dst).2
  have fw : Frame (W i) (W j) T U w ∧ DiffersAt q y w := by
    have hyq : y q = c := by simp [y,replaceAt,hpq.symm,x,q]
    rw [u.same i hij hik,u.left,← hyq]
    exact fy.1.replace q (by rwa [s.same i hij hik]) (mem_sdiff.mp u.dst).2
  have zw : DiffersAt p z w := by
    constructor
    · simp only [w,z,y,replaceAt,ite_eq_right hpq,ite_true]
      exact fun h => (mem_sdiff.mp s.dst).2 (h ▸ (mem_sdiff.mp (fr.mem p)).1)
    · intro a hap
      simp [w,z,y,replaceAt,hap]
  obtain ⟨f,hf⟩ := ctx.corner l hij fr
  obtain ⟨g,hg⟩ := ctx.corner l1 hij fy.1
  obtain ⟨h,hh⟩ := ctx.corner l2 hij fz.1
  obtain ⟨r',hr'⟩ := ctx.corner l3 hij fw.1
  exact no_square ctx.invalid_separate hpq hf hg hh hr' fy.2 fw.2 fz.2 zw

lemma change_one {δ : Type*} [DecidableEq δ] (X : Finset α) (f g : δ → α) (p : δ) :
    change X f g {p} = sw X (f p) (g p) := by
  simp [change,sw,sdiff_singleton_eq_erase]

lemma change_two {δ : Type*} [DecidableEq δ] (X : Finset α) (f g : δ → α) (p q : δ)
    (hne : f q ≠ g p) :
    change X f g {p,q} = sw (sw X (f p) (g p)) (f q) (g q) := by
  ext a
  simp only [change,sw,image_insert,image_singleton,mem_union,mem_insert,mem_singleton,
    mem_sdiff,mem_erase]
  grind

lemma pick_change {δ : Type*} [DecidableEq δ]
    (f g : δ → α) (h1 : ∀ p, f p ∈ C j \ C k) (h2 : ∀ p, g p ∈ C k \ C j)
    (hs : ∀ S : Finset δ, ∃ D, F.legal D ∧ (∀ t, t ≠ j → t ≠ k → D t = C t) ∧
      D j = change (C j) f g S ∧ D k = change (C k) g f S) (p : δ) :
    ∃ D, Changed F C D j k (f p) (g p) := by
  obtain ⟨D,hd,dk,dj,dk'⟩ := hs {p}
  rw [change_one] at dj dk'
  exact ⟨D,h1 p,h2 p,hd,dk,dj,dk'⟩

lemma pick_square {δ : Type*} [DecidableEq δ]
    (f g : δ → α) (h1 : ∀ p, f p ∈ C j \ C k) (h2 : ∀ p, g p ∈ C k \ C j)
    (hs : ∀ S : Finset δ, ∃ D, F.legal D ∧ (∀ t, t ≠ j → t ≠ k → D t = C t) ∧
      D j = change (C j) f g S ∧ D k = change (C k) g f S)
    {p q : δ} (hne : f q ≠ f p) (hne' : g q ≠ g p) (s : Changed F C D j k (f p) (g p)) :
    ∃ W, Changed F D W j k (f q) (g q) := by
  obtain ⟨W,hw,wk,wj,wk'⟩ := hs {p,q}
  obtain ⟨h3,h4⟩ := s.still (h1 q) (h2 q) hne hne'
  have hfg : f q ≠ g p := fun h => (mem_sdiff.mp (h2 p)).2 (h ▸ (mem_sdiff.mp (h1 q)).1)
  have hgf : g q ≠ f p := fun h => (mem_sdiff.mp (h1 p)).2 (h ▸ (mem_sdiff.mp (h2 q)).1)
  exact ⟨W,h3,h4,hw,fun a aj ak => (wk a aj ak).trans (s.same a aj ak).symm,
    by rw [wj,s.left,change_two _ _ _ _ _ hfg],by rw [wk',s.right,change_two _ _ _ _ _ hgf]⟩

theorem at_most_one (ctx : SparseContext F E good) (l : OneBad F good C i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ho : (C j \ C k).card % 2 = 1) :
    ((C j \ C k) \ C i).card ≤ 1 := by
  obtain ⟨e,hs⟩ := ctx.cube.all l.ok hjk
  let f : ↥(C j \ C k) → α := Subtype.val
  let g := fun p => (e p).val
  have h1 (p) : f p ∈ C j \ C k := p.property
  have h2 (p) : g p ∈ C k \ C j := (e p).property
  apply card_le_one.mpr
  intro a ha c hc
  by_contra hne
  obtain ⟨ha,hax⟩ := mem_sdiff.mp ha
  obtain ⟨hc,hcx⟩ := mem_sdiff.mp hc
  let p : ↥(C j \ C k) := ⟨a,ha⟩
  let q : ↥(C j \ C k) := ⟨c,hc⟩
  obtain ⟨D,s⟩ := pick_change f g h1 h2 hs p
  obtain ⟨D',t⟩ := pick_change f g h1 h2 hs q
  have hb := ctx.no_cross l hij hik hjk ho s.src s.dst s.ok s.same s.left s.right hax
  have hd := ctx.no_cross l hij hik hjk ho t.src t.dst t.ok t.same t.left t.right hcx
  have hne' : g q ≠ g p := fun h =>
    (Ne.symm hne) (congrArg Subtype.val (e.injective (Subtype.ext h)))
  obtain ⟨W,u⟩ := pick_square f g h1 h2 hs (p:=p) (q:=q) (Ne.symm hne) hne' s
  exact ctx.square_contradiction l hij hik s t u hne hax hb hcx hd

end RotaSeries.P04.SparseContext
