module
public import RotaSeries.P08.RowLatin

/-! Place the two moving trees on the same vertex set as the fixed
subarray. All permutations act on original edge labels. -/
@[expose] public section
namespace RotaSeries.P08.Rows
open scoped Classical
variable {X C : Type} {F : Formula X C} {S : Cycles (label F)} {mark : Pos C → Centre}
variable {H : Panel C}

def occ (p : Pos C) : Slot C := .inl (p,0)
lemma occ_injective : Function.Injective (@occ C) := fun _ _ e => by simpa [occ] using e

noncomputable def index (b : Bool) : Equiv.Perm (Leaf C) :=
  Equiv.prodCongr (Equiv.refl _) (if b then Equiv.swap 0 1 else Equiv.refl _)

noncomputable def movable (b : Bool) (change : Option (Pos C)) : Slot C → Cell (Leaf C)
  | .inl l =>
    (.inl (if l.2=0 ∧ change ≠ some l.1 then none else some (!b)),.inr (index b l))
  | .inr k => (.inl none,.inl (some k))

lemma moving_tree (b : Bool) (p : Option (Pos C)) : crossesAll (movable b p) := by
  intro c ok
  have core (a : Centre) : c (.inl a) = c (.inl none) := by
    cases a with
    | none => rfl
    | some a => exact (ok (.inr a)).symm
  have every (v) : c v = c (.inl none) := by
    rcases v with a | l
    · exact core a
    obtain ⟨x,rfl⟩ := (index b).surjective l
    exact (ok (.inl x)).symm.trans (core _)
  exact fun v w => (every v).trans (every w).symm

noncomputable abbrev moveA (C : Type) := @movable C false none
noncomputable abbrev moveB (C : Type) : Slot C → Cell (Leaf C) := fun t => movable true none (Sum.map id Bool.not t)

noncomputable def put (A : Equiv.Perm (Pos C)) : Equiv.Perm (Slot C) :=
  Equiv.sumCongr (Equiv.prodCongrLeft (fun i : Fin 4 => if i=0 then A else Equiv.refl _))
    (Equiv.refl _)

lemma put_occ (A : Equiv.Perm (Pos C)) (p : Pos C) : put A (occ p) = occ (A p) := by
  simp [occ,put]

lemma put_fix (A : Equiv.Perm (Pos C)) (t : Slot C) (h : ∀ p, t ≠ occ p) : put A t = t := by
  rcases t with ⟨p,i⟩ | b
  · have ne : i ≠ 0 := fun e => h p (by rw [e];rfl)
    simp [put,ne]
  rfl

def OK (H : Panel C) (A B : Slot C → Cell (Leaf C)) :=
  ∀ t, TreePair (H t) (A t) (B t)

lemma rest (h : Ready H (zone F S mark)) (t : Slot C) (ht : ∀ p, t ≠ occ p) :
    TreePair (H t) (moveA C t) (moveB C t) := by
  apply (collapse (h.forest _ ) _ _).mpr
  rcases t with ⟨p,i⟩ | b
  · have ne : i ≠ 0 := fun e => ht p (by rw [e];rfl)
    fin_cases i
    · exact False.elim (ne rfl)
    all_goals
      simpa [push,proj,moveA,moveB,movable,index,slotZone,zone,Equiv.swap_apply_def] using pair_good
  · cases b
    · exact (pair_none _ _).mpr ⟨false,true,rfl,rfl,by decide⟩
    exact (pair_none _ _).mpr ⟨true,false,rfl,rfl,by decide⟩

lemma second_tree : crossesAll (moveB C) := by
  intro c h
  apply moving_tree (C:=C) true none c
  rintro (l|b)
  · exact h (.inl l)
  cases b
  · exact h (.inr true)
  exact h (.inr false)

noncomputable def leafEdge : Edge C → Cell (Leaf C)
  | .inl p => moveA C (occ p)
  | .inr p => moveB C (occ p)

lemma project_occ (p : Pos C) (a : Edge C) :
    push (proj (zone F S mark (p,0))) (leafEdge a) = (none,link F S p a) := by
  cases a <;> simp [push,proj,leafEdge,moveA,moveB,movable,occ,index,zone]

lemma occurrence (h : Ready H (zone F S mark)) (p : Pos C) (a b : Edge C) :
    TreePair (H (occ p)) (leafEdge a) (leafEdge b) ↔ spans (link F S p a) (link F S p b) := by
  rw [occ,collapse (h.1 (p,0)),project_occ,project_occ,pair_none]

lemma outside (t : Slot C) (ht : ∀ p, t ≠ occ p) (a : Edge C) :
    push (proj (slotZone (zone F S mark) t)) (leafEdge a) = (none,none) := by
  rcases t with ⟨p,i⟩|b
  · have ne : i ≠ 0 := fun e => ht p (by rw [e];rfl)
    cases a <;> simp [push,proj,leafEdge,moveA,moveB,movable,occ,index,slotZone,zone,ne]
  cases a <;> simp [push,proj,leafEdge,moveA,moveB,movable,occ,index,slotZone]

lemma restrict_perm {P T : Type} [Finite P] {f : P → T} (hi : Function.Injective f)
    (u : Equiv.Perm T) (hg : ∀ t p, u t = f p → ∃ q, t = f q) :
    ∃ A : Equiv.Perm P, ∀ p, u (f p) = f (A p) := by
  choose a ha using (fun p => hg (u.symm (f p)) p (u.apply_symm_apply _))
  have inj : Function.Injective a := fun i j e => hi (u.symm.injective (by rw [ha,ha,e]))
  let b := Equiv.ofBijective a (Finite.injective_iff_bijective.mp inj)
  refine ⟨b.symm,fun p => ?_⟩
  have eq : u.symm (f (b.symm p)) = f p := (ha _).trans (congrArg f (b.apply_symm_apply p))
  exact u.eq_symm_apply.mp eq.symm

theorem faithful [Fintype C] (h : Ready H (zone F S mark)) :
    (∃ σ τ : Equiv.Perm (Slot C), OK H (moveA C ∘ σ) (moveB C ∘ τ)) ↔ ∃ A B, Fits F S A B := by
  classical
  constructor
  · rintro ⟨σ,τ,valid⟩
    obtain ⟨A,ha⟩ := restrict_perm occ_injective σ (by
      intro t p e
      by_contra! nog
      have bad := ((collapse (h.forest t) _ _).mp (valid t)).left
      simp only [Function.comp_apply,e] at bad
      have eq := outside (F:=F) (S:=S) (mark:=mark) t nog (.inl p)
      change push (proj (slotZone (zone F S mark) t)) (moveA C (occ p)) = (none,none) at eq
      rw [eq] at bad
      exact bad rfl)
    obtain ⟨B,hb⟩ := restrict_perm occ_injective τ (by
      intro t p e
      by_contra! nog
      have bad := ((collapse (h.forest t) _ _).mp (valid t)).symm.left
      simp only [Function.comp_apply,e] at bad
      have eq := outside (F:=F) (S:=S) (mark:=mark) t nog (.inr p)
      change push (proj (slotZone (zone F S mark) t)) (moveB C (occ p)) = (none,none) at eq
      rw [eq] at bad
      exact bad rfl)
    have ab (p) : spans (link F S p (.inl (A p))) (link F S p (.inr (B p))) := by
      apply (occurrence h _ _ _).mp
      have z := valid (occ p)
      rw [Function.comp_apply,Function.comp_apply,ha,hb] at z
      exact z
    have aa (p) : A p = p ∨ A p = S.next p := by
      obtain ⟨x,_,u,_⟩ := ab p
      by_contra e; simp [link,e] at u
    have bb (p) : (B p).1 = p.1 := by
      obtain ⟨_,y,_,v,_⟩ := ab p
      by_contra e; simp [link,e] at v
    let b (c : C) (k : Fin 3) := (B (c,k)).2
    have eq (c k) : B (c,k) = (c,b c k) := Prod.ext (bb _) rfl
    have inj (c) : Function.Injective (b c) := by
      intro i j e
      exact (Prod.mk.inj (B.injective (by rw [eq,eq,e] : B (c,i) = B (c,j)))).2
    let R := fun c => Equiv.ofBijective (b c) (Finite.injective_iff_bijective.mp (inj c))
    refine ⟨A,R,aa,fun c k => (solves_iff F S A R c k (aa _)).mp ?_⟩
    have h' := ab (c,k)
    rw [eq] at h'
    exact h'
  rintro ⟨A,B,aa,bb⟩
  refine ⟨put A,put (Equiv.prodCongrRight B),?_⟩
  intro t
  by_cases g : ∃ p, t = occ p
  · obtain ⟨⟨c,k⟩,rfl⟩ := g
    rw [Function.comp_apply,Function.comp_apply,put_occ,put_occ]
    exact (occurrence h (c,k) (.inl (A (c,k))) (.inr (c,B c k))).mpr
      ((solves_iff _ _ A B _ _ (aa _)).mpr (bb _ _))
  rw [Function.comp_apply,Function.comp_apply,put_fix _ t (not_exists.mp g),
    put_fix _ t (not_exists.mp g)]
  exact rest h _ (not_exists.mp g)

end RotaSeries.P08.Rows
