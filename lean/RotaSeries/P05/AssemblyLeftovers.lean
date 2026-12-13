module

public import RotaSeries.Common.Multigraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The final leftovers meet no small class twice. This gives a forest,
a rank identity and explicit cardinality bounds after contraction. -/
@[expose] public section
namespace RotaSeries.P05.Assembly

open Finset RotaSeries.Common RotaSeries.Common.FinMultigraph

variable {Q E V : Type*} (G : FinMultigraph Q E) (S : Finset E) (g : Q)

def Touches (e : E) (x : Q) : Prop := G.src e = x ∨ G.dst e = x

/-- The distinguished class g is the only one that may be reused. -/
def Fresh : Prop :=
  ∀ x, x ≠ g → ∀ e ∈ S, Touches G e x → ∀ f ∈ S, Touches G f x → e = f

theorem fresh_unique (h : Fresh G S g) {x y z : Q} (hx : x ≠ g)
    (hy : G.Adj S x y) (hz : G.Adj S x z) : y = z := by
  obtain ⟨e,he,he'⟩ := hy
  obtain ⟨f,hf,hf'⟩ := hz
  have hfe : e = f := h x hx e he
    (he'.elim (fun a => Or.inl a.1) (fun a => Or.inr a.2)) f hf
    (hf'.elim (fun a => Or.inl a.1) (fun a => Or.inr a.2))
  subst f
  rcases he' with ⟨a,b⟩|⟨a,b⟩ <;> rcases hf' with ⟨c,d⟩|⟨c,d⟩
  · exact b.symm.trans d
  · exact False.elim (G.loopless e (a.trans d.symm))
  · exact False.elim (G.loopless e (c.trans b.symm))
  · exact a.symm.trans c

theorem fresh_forest [DecidableEq E] (h : Fresh G S g) : G.IsForest S := by
  intro e he hreach
  have iso : ∀ x, x ≠ g → Touches G e x →
      ∀ y, G.Reachable (S.erase e) x y → x = y := by
    intro x hx ht y hp
    induction hp with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨f,hf,ha⟩ := step
      obtain ⟨hne,hm⟩ := mem_erase.mp hf
      exfalso
      apply hne
      exact (h x hx e he ht f hm
        (ha.elim (fun a => Or.inl (a.1.trans ih.symm))
          (fun a => Or.inr (a.2.trans ih.symm)))).symm
  by_cases hx : G.src e = g
  · have hy : G.dst e ≠ g := fun h => G.loopless e (hx.trans h.symm)
    exact G.loopless e (iso _ hy (Or.inr rfl) _ (Reachable.symm G hreach)).symm
  · exact G.loopless e (iso _ hx (Or.inl rfl) _ hreach)

theorem fresh_rank [Fintype Q] [DecidableEq Q] [DecidableEq E] (h : Fresh G S g) :
    G.numComp S - 1 = Fintype.card Q - 1 - S.card := by
  have hc := (numComp_add_card_eq_iff_isForest G S).mpr (fresh_forest G S g h)
  omega

theorem small_walk (h : Fresh G S g) {x y z : Q} (hx : x ≠ g) (hy : y ≠ g)
    (adj : G.Adj S x y) (walk : G.Reachable S x z) : z = x ∨ z = y := by
  induction walk with
  | refl => exact Or.inl rfl
  | tail _ step ih =>
    rcases ih with rfl|rfl
    · exact Or.inr (fresh_unique G S g h hx step adj)
    · exact Or.inl (fresh_unique G S g h hy step (Adj.symm G adj))

theorem star_walk (h : Fresh G S g) {x : Q} (walk : G.Reachable S g x) :
    x = g ∨ G.Adj S g x := by
  induction walk with
  | refl => exact Or.inl rfl
  | @tail y z _ step ih =>
    by_cases hy : y = g
    · exact Or.inr (hy ▸ step)
    · exact Or.inl (fresh_unique G S g h hy step (Adj.symm G (ih.resolve_left hy)))

variable [Fintype Q] [DecidableEq Q]

theorem small_component (h : Fresh G S g) {x : Q} (hg : g ∉ G.comp S x) :
    (G.comp S x).card ≤ 2 := by
  have hn := mt (mem_comp_iff G S x g).mpr hg
  have hx : x ≠ g := fun he => hn (he ▸ Reachable.refl G S x)
  by_cases ha : ∃ y, G.Adj S x y
  · obtain ⟨y,hy⟩ := ha
    have hne : y ≠ g := fun he => hn (he ▸ Reachable.single G hy)
    have hs : G.comp S x ⊆ {x,y} := by
      intro z hz
      simpa only [mem_insert,mem_singleton] using
        small_walk G S g h hx hne hy ((mem_comp_iff G _ _ _).mp hz)
    exact (card_le_card hs).trans (by
      have := card_insert_le x ({y} : Finset Q)
      simpa using this)
  · have hs : G.comp S x ⊆ {x} := by
      intro z hz
      have hp := (mem_comp_iff G _ _ _).mp hz
      clear hz
      rw [mem_singleton]
      induction hp with
      | refl => rfl
      | tail _ step ih => subst_vars; exact False.elim (ha ⟨_,step⟩)
    exact (card_le_card hs).trans (by simp)

theorem star_component (h : Fresh G S g) :
    ((G.comp S g).erase g).card ≤ S.card := by
  let other := fun e => if G.src e = g then G.dst e else G.src e
  have hs : (G.comp S g).erase g ⊆ S.image other := by
    intro x hx
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    have ha := (star_walk G S g h ((mem_comp_iff G _ _ _).mp hm)).resolve_left hn
    obtain ⟨e,he,⟨a,b⟩|⟨a,b⟩⟩ := ha
    · exact mem_image.mpr ⟨e,he,by simp [other,a,b]⟩
    · exact mem_image.mpr ⟨e,he,by simp [other,a,hn]⟩
  exact (card_le_card hs).trans card_image_le

variable [Fintype V] (π : V → Q)

omit [Fintype Q] in
theorem fibre_count (sizes : ∀ x, x ≠ g → (univ.filter (fun v => π v = x)).card ≤ 2)
    {A : Finset Q} (ha : g ∉ A) :
    (univ.filter (fun v => π v ∈ A)).card ≤ 2*A.card := by
  rw [← sum_card_fiberwise_eq_card_filter]
  have h := sum_le_card_nsmul A (fun x => (univ.filter (fun v => π v = x)).card) 2
    (fun x hx => sizes x (fun he => ha (he ▸ hx)))
  simpa [mul_comm] using h

theorem expanded_small (h : Fresh G S g)
    (sizes : ∀ x, x ≠ g → (univ.filter (fun v => π v = x)).card ≤ 2)
    {x : Q} (hg : g ∉ G.comp S x) :
    (univ.filter (fun v => π v ∈ G.comp S x)).card ≤ 4 := by
  have hc := fibre_count g π sizes hg
  have hs := small_component G S g h hg
  omega

theorem expanded_star (h : Fresh G S g)
    (sizes : ∀ x, x ≠ g → (univ.filter (fun v => π v = x)).card ≤ 2) :
    (univ.filter (fun v => π v ∈ (G.comp S g).erase g)).card ≤ 2*S.card := by
  exact (fibre_count g π sizes (notMem_erase g (G.comp S g))).trans
    (Nat.mul_le_mul_left _ (star_component G S g h))

end RotaSeries.P05.Assembly
