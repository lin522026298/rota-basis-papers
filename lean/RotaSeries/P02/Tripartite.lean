module
public import RotaSeries.P02.Dense

/-!
# Three-part graphs and triangle decompositions

Each of the three relations represents one bipartite edge set. The parts
are tagged by their position, so their ambient types need not be distinct.
The only external input in the final results is the proposition `BKLOT`
below, Barber–Kühn–Lo–Osthus–Taylor, Theorem 1.2(i), arXiv:1603.01043v2.
-/

@[expose] public section
namespace RotaSeries.P02.Tripartite
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : Finset α} {B : Finset β} {C : Finset γ}
    {X : α → β → Prop} {Y : β → γ → Prop} {Z : γ → α → Prop}
    {dA dB dC : ℕ}

noncomputable def nbrs (U : Finset α) (P : α → Prop) : Finset α :=
  U.filter P

@[simp] lemma mem_nbrs {U : Finset α} {P : α → Prop} {a : α} :
    a ∈ nbrs U P ↔ a ∈ U ∧ P a := mem_filter

lemma nbrs_sub (U : Finset α) (P : α → Prop) : nbrs U P ⊆ U := filter_subset _ _

/-- The graph is supported on its parts, each vertex has the same
degree to both other parts, and the three lower bounds hold. -/
structure Regular (A : Finset α) (B : Finset β) (C : Finset γ)
    (X : α → β → Prop) (Y : β → γ → Prop) (Z : γ → α → Prop)
    (dA dB dC : ℕ) : Prop where
  ab : ∀ a b, X a b → a ∈ A ∧ b ∈ B
  bc : ∀ b c, Y b c → b ∈ B ∧ c ∈ C
  ca : ∀ c a, Z c a → c ∈ C ∧ a ∈ A
  atA : ∀ a ∈ A, (nbrs B (X a)).card = (nbrs C (fun c => Z c a)).card ∧
    dA ≤ (nbrs B (X a)).card
  atB : ∀ b ∈ B, (nbrs C (Y b)).card = (nbrs A (fun a => X a b)).card ∧
    dB ≤ (nbrs C (Y b)).card
  atC : ∀ c ∈ C, (nbrs A (Z c)).card = (nbrs B (fun b => Y b c)).card ∧
    dC ≤ (nbrs A (Z c)).card

lemma Regular.rot (h : Regular A B C X Y Z dA dB dC) :
    Regular B C A Y Z X dB dC dA :=
  ⟨h.bc,h.ca,h.ab,h.atB,h.atC,h.atA⟩

/-- The selected triangles cover each edge on this face exactly once. -/
structure Face (X : α → β → Prop) (T : α → β → γ → Prop) : Prop where
  edge : ∀ a b c, T a b c → X a b
  unique : ∀ a b, X a b → ∃! c, T a b c

/-- Each triangle uses one edge of every type. Each edge is covered once. -/
def Tiled (X : α → β → Prop) (Y : β → γ → Prop) (Z : γ → α → Prop) : Prop :=
  ∃ T : α → β → γ → Prop,
    Face X T ∧ Face Y (fun b c a => T a b c) ∧ Face Z (fun c a b => T a b c)

lemma Tiled.rot (h : Tiled X Y Z) : Tiled Y Z X := by
  obtain ⟨T,hX,hY,hZ⟩ := h
  exact ⟨_,hY,hZ,hX⟩

/-- The external dense triangle decomposition theorem, with a uniform
threshold for every positive slack. Local balance is precisely the
K₃-divisibility condition of the cited theorem; the three cardinality
equalities express the separate equal-size assumption. -/
def BKLOT.{u,v,w} : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (q : ℕ), N ≤ q →
    ∀ {α : Type u} {β : Type v} {γ : Type w}
      (A : Finset α) (B : Finset β) (C : Finset γ)
      (X : α → β → Prop) (Y : β → γ → Prop) (Z : γ → α → Prop),
      A.card = q → B.card = q → C.card = q →
      ∀ d : ℕ, Regular A B C X Y Z d d d →
      (24/25 + ε) * q ≤ (d : ℝ) → Tiled X Y Z

lemma Regular.weaken (h : Regular A B C X Y Z dA dB dC) {d : ℕ}
    (ha : d ≤ dA) (hb : d ≤ dB) (hc : d ≤ dC) :
    Regular A B C X Y Z d d d :=
  ⟨h.ab,h.bc,h.ca,fun a ha' => ⟨(h.atA a ha').1,ha.trans (h.atA a ha').2⟩,
    fun b hb' => ⟨(h.atB b hb').1,hb.trans (h.atB b hb').2⟩,
    fun c hc' => ⟨(h.atC c hc').1,hc.trans (h.atC c hc').2⟩⟩

lemma Face.glue {T U : α → β → γ → Prop} {P : α → β → Prop}
    (ht : Face (fun a b => X a b ∧ P a b) T)
    (hu : Face (fun a b => X a b ∧ ¬ P a b) U) :
    Face X (fun a b c => T a b c ∨ U a b c) := by
  constructor
  · rintro a b c (h|h)
    · exact (ht.edge a b c h).1
    · exact (hu.edge a b c h).1
  intro a b h
  by_cases hp : P a b
  · obtain ⟨c,hc,huniq⟩ := ht.unique _ _ ⟨h,hp⟩
    refine ⟨c,Or.inl hc,?_⟩
    rintro k (hk|hk)
    · exact huniq _ hk
    · exact False.elim ((hu.edge _ _ _ hk).2 hp)
  · obtain ⟨c,hc,huniq⟩ := hu.unique _ _ ⟨h,hp⟩
    refine ⟨c,Or.inr hc,?_⟩
    rintro k (hk|hk)
    · exact False.elim (hp (ht.edge _ _ _ hk).2)
    · exact huniq _ hk

/-- A perfect matching between the two neighbourhoods of a pivot. -/
structure Star (X : α → β → Prop) (Y : β → γ → Prop) (Z : γ → α → Prop)
    (p : α) (F : β → γ → Prop) : Prop where
  valid : ∀ b c, F b c → X p b ∧ Y b c ∧ Z c p
  left : ∀ b, X p b → ∃! c, F b c
  right : ∀ c, Z c p → ∃! b, F b c

lemma Star.restore {p : α} {F : β → γ → Prop} (s : Star X Y Z p F)
    (ht : Tiled (fun a b => X a b ∧ a ≠ p) (fun b c => Y b c ∧ ¬F b c)
      (fun c a => Z c a ∧ a ≠ p)) : Tiled X Y Z := by
  obtain ⟨U,hx,hy,hz⟩ := ht
  let T : α → β → γ → Prop := fun a b c => a = p ∧ F b c
  refine ⟨fun a b c => T a b c ∨ U a b c,
    Face.glue (P:=fun a _ => a = p) ?_ hx,
    Face.glue (P:=F) ?_ hy,
    Face.glue (P:=fun _ a => a = p) ?_ hz⟩
  · constructor
    · rintro _ b c ⟨rfl,h⟩
      exact ⟨(s.valid _ _ h).1,rfl⟩
    · rintro _ b ⟨h,rfl⟩
      simpa [T] using s.left b h
  · constructor
    · rintro b c _ ⟨_,h⟩
      exact ⟨(s.valid _ _ h).2.1,h⟩
    · rintro b c ⟨_,h⟩
      exact ⟨p,⟨rfl,h⟩,fun _ h => h.1⟩
  · constructor
    · rintro c _ b ⟨rfl,h⟩
      exact ⟨(s.valid _ _ h).2.2,rfl⟩
    · rintro c _ ⟨h,rfl⟩
      simpa [T] using s.right c h

/-- At a pivot only the two neighbourhoods matter. Missing neighbours
in the ambient part still bound the defects inside the neighbourhood. -/
lemma half_degree {P : α → Prop} {U : Finset α} (hs : U ⊆ A)
    {u : ℕ} (hu : u ≤ U.card) (hd : u ≤ (nbrs A P).card)
    (hA : 2 * A.card ≤ 3 * u) :
    U.card ≤ 2 * (nbrs U P).card := by
  have h1 := card_le_card (union_subset hs (nbrs_sub A P))
  have h2 := card_union_add_card_inter U (nbrs A P)
  have he : U ∩ nbrs A P = nbrs U P := by
    ext a
    simp only [mem_inter,mem_nbrs]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩
  rw [he] at h2
  omega

lemma Regular.choose_star (h : Regular A B C X Y Z dA dB dC) {p : α} (hp : p ∈ A)
    {u : ℕ} (ha : u ≤ dA) (hb : u ≤ dB) (hc : u ≤ dC)
    (hB : 2*B.card ≤ 3*u) (hC : 2*C.card ≤ 3*u) :
    ∃ F, Star X Y Z p F := by
  let L := nbrs B (X p)
  let R := nbrs C (fun c => Z c p)
  have hl := h.atA p hp
  have hL : u ≤ L.card := ha.trans hl.2
  have hR : u ≤ R.card := hL.trans hl.1.le
  obtain ⟨f,hi,he,hf⟩ := dense_matching L R Y hl.1
    (fun b hbl => half_degree (P:=Y b) (nbrs_sub C _) hR
      (hb.trans (h.atB b (mem_nbrs.mp hbl).1).2) hC)
    (fun c hcr => half_degree (P:=fun b => Y b c) (nbrs_sub B _) hL
      (hc.trans ((h.atC c (mem_nbrs.mp hcr).1).2.trans (h.atC c (mem_nbrs.mp hcr).1).1.le)) hB)
  let F : β → γ → Prop := fun b c => ∃ k : ↥L, k.val = b ∧ f k = c
  refine ⟨F,?_,?_,?_⟩
  · rintro _ _ ⟨k,rfl,rfl⟩
    have hk : f k ∈ R := he ▸ mem_image_of_mem f (mem_univ k)
    exact ⟨(mem_nbrs.mp k.property).2,hf k,(mem_nbrs.mp hk).2⟩
  · intro b hpb
    let k : ↥L := ⟨b,mem_nbrs.mpr ⟨(h.ab _ _ hpb).2,hpb⟩⟩
    refine ⟨f k,⟨k,rfl,rfl⟩,?_⟩
    rintro _ ⟨k',hk',rfl⟩
    exact congrArg f (Subtype.ext hk')
  · intro c hcp
    have hm : c ∈ R := mem_nbrs.mpr ⟨(h.ca _ _ hcp).1,hcp⟩
    rw [← he] at hm
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    refine ⟨k.val,⟨k,rfl,rfl⟩,?_⟩
    rintro _ ⟨k',rfl,hk'⟩
    exact congrArg Subtype.val (hi hk')

end RotaSeries.P02.Tripartite
