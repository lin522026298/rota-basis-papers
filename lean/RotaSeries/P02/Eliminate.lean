module
public import RotaSeries.P02.Tripartite

/-!
# Equalizing the part sizes

At each step a perfect matching between the two neighbourhoods of the
removed vertex gives the triangles through it. At a surviving vertex
on another side both degrees go down by exactly the same amount, either
zero or one. Degrees on the pivot side do not change.
-/

@[expose] public section
namespace RotaSeries.P02.Tripartite
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : Finset α} {B : Finset β} {C : Finset γ}
    {X : α → β → Prop} {Y : β → γ → Prop} {Z : γ → α → Prop}
    {dA dB dC u r q : ℕ}

noncomputable def flag (p : Prop) : ℕ := if p then 1 else 0

lemma flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> simp

lemma nbrs_cut (A : Finset α) (P Q : α → Prop) (p : Prop)
    (hv : ∀ a, Q a → a ∈ A ∧ P a ∧ p) (hu : p → ∃! a, Q a) :
    (nbrs A (fun a => P a ∧ ¬ Q a)).card + flag p = (nbrs A P).card := by
  by_cases hp : p
  · obtain ⟨a,ha,hun⟩ := hu hp
    have he : nbrs A (fun a => P a ∧ ¬Q a) = (nbrs A P).erase a := by
      ext b
      have heq : Q b ↔ b = a := ⟨hun _,fun h => h.symm ▸ ha⟩
      simp only [mem_nbrs,mem_erase,heq]
      tauto
    rw [he,show flag p = 1 by simp [flag,hp]]
    exact card_erase_add_one (mem_nbrs.mpr ⟨(hv a ha).1,(hv a ha).2.1⟩)
  · have he : nbrs A (fun a => P a ∧ ¬Q a) = nbrs A P := by
      ext b
      have h : ¬Q b := fun h => hp (hv b h).2.2
      simp [h]
    simp [he,flag,hp]

lemma nbrs_pivot (A : Finset α) (P : α → Prop) {p : α} (hp : p ∈ A) :
    (nbrs (A.erase p) (fun a => P a ∧ a ≠ p)).card + flag (P p) = (nbrs A P).card := by
  have he : nbrs (A.erase p) (fun a => P a ∧ a ≠ p) =
      nbrs A (fun a => P a ∧ a ≠ p) := by
    ext a
    simp only [mem_nbrs,mem_erase]
    tauto
  rw [he]
  by_cases hpp : P p
  · exact nbrs_cut A P (fun a => a = p) _ (by rintro _ rfl; exact ⟨hp,hpp,hpp⟩) (by
      intro _
      exact ⟨p,rfl,fun _ h => h⟩)
  · have he' : nbrs A (fun a => P a ∧ a ≠ p) = nbrs A P := by
      ext a
      simp only [mem_nbrs]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun eq => hpp (eq ▸ h.2)⟩⟩
    simp [he',flag,hpp]

lemma Regular.cut (h : Regular A B C X Y Z dA dB dC) {p : α} (hp : p ∈ A)
    {F : β → γ → Prop} (s : Star X Y Z p F) :
    Regular (A.erase p) B C (fun a b => X a b ∧ a ≠ p)
      (fun b c => Y b c ∧ ¬ F b c) (fun c a => Z c a ∧ a ≠ p) dA (dB-1) (dC-1) := by
  refine ⟨fun a b hab => ⟨mem_erase.mpr ⟨hab.2,(h.ab _ _ hab.1).1⟩,(h.ab _ _ hab.1).2⟩,
    fun b c hbc => h.bc b c hbc.1,
    fun c a hca => ⟨(h.ca _ _ hca.1).1,mem_erase.mpr ⟨hca.2,(h.ca _ _ hca.1).2⟩⟩,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hne,ha'⟩ := mem_erase.mp ha
    rw [show (fun b => X a b ∧ a ≠ p) = X a by funext; exact propext (and_iff_left hne),
      show (fun c => Z c a ∧ a ≠ p) = fun c => Z c a by funext; exact propext (and_iff_left hne)]
    exact h.atA a ha'
  · intro b hb
    have h1 := nbrs_cut C (Y b) (F b) (X p b)
      (fun c he => ⟨(h.bc b c (s.valid b c he).2.1).2,(s.valid b c he).2.1,(s.valid b c he).1⟩)
      (s.left b)
    have h2 := nbrs_pivot A (fun a => X a b) hp
    obtain ⟨he,hd⟩ := h.atB b hb
    have hf := flag_le (X p b)
    constructor <;> omega
  · intro c hc
    have h1 := nbrs_cut B (fun b => Y b c) (fun b => F b c) (Z c p)
      (fun b he => ⟨(h.bc b c (s.valid b c he).2.1).1,(s.valid b c he).2.1,(s.valid b c he).2.2⟩)
      (s.right c)
    have h2 := nbrs_pivot A (Z c) hp
    obtain ⟨he,hd⟩ := h.atC c hc
    have hf := flag_le (Z c p)
    constructor <;> omega

/-- Remove vertices of the first part down to the target size q.
Any decomposition of the resulting graph extends to the original graph. -/
lemma Regular.trim (h : Regular A B C X Y Z dA dB dC)
    (hs : A.card = q + r)
    (ha : u ≤ dA) (hb : u + r ≤ dB) (hc : u + r ≤ dC)
    (hB : 2*B.card ≤ 3*u) (hC : 2*C.card ≤ 3*u) :
    ∃ (A' : Finset α), ∃ X' Y' Z', A'.card = q ∧
      Regular A' B C X' Y' Z' dA (dB-r) (dC-r) ∧
      (Tiled X' Y' Z' → Tiled X Y Z) := by
  induction r generalizing A X Y Z dB dC with
  | zero =>
    exact ⟨A,X,Y,Z,by simpa using hs,by simpa using h,id⟩
  | succ r ih =>
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨F,s⟩ := h.choose_star hp ha (by omega) (by omega) hB hC
    have hcA := card_erase_add_one hp
    obtain ⟨A',X',Y',Z',he,h',ht⟩ := ih (h.cut hp s) (by omega) (by omega) (by omega)
    refine ⟨A',X',Y',Z',he,?_,fun t => s.restore (ht t)⟩
    rwa [show dB - (r+1) = dB-1-r by omega, show dC - (r+1) = dC-1-r by omega]

lemma Regular.equalize (h : Regular A B C X Y Z dA dB dC)
    {a b c : ℕ} (hA : A.card = q + a) (hB : B.card = q + b) (hC : C.card = q + c)
    (ha : u + b + c ≤ dA) (hb : u + c + a ≤ dB) (hc : u + a + b ≤ dC)
    (hsize : 2*A.card ≤ 3*u ∧ 2*B.card ≤ 3*u ∧ 2*C.card ≤ 3*u) :
    ∃ (A' : Finset α) (B' : Finset β) (C' : Finset γ), ∃ X' Y' Z',
      A'.card = q ∧ B'.card = q ∧ C'.card = q ∧
      Regular A' B' C' X' Y' Z' u u u ∧
      (Tiled X' Y' Z' → Tiled X Y Z) := by
  obtain ⟨A',X1,Y1,Z1,hA',h1,t1⟩ := h.trim (u:=u) hA (by omega) (by omega) (by omega)
    hsize.2.1 hsize.2.2
  obtain ⟨B',Y2,Z2,X2,hB',h2,t2⟩ := h1.rot.trim (u:=u) hB (by omega) (by omega) (by omega)
    hsize.2.2 (by omega)
  obtain ⟨C',Z3,X3,Y3,hC',h3,t3⟩ := h2.rot.trim (u:=u) hC (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨A',B',C',X3,Y3,Z3,hA',hB',hC',
    h3.rot.weaken (by omega) (by omega) (by omega),?_⟩
  intro ht
  exact t1 (t2 (t3 ht.rot.rot).rot.rot).rot.rot

end RotaSeries.P02.Tripartite
