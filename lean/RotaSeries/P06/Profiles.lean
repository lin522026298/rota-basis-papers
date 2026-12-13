module
public import RotaSeries.P06.Transport

/-! # Nested incidence profiles (paper 06, Section 3) -/

@[expose] public section
open RotaSeries.Common
namespace RotaSeries.P06

variable {α : Type*} [DecidableEq α] {d : ℕ}

private lemma get_profile {Q : Finset α} (r : Fin d → Q → ℕ)
    (h : ∀ t x, r t x ≤ 1) :
    ∃ V : Fin d → Finset α, (∀ t, V t ⊆ Q) ∧
      (∀ t, (V t).card = ∑ x, r t x) ∧ (∀ x : Q, mult V (x : α) = ∑ t, r t x) ∧
      ∀ t (x : Q), (x : α) ∈ V t ↔ r t x = 1 := by
  classical
  let V := fun t => (Finset.univ.filter (fun x : Q => r t x = 1)).image
    (Subtype.val : Q → α)
  have hm (t) (x : Q) : (x : α) ∈ V t ↔ r t x = 1 := by simp [V]
  refine ⟨V,?_,?_,?_,hm⟩
  · intro t
    exact Finset.image_subset_iff.mpr fun x _ => x.property
  · intro t
    unfold V
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => by have := h t x; split <;> omega
  · intro x
    exact Finset.sum_congr rfl fun t _ => by
      have := h t x
      simp only [hm]
      split <;> omega

/-- Nested families with exact, possibly nonconstant point degrees. -/
theorem nested_profiles (Q : Finset α) (hd : 0 < d) {a b : ℕ}
    (hab : a ≤ b) (_hb : b ≤ Q.card) (u v : α → ℕ)
    (huv : ∀ x ∈ Q, u x ≤ v x) (hv : ∀ x ∈ Q, v x ≤ d)
    (hsu : ∑ x ∈ Q, u x = a*d) (hsv : ∑ x ∈ Q, v x = b*d) :
    ∃ I V : Fin d → Finset α,
      (∀ t, I t ⊆ V t) ∧ (∀ t, V t ⊆ Q) ∧
      (∀ t, (I t).card = a) ∧ (∀ t, (V t).card = b) ∧
      (∀ x ∈ Q, mult I x = u x) ∧ (∀ x ∈ Q, mult V x = v x) := by
  classical
  let m : Q → Fin 3 → ℕ := fun x i =>
    if i = 0 then u x else if i = 1 then v x - u x else d - v x
  let q : Fin 3 → ℕ := fun i => if i = 0 then a else if i = 1 then b-a else Q.card-b
  have hrow : ∀ x, (∑ i, m x i) = d := by
    intro x
    have hx := huv x x.property
    have := hv x x.property
    simp [Fin.sum_univ_succ,m]
    omega
  have hcol : ∀ i, (∑ x, m x i) = q i * d := by
    have hU : ∑ x : Q, u x = a*d := by rwa [Finset.sum_coe_sort Q u]
    have hV : ∑ x : Q, v x = b*d := by rwa [Finset.sum_coe_sort Q v]
    intro i
    have hor : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hor with rfl|rfl|rfl
    · simpa [m,q] using hU
    · have hsum : (∑ x : Q, (v x - u x)) + (∑ x : Q, u x) = ∑ x : Q, v x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (huv x x.property)
      simp only [m,q,one_ne_zero,ite_false,ite_true]
      rw [Nat.sub_mul]
      omega
    · have hsum : (∑ x : Q, (d - v x)) + (∑ x : Q, v x) = Q.card*d := by
        rw [← Finset.sum_add_distrib]
        trans ∑ _x : Q, d
        · exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hv x x.property)
        · simp
      have hz : (2 : Fin 3) ≠ 0 := by decide
      have ho : (2 : Fin 3) ≠ 1 := by decide
      simp only [m,q,hz,ho,ite_false]
      rw [Nat.sub_mul]
      omega
  obtain ⟨z, r, col, cnt⟩ := tickets hd m q hrow hcol
  have htot (t : Fin d) (x : Q) : z t x 0 + (z t x 1 + z t x 2) = 1 := by
    simpa [Fin.sum_univ_succ] using r t x
  obtain ⟨I,hiQ,ci,mi,hi⟩ := get_profile (fun t x => z t x 0)
    (fun t x => by have := htot t x; omega)
  obtain ⟨V,hvQ,cv,mv,hvI⟩ := get_profile (fun t x => z t x 0 + z t x 1)
    (fun t x => by have := htot t x; omega)
  refine ⟨I,V,?_,hvQ,?_,?_,?_,?_⟩
  · intro t x h
    have hmem : x ∈ Q := hiQ t h
    let y : Q := ⟨x,hmem⟩
    have h1 : z t y 0 = 1 := (hi t y).mp h
    exact (hvI t y).mpr (by have := htot t y; omega)
  · intro t; rw [ci, col]; rfl
  · intro t
    rw [cv, Finset.sum_add_distrib,col,col]
    simp [q]
    omega
  · intro x hx
    exact (mi ⟨x,hx⟩).trans (cnt ⟨x,hx⟩ 0)
  · intro x hx
    refine (mv ⟨x,hx⟩).trans ?_
    rw [Finset.sum_add_distrib,cnt,cnt]
    simp [m]
    have := huv x hx
    omega

/-- The exact profiles used to pair columns. S and V₀ mark the part
of Q saved for the possible single column. -/
theorem lemma_profiles {n L e a c : ℕ} (Q S V₀ : Finset α)
    (hQ : Q.card = n) (hn : n = 2*L + e) (he : e ≤ 1) (hL : 0 < L)
    (hac : a ≤ c) (hc : c ≤ L) (hodd : e = 1 → a < c)
    (hS : S ⊆ V₀) (hV₀ : V₀ ⊆ Q) (hs : S.card = e*c) (hv : V₀.card = e*(n-a)) :
    ∃ I V : Fin L → Finset α,
      (∀ i, I i ⊆ V i) ∧ (∀ i, V i ⊆ Q) ∧
      (∀ i, (I i).card = n-2*c) ∧ (∀ i, (V i).card = n-2*a) ∧
      (∀ x ∈ Q, mult I x = L-c + (if x ∈ S then 1 else 0)) ∧
      (∀ x ∈ Q, mult V x + (if x ∈ V₀ then 1 else 0) = L+e-a) := by
  classical
  let u := fun x => L-c + (if x ∈ S then 1 else 0)
  let v := fun x => L+e-a - (if x ∈ V₀ then 1 else 0)
  have hmembership : ∀ x, (if x ∈ V₀ then 1 else 0) ≤ e := by
    intro x
    split
    · next hx =>
        have hp := Finset.card_pos.mpr ⟨x,hx⟩
        by_contra h
        have : e = 0 := by omega
        simp only [this, Nat.zero_mul] at hv
        omega
    · omega
  have huv : ∀ x ∈ Q, u x ≤ v x := by
    intro x _
    have hg := hmembership x
    by_cases hx : x ∈ S
    · simp only [hS hx,ite_true] at hg
      have ha := hodd (by omega)
      simp only [u,v,hx,hS hx,ite_true]
      omega
    · simp only [u,v,hx,ite_false]; omega
  have hvL : ∀ x ∈ Q, v x ≤ L := by
    intro x hx
    by_cases ha : a = 0
    · by_cases h1 : e = 1
      · have hh : V₀ = Q := Finset.eq_of_subset_of_card_le hV₀ (by simp [hv,hQ,h1,ha])
        simp [v,hh,hx,ha,h1]
      · dsimp [v]; omega
    · dsimp [v]; omega
  have hvplus (x : α) : v x + (if x ∈ V₀ then 1 else 0) = L+e-a := by
    dsimp [v]; exact Nat.sub_add_cancel ((hmembership x).trans (by omega))
  have indicator (S' : Finset α) (h : S' ⊆ Q) :
      (∑ x ∈ Q, if x ∈ S' then 1 else 0) = S'.card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]; simp
  have su : ∑ x ∈ Q, u x = (n-2*c)*L := by
    dsimp only [u]
    rw [Finset.sum_add_distrib, indicator S (hS.trans hV₀), Finset.sum_const,
        smul_eq_mul,hs,hQ,Nat.sub_mul,Nat.mul_sub]
    have h1 : n*c ≤ n*L := Nat.mul_le_mul_left n hc
    have h2 : 2*c*L ≤ n*L := Nat.mul_le_mul_right L (by omega)
    have h3 : n*c = 2*c*L + e*c := by rw [hn];ring
    omega
  have sv : ∑ x ∈ Q, v x = (n-2*a)*L := by
    have hu : (∑ x ∈ Q, (v x + (if x ∈ V₀ then 1 else 0))) = ∑ _x ∈ Q, (L+e-a) :=
      Finset.sum_congr rfl (fun x _ => hvplus x)
    rw [Finset.sum_add_distrib, indicator V₀ hV₀, Finset.sum_const, smul_eq_mul,hQ,hv,
      Nat.mul_sub,Nat.mul_sub] at hu
    rw [Nat.sub_mul]
    have h1 := Nat.mul_le_mul_left e (show a ≤ n by omega)
    have h2 := Nat.mul_le_mul_left n (show a ≤ L+e by omega)
    have h3 : n*(L+e) + e*a = n*L + e*n + e*a := by ring
    have h4 : n*a = 2*a*L + e*a := by rw [hn];ring
    omega
  obtain ⟨I,V,h₁,h₂,h₃,h₄,h₅,h₆⟩ := nested_profiles Q hL
    (a := n-2*c) (b := n-2*a) (by omega) (by omega) u v huv hvL su sv
  exact ⟨I,V,h₁,h₂,h₃,h₄,h₅,fun x hx => by rw [h₆ x hx];exact hvplus x⟩

end RotaSeries.P06
