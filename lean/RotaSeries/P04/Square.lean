module
public import RotaSeries.P04.Partners

/-! Comparing the partner maps around a square of exchanges. -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
variable {T U : Finset β} {bad : Finset β → Prop} {i j : ι}

/-- One array of exclusive entries x with partner map h onto U. -/
structure Corner (T U : Finset β) (bad : Finset β → Prop) (x h : ι → β) : Prop where
  data : PartnerData T x h
  fresh : ∀ a, h a ∉ T
  inj : Function.Injective h
  onto : univ.image h = U
  odd : ∀ S : Finset ι, S.card % 2 = 1 → bad (partnerSet T x h S)

def DiffersAt (i : ι) (x y : ι → β) := x i ≠ y i ∧ ∀ z, z ≠ i → x z = y z

lemma Corner.edge {x y h k : ι → β}
    (distinct : ∀ X Y, bad X → bad Y → (X \ Y).card ≠ 1)
    (s : Corner T U bad x h) (t : Corner T U bad y k) (e : DiffersAt i x y) :
    ∃ a : Equiv.Perm ι, ReflectsAt a i ∧ ∀ j, k j = h (a j) := by
  classical
  have sub (j) : ∃ u, k j = h u := by
    have hj : k j ∈ univ.image h := by
      rw [s.onto,← t.onto]
      exact mem_image_of_mem _ (mem_univ j)
    obtain ⟨u,_,eq⟩ := mem_image.mp hj
    exact ⟨u,eq.symm⟩
  choose f eq using sub
  have fi : Function.Injective f := fun z w h' => t.inj (by rw [eq,eq,h'])
  let a := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have ea : k = h ∘ a := funext eq
  have dy : PartnerData T y h := by
    refine ⟨t.data.fresh,?_,t.data.inj⟩
    intro b u
    obtain ⟨z,rfl⟩ := a.surjective u
    rw [← show k z = h (a z) from eq z]
    exact t.data.gap _ _
  refine ⟨a,partner_reflection distinct s.data dy s.fresh s.inj e.1 e.2 s.odd ?_,eq⟩
  rw [← ea];exact t.odd

theorem no_square {x y z w h k l p : ι → β}
    (distinct : ∀ X Y, bad X → bad Y → (X \ Y).card ≠ 1)
    (ne : i ≠ j)
    (a : Corner T U bad x h) (b : Corner T U bad y k)
    (c : Corner T U bad z l) (d : Corner T U bad w p)
    (xy : DiffersAt i x y) (yw : DiffersAt j y w)
    (xz : DiffersAt j x z) (zw : DiffersAt i z w) : False := by
  obtain ⟨α,ha,u⟩ := a.edge distinct b xy
  obtain ⟨μ,hb,v⟩ := b.edge distinct d yw
  obtain ⟨γ,hc,f⟩ := a.edge distinct c xz
  obtain ⟨δ,hd,g⟩ := c.edge distinct d zw
  refine impossible_square ne ha hb hc hd ?_
  ext r
  apply a.inj
  change h (α (μ r)) = h (γ (δ r))
  rw [← u,← v,← f,← g]

end RotaSeries.P04
