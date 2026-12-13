module
public import RotaSeries.P04.Radius

/-! # Jointly switchable pairings of supports -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

structure Cube (F : Switching α m r) : Prop where
  all : ∀ {C}, F.legal C → ∀ {i j}, i ≠ j →
    ∃ e : ↥(C i \ C j) ≃ ↥(C j \ C i), ∀ S : Finset ↥(C i \ C j),
      ∃ D, F.legal D ∧ (∀ k, k ≠ i → k ≠ j → D k = C k) ∧
        D i = (C i \ S.image Subtype.val) ∪ S.image (fun x => (e x).val) ∧
        D j = (C j \ S.image (fun x => (e x).val)) ∪ S.image Subtype.val

end RotaSeries.P04
