module
public import RotaSeries.P04.Complements
public import RotaSeries.P04.Cube

/-! # Joint switches on complements -/
@[expose] public section
namespace RotaSeries.P04
open Finset
variable {α : Type*} [DecidableEq α] {r m : ℕ} {X Y H K E : Finset α}
  {C : Fin m → Finset α} {i j k : Fin m} {a b : α} {A : Cuts α r}

variable {F : Switching α m r}

lemma complement_difference (hx : X ⊆ E) : (E \ Y) \ (E \ X) = X \ Y := by
  ext z
  have h : z ∈ X → z ∈ E := fun e => hx e
  simp only [mem_sdiff]
  tauto

lemma complement_change (he : X ⊆ E) (ha : H ⊆ X) (hb : K ⊆ Y \ X) :
    E \ ((X \ H) ∪ K) = ((E \ X) \ K) ∪ H := by
  ext z
  have h₁ : z ∈ H → z ∈ X := fun h => ha h
  have h₂ : z ∈ X → z ∈ E := fun h => he h
  have h₃ : z ∈ K → z ∉ X := fun h => (mem_sdiff.mp (hb h)).2
  simp only [mem_sdiff,mem_union]
  tauto

theorem Cube.dual (h : Cube F) (inner : ∀ {C}, F.legal C → ∀ i, C i ⊆ E) :
    Cube (F.dual E inner) := by
  constructor
  rintro Y ⟨X,hX,rfl⟩ i j hij
  obtain ⟨e,he⟩ := h.all hX hij.symm
  dsimp only
  rw [complement_difference (inner hX j),complement_difference (inner hX i)]
  refine ⟨e,fun S => ?_⟩
  obtain ⟨D,hD,dk,dj,di⟩ := he S
  refine ⟨fun k => E \ D k,⟨D,hD,rfl⟩,fun k ki kj => by dsimp only;rw [dk k kj ki],?_⟩
  have ha : S.image Subtype.val ⊆ X j \ X i := image_subset_iff.mpr (fun x _ => x.property)
  have hb : S.image (fun x => (e x).val) ⊆ X i \ X j :=
    image_subset_iff.mpr (fun x _ => (e x).property)
  dsimp only
  rw [di,dj,complement_change (inner hX j) (ha.trans sdiff_subset) hb,
    complement_change (inner hX i) (hb.trans sdiff_subset) ha]
  exact ⟨rfl,rfl⟩

end RotaSeries.P04
