module

public import RotaSeries.P11.Classify
public import RotaSeries.P11.Count
public import RotaSeries.P11.Spectral

/-!
# Synchrony and antisynchrony on a path

The dynamics and first turn are treated in Linear. Defs and Blocks give the
canonical words and prove invariance. Unique recovers the length of the block
from its first repeated pair and the family from its number of free variables.
Classify closes the converse implication. Count enumerates the parameters.
Spectral proves the cosine basis and inclusion test.
-/

@[expose] public section

namespace RotaSeries.P11

/-- Number of distinct *subspaces*, using the classified blocks as a finite parametrization. -/
theorem count_invariant_subspaces (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (N : ℕ) (hN : 0 < N) :
    ∃ S : Finset (Submodule ℝ (Fin N → V)),
      (∀ U, U ∈ S ↔ IsCommonInvariant N U) ∧
      S.card = 2 * (Nat.divisors N).card + (Nat.divisors (oddPart N)).card - 1 := by
  classical
  refine ⟨(allBlockSpecs N hN).image (blockSpace V), ?_, ?_⟩
  · intro U
    rw [Finset.mem_image, classification_iff hN]
    constructor
    · rintro ⟨spec,_,h⟩
      exact ⟨spec, h.symm⟩
    · rintro ⟨spec,h⟩
      exact ⟨spec, (card_allBlockSpecs hN).1 spec, h.symm⟩
  · rw [Finset.card_image_of_injective _ (blockSpace_injective hN)]
    exact (card_allBlockSpecs hN).2

end RotaSeries.P11
