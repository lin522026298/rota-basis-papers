module
public import RotaSeries.P08.RowInstance
public import RotaSeries.P08.Certificates

/-! # Completing two rows or two columns

The statements below compose the finite reductions and the Boolean
certificate verifiers. The graph sizes, certificate lengths and finite
query counts are in the imported modules. Parsing and the complexity
of computing the reductions are treated in the manuscript. -/
@[expose] public section
namespace RotaSeries.P08
open scoped Classical
variable {X C : Type} [Fintype X] [Fintype C]

namespace Rows
theorem verified_reduction (F : Formula X C) :
    ∃ I : Instance (Leaf (Clause X C)) (Vtx (Leaf (Clause X C))),
      I.Promised ∧ (SAT F ↔ I.Complete) ∧
      (SAT F ↔ ∃ p, I.check (.inl none) p = true) := by
  obtain ⟨I,h,f⟩ := two_rows F
  exact ⟨I,h,f,f.trans (Instance.complete_iff_check I _)⟩
end Rows

namespace Columns.Padded
theorem verified_reduction (F : Formula X C) :
    ∃ I : Instance (Head (Clause X C)) (Fixed (Clause X C)),
      I.Promised ∧ (SAT F ↔ I.Completion) ∧
      (SAT F ↔ ∃ p, I.check p = true) := by
  obtain ⟨I,h,f⟩ := two_columns F
  exact ⟨I,h,f,f.trans (Instance.completion_iff_check I)⟩
end Columns.Padded
end RotaSeries.P08
