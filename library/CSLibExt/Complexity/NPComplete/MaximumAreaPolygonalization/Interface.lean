/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Gaps
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Charges
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Emit

/-!
# Arithmetic and bitstring properties of the drawing
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

/-- For any fixed tile table there is a polynomial-time bitstring map
emitting its encoded instance on every dense input whose normalized
padding has the indicated positive dimensions and two bits per slot. -/
theorem transduction (t : Table) :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      ∀ (w : List Bool) (m n : ℕ) (b : List Bool), 0 < m → 0 < n →
        Cells.normalize (padDense w) = Cells.encode m n b → b.length = m * (2 * n) →
        f w = emit t m n b := by
  refine ⟨_, Transduction.paddedTime t, ?_⟩
  intro w m n b _ _ h _
  simp only [Function.comp_apply, h, Transduction.render_encode]

/-- At every integer grid bound of at least 1000, the common scale
satisfies all seven coordinate and determinant estimates. -/
theorem gaps (b : ℕ) (hb : 1000 ≤ b) : Estimates b (scale b) := by
  exact GapEstimates.estimates b hb

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
