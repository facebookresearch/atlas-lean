/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicApproximation

/-!
# Periodic approximation of four-dimensional packings: API checks

Consumers with the exact binders of the public statements and an axiom audit of the headline.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.PeriodicApproximation

open MathlibExt.Geometry.PeriodicApproximation
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MeasureTheory Metric

noncomputable section

/-- The fundamental domain of `a ℤ⁴` is the cube `[0, a)⁴`, of volume `a⁴`. -/
example : volume (ZSpan.fundamentalDomain (cubeBasis 2 two_pos)) = ENNReal.ofReal (2 ^ 4) :=
  volume_cube two_pos

/-- The packing with no balls is periodic. -/
example : emptyPacking.IsPeriodic := emptyPacking_isPeriodic

/-- **Periodic approximation, Cohn–Elkies 2003 Appendix A.** -/
example : periodicApproximation := periodicApproximation_wanted

/-- The statement, unfolded: periodic packings come within any `ε > 0` of `Δ₄`. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Packing, P.IsPeriodic ∧ spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε :=
  periodicApproximation_wanted ε hε

#print axioms periodicApproximation_wanted

end

end MathlibExtTest.Geometry.PeriodicApproximation
