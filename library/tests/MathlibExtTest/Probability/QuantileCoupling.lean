/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.QuantileCoupling

/-! # A constant observable does not collapse the original law -/

@[expose] public section

open MeasureTheory ProbabilityTheory.QuantileCoupling

-- Even with a constant first coordinate, the second still samples the original vector law.
example (L : Measure (Fin 2 → Bool)) [hL : IsProbabilityMeasure L] :
    volume.map (sample L hL (fun _ ↦ (0 : ℝ))) = L :=
  map_sample L hL _ measurable_const
