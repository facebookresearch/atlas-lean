/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BrownianGridConfinement

open InformationTheory ProbabilityTheory MeasureTheory Set
open scoped NNReal

-- A radius of one half gives four independent grid increments.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) := by
  have h := (brownian_grid_confinement hW).2.2 (1/2) (by norm_num)
  norm_num at h
  exact h
