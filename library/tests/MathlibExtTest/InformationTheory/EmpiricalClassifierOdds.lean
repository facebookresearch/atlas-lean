/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EmpiricalClassifierOdds

open InformationTheory ProbabilityTheory MeasureTheory Real Filter
open scoped Topology

-- For balanced classes sharing the only observation symbol, the fitted odds converge to one.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → Unit × Bool) (zm : ∀ i, Measurable (Z i))
    (ind : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ)
    (hi : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (mass : ∀ b : Bool, μ.real {ω | Z 0 ω = ((), b)} = 1 / 2) := by
  have h := empirical_classifier_odds μ Z zm ind hi () (p := 1) (q := 1)
    (by norm_num) (by norm_num) (fun b => by simpa using mass b)
  exact h.mono fun _ hw => hw.1
