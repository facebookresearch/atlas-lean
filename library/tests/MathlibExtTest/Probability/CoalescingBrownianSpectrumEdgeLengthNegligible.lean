/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.CoalescingBrownianSpectrumEdgeLengthNegligible

/-!
# Tests for negligibility of the linear edge lengths
-/

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.CoalescingBrownian
open scoped Topology

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} (hB : IsBrownianReal B μ) (hBm : ∀ t, Measurable (B t))

example : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ)
    (scaledLengthTail n 1 ((Drivers.ofProduct hB hBm n).branchLength .line 0 1))) atTop (𝓝 0) := by
  simpa using edgeLength_negligible (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
    (Drivers.ofProduct hB hBm) false (m := 1) (by decide) 1 (by norm_num)

example : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ)
    (scaledLengthTail n 2 ((Drivers.ofProduct hB hBm n).branchLength .line (n - 2) 2)))
    atTop (𝓝 0) := by
  simpa using edgeLength_negligible (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
    (Drivers.ofProduct hB hBm) true (m := 2) (by decide) 2 (by norm_num)

end
