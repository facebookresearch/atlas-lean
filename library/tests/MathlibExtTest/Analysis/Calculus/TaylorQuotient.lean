/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.TaylorQuotient

open RealAnalysis Set Filter Topology

-- For the first power, only the value at the base point needs to vanish.
example {a b c : ℝ} {f : ℝ → ℝ} (hc : c ∈ Ioo a b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    f c = 0 ↔ ∃ L, Tendsto (fun x => f x / (x - c)) (𝓝[≠] c) (𝓝 L) := by
  simpa using vanishing_iff_exists_tendsto_taylorQuotient (n := 0)
    (hf.contDiffAt (Icc_mem_nhds hc.1 hc.2))

-- A nonzero constant cannot have a finite second-order quotient.
example : Tendsto (fun x : ℝ => |1 / x ^ 2|) (𝓝[≠] 0) atTop := by
  simpa using tendsto_abs_taylorQuotient_atTop (m := 2) (c := 0) (f := fun _ => 1)
    contDiffAt_const ⟨0, by decide, by simp⟩
