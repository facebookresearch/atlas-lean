/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.MaximumNormCompleteness

open Filter Topology MetaMathlibExt

-- A sequence that is Cauchy for the maximum norm on [0, 1] has a limit in C([0, 1], ℂ).
example (f : ℕ → C(Set.Icc (0 : ℝ) 1, ℂ)) (hf : CauchySeq f) :
    ∃ g, Tendsto f atTop (𝓝 g) :=
  (completeSpace_continuousMap_Icc 0 1).2 f hf

-- The limit is a limit in the norm: the maximum distance to it tends to zero.
example (f : ℕ → C(Set.Icc (0 : ℝ) 1, ℂ)) (hf : CauchySeq f) :
    ∃ g, Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := (completeSpace_continuousMap_Icc 0 1).2 f hf
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.mp hg⟩

-- No hypothesis a ≤ b is needed: the empty interval [1, 0] also gives a complete space.
example : CompleteSpace C(Set.Icc (1 : ℝ) 0, ℂ) :=
  (completeSpace_continuousMap_Icc 1 0).1
