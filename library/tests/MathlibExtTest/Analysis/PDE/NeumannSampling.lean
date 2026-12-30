/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannSampling

/-!
# Sampling on the unit cylinder

Pair the sampled test with its first spatial derivative and pass both factors
to the limit along a sequence of grids.
-/

open Filter Topology Set Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

local notation "Ω" => ball (0 : E 3) 1

example {ψ : E 3 × ℝ → ℝ} (h : IsSpaceTimeTestFunction univ ψ)
    (G : ℕ → Grid 1) (hg : Tendsto (fun k => (G k).h) atTop (𝓝 0)) :
    Tendsto (fun k => ⟪(G k).piece (fun i => test Ω (section_test h ((G k).time i))),
      (G k).piece (fun i => testGrad Ω (section_test h ((G k).time i)) 0)⟫) atTop
      (𝓝 ⟪joint Ω 1 h, jointD Ω 1 h (EuclideanSpace.single 0 1, 0)⟫) :=
  (tendsto_sample isBounded_ball hg h).inner (tendsto_sample_partial isBounded_ball hg h 0)
