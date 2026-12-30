/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

/-!
# Truncation and the spatial estimate on the unit ball
-/

open MeasureTheory Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)

example {v : Space → ℝ} {D : Fin 3 → Space → ℝ}
    (hv : MemLp v 2 (volume.restrict (Metric.ball 0 1)))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict (Metric.ball 0 1)) ∧
      IsWeakPartialDerivOn (Metric.ball 0 1) i v (D i)) (k : ℝ) :
    MemLp (fun x => max (v x - k) 0) 4 (volume.restrict (Metric.ball 0 1)) := by
  have hΩ : IsSmoothBoundedDomain (Metric.ball (0 : Space) 1) := isSmoothBoundedDomain_ball
  obtain ⟨_, _, h⟩ := spatial_estimate hΩ
  obtain ⟨hw, hd⟩ := spatial_truncate hΩ hv hD k
  exact (h _ _ hw hd).1
