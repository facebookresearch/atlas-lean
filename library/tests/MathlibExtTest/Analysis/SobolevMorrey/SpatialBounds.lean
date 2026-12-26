/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.SpatialBounds

/-! # Pure second derivatives suffice in the stationary case -/

open MeasureTheory Set MathlibExt.Analysis.BoxKernel
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)

example {Ω : Set (E 3)} {u : E 3 → ℝ} {g : Fin 3 → E 3 → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict Ω))
    (hd : ∀ i, IsWeakDerivOn Ω (Pi.single i 2) u (g i)) :
    Approximable Ω 2 1 (mass Ω g) u := by
  intro h _
  refine ⟨u, g, hu, hg, hd, ?_, le_rfl⟩
  simpa using mul_nonneg (sq_nonneg h) (mass_nonneg Ω g)
