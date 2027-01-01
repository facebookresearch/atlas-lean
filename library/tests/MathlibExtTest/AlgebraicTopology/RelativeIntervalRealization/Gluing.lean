/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.Gluing

open SSet.IntervalRealization

-- Even at an endpoint with zero barycentric weights, gluing uses the original cut.
example {T : Type} [TopologicalSpace T] {n : ℕ} (F : CellMaps n T) (x : Point n) :
    F.glue (x, 0) = F.edge 0 x ∧ F.glue (x, 1) = F.edge (Fin.last _) x :=
  ⟨F.glue_at x 0 0 (before_zero x), F.glue_at x _ 1 (before_last x)⟩
