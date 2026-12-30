/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.FiberBundle.GrassmannProjectorTopology
import Mathlib.Tactic

noncomputable section
open Topology GrassmannFrame ContinuousMap
variable {k n : ℕ}
local notation "Frames " a:arg b:arg =>
  {v : Fin a → EuclideanSpace ℝ (Fin b) // Orthonormal ℝ v}

-- A net of planes converges exactly when its Euclidean projectors converge in operator norm.
example {ι : Type*} (l : Filter ι) (p : ι → RealGrassmannian k n) (Q : RealGrassmannian k n) :
    Filter.Tendsto p l (𝓝 Q) ↔ Filter.Tendsto (fun i ↦ projector (p i)) l (𝓝 (projector Q)) :=
  projector_embedding.isInducing.tendsto_nhds_iff

end
