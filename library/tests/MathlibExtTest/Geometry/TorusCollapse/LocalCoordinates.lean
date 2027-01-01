/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.LocalCoordinates
import Mathlib.Geometry.Manifold.Instances.Real

/-! # A constant field in the identity chart of the real line -/

namespace MathlibExt.Geometry.TorusCollapse

local notation "I" => modelWithCornersSelf ℝ ℝ
local notation "∞" => ((⊤ : ENat) : WithTop ENat)

example (a x : ℝ) :
    ContDiffAt ℝ ∞ (VectorField.mpullback I I (id : ℝ → ℝ) (fun _ => a)) x := by
  have h : IsLocalDiffeomorph I I ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl I ℝ ∞).isLocalDiffeomorph
  exact (smooth_pullback_iff h).mpr (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const)

end MathlibExt.Geometry.TorusCollapse
