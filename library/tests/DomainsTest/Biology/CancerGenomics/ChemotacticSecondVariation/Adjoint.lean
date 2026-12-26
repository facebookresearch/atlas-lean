/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Adjoint

/-!
# The control contribution to the first variation at zero adjoints
-/

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

example (M : Model) (c : CostData) (u k : Control) (φ : SpaceTime → ℝ) (w : SpaceTime) :
    M.marginal c u φ 0 0 k w = c.b₀ * (u.1 w * k.1 w + u.2 w * k.2 w) := by
  simp only [Model.marginal, Pi.zero_apply]
  ring
