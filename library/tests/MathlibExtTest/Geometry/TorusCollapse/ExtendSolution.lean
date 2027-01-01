/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.ExtendSolution

/-! # The identity path on the closed interval with constant velocity -/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)

example : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ Set.EqOn w id (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w 1 t :=
  extend_solution (F := fun _ => 1) contDiff_const
    (fun t _ => (hasDerivAt_id t).hasDerivWithinAt)

end MathlibExt.Geometry.TorusCollapse
