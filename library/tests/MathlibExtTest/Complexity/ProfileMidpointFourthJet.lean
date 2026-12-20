/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProfileMidpointFourthJet
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (U : ℝ → ℝ) (h : ContDiffAt ℝ 4 U 0) (pos : 0 < U 0)
    (ode : ∀ᶠ x in nhds (0 : ℝ), U x * iteratedDeriv 2 U x = -1) :=
  (profile_midpoint_fourth_jet U h pos ode).2.2.2.2.2
