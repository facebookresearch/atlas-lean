/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianRadialModeProfile
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Real Filter
open scoped Topology

example : let a := fun k : ℕ => sqrt ((k : ℝ) + 1)
    Tendsto (fun k => ((a k + 1)^(k+1) * exp (-(a k+1)^2/2)) /
      (a k^(k+1) * exp (-(a k)^2/2))) atTop (𝓝 (exp (-1))) := by
  simpa using (gaussian_radial_mode_profile 1).2
