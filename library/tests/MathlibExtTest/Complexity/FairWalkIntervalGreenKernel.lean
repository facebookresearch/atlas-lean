/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FairWalkIntervalGreenKernel
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example (L i : ℕ) (hL : 0 < L) (hi : i ≤ L) :
    (∑ j ∈ Ioo 0 L, 2 * (min i j : ℝ) * ((L : ℝ) - max (i : ℝ) j) / L) =
      (i : ℝ) * (L - i) := by
  simpa using (fair_walk_interval_green_kernel L hL (fun _ => 1)).2.2 i hi
