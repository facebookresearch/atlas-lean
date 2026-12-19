/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianHalfspaceStability
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (w : Fin 3 → ℝ) (unit : ∑ i, w i ^ 2 = 1) :=
  gaussian_halfspace_stability 3 w unit ⟨-1/2, by constructor <;> norm_num⟩ false
