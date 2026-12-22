/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CenteredAffineMomentContraction
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Bool → ℝ) (m : (∑ i, (1/2:ℝ)*X i) = 0) (v : (∑ i, (1/2:ℝ)*(X i)^2) = 1) :=
  centered_affine_moment_contraction (fun _ => 1 / 2) X (by intro; norm_num) (by simp) m v 3
    (by norm_num)
