/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineTestObstructions
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Bool → ℝ) := affine_test_obstructions (fun _ => 1 / 2) X (by intro; norm_num)
  (by simp) 2 4 (by norm_num) (by norm_num) ⟨1 / 3, by norm_num, by norm_num⟩
