/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SupportedDensityExcess
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : Bool → ℝ) (h : ∑ i, (1/2:ℝ)*f i = 1) (hz : f false = 0) :=
  (supported_density_excess (fun _ : Bool => (1/2:ℝ)) f {true} (by intro; norm_num)
    (by norm_num) h (by intro i hi; cases i <;> simp_all) (by norm_num)).2.2.2.2
