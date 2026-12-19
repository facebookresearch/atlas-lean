/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianSmoothingTail
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory in
example := (gaussian_smoothing_tail ⟨1/2, by norm_num, by norm_num⟩ (fun _ => 1)
  (by intro; norm_num) (by simp)).2
