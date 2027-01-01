/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RecursiveEqualityBias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Filter
open scoped Topology

example : let f := fun t : ℝ => t^3+(1-t)^3
    Tendsto (fun j : ℕ => (j:ℝ)*(f^[2*j] (1/2)-1/3)^2) atTop (𝓝 (1/36)) := by
  intro f
  have h := (recursive_equality_bias (1/2) (by norm_num)).2.2.div_const 9
  convert h using 1 <;> first | (funext n; dsimp only [f]; ring) | norm_num
