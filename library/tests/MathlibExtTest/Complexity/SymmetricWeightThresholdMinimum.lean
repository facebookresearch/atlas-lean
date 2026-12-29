/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetricWeightThresholdMinimum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (h : ℕ → ℝ) (c : ℝ) (w : Fin n → ℝ)
    (eq : ∀ x : BoolCube n,
      h (univ.filter (fun i => x i=true)).card = c + ∑ i : Fin n,
        if i.val < (univ.filter (fun i => x i=true)).card then w i else 0)
    (j : Fin n) (flat : h (j.val+1) = h j.val) : w j = 0 := by
  have v := ((symmetric_weight_threshold_minimum (n := n) h).1 c w).mp eq
  have s := congrFun v.2 j
  simpa only [flat,sub_self] using s
