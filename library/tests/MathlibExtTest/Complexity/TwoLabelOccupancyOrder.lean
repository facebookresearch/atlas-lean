/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoLabelOccupancyOrder
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : (∑ j ∈ range 3, if 2 ≤ (if 0 < j then 1 else 0) + (if j < 2 then 1 else 0)
    then (Nat.choose 2 j : ℝ)*(1/4)^j*(1-1/4)^(2-j) else 0) <
    ∑ j ∈ range 3, if 2 ≤ (if 0 < j then 1 else 0) + (if j < 2 then 1 else 0)
    then (Nat.choose 2 j : ℝ)*(1/2)^j*(1-1/2)^(2-j) else 0 := by
  have h := (two_label_occupancy_order (I := Unit) (fun _ => 1) (fun _ => 2) (fun _ => 0)
    (by simp) (by simp) (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)).2 2
  simpa using h.2.mpr ⟨(), by norm_num, by decide, by decide⟩
