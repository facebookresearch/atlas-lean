/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CentralLayerInfluenceRatio
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open BooleanCube Filter
open scoped Topology

example : boolTotalInfluence
    (fun x : BoolCube 5 => cubeVal (decide (2<hammingWeight x)))=15/8 := by
  have h := central_layer_influence_ratio.1 2 (fun j => decide (2<j))
  simp [Finset.sum_range_succ,Finset.sum_filter,Nat.choose] at h ⊢
  linarith only [h]

example : Tendsto (fun m : ℕ =>
    boolTotalInfluence (fun x : BoolCube (2*m+1) =>
      cubeVal (decide (m-2<hammingWeight x ∧ hammingWeight x≤m+1))) /
    boolTotalInfluence (fun x : BoolCube (2*m+1) => cubeVal (decide (m<hammingWeight x))))
    atTop (𝓝 2) := by
  have h := central_layer_influence_ratio.2.2 {-2,1}
    (fun m r => decide (m-2<r ∧ r≤m+1)) ?_
  · simpa using h
  · filter_upwards [eventually_ge_atTop 2] with m hm
    ext r
    simp only [mem_filter, mem_range, ne_eq, decide_eq_decide, mem_image, mem_insert,
      mem_singleton, exists_eq_or_imp, exists_eq_left]
    omega
