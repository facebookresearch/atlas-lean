/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CentralLozenge

/-! # Tests for the central lozenge in the smallest hexagon -/

open MathlibExt.Combinatorics.CentralLozengeOneThirdAMR122Problem0001Wanted

example : centralLozengeOneThird := centralLozengeOneThird_holds

example : (hexagonGraph 1 2 1).Adj ⟨(0, 1, false), by simp [InHexagon]⟩
    ⟨(-1, 1, true), by simp [InHexagon]⟩ := by
  simp [hexagonGraph, SimpleGraph.fromRel_adj, SharesEdge, Subtype.ext_iff]

example : ¬ InHexagon 1 2 1 (0, 2, true) := by simp [InHexagon]

example : ¬ InHexagon 1 2 1 (-1, 0, false) := by simp [InHexagon]
