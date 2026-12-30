/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDirHardness

/-! # Tests for the reduction to independent set on PURE-3-DIR graphs -/

open Cslib.Complexity MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir
open MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal

example : PolyManyOneRed Cslib.CookLevin.satDec independentSetPureThreeDirDec :=
  satDec_polyManyOneRed_independentSetPureThreeDir

-- An input without clauses gives the one-vertex yes-instance.
example : emit [] = (1, [], 1) := by decide

-- One clause over one variable: two cap nodes, two row ends and five nodes in each of the two
-- cells, partitioned into one cap pair, two ends and two cliques per cell.
example : (build 1 1 [true, false]).1 = 14 ∧ (build 1 1 [true, false]).2.2 = 7 := by decide

-- A rung of a cell whose literal occurs in the clause misses the next rail.
example : adj (1, 2, 2) (1, 1, 0) = true ∧ adj (1, 2, 3) (1, 1, 0) = false := by decide

-- The two rungs of a cell cross its column at different ends of the column pair.
example : adj (1, 1, 2) (1, 1, 4) = true ∧ adj (1, 1, 2) (1, 1, 5) = false ∧
    adj (1, 1, 1) (1, 1, 5) = true ∧ adj (1, 1, 1) (1, 1, 4) = false := by decide
