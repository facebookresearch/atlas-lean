/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to 2-DIMENSIONAL BANDWIDTH -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth

-- A single vertex and a path with mixed edge orientations pass unchanged apart from the bound.
example : guardedBandwidth (1, []) = (1, [], 1) := by decide

example : guardedBandwidth (4, [(1, 0), (1, 2), (3, 2)]) =
    (4, [(1, 0), (1, 2), (3, 2)], 1) := by decide

-- A square with an isolated vertex has the right edge count and a unit layout, but is not a tree.
example : guardedBandwidth (5, [(0, 1), (1, 2), (2, 3), (3, 0)]) =
    (0, [(0, 0)], 1) := by decide

-- A four-leaf star embeds at unit distance but violates the binary tree degree bound.
example : guardedBandwidth (5, [(0, 1), (0, 2), (0, 3), (0, 4)]) =
    (0, [(0, 0)], 1) := by decide

-- The binary vertex count need not be bounded by the input length.
example : guardedBandwidth (2 ^ 80, []) = (0, [(0, 0)], 1) := by decide

-- Every undecodable SAT input must map to a no-instance under the same reduction.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.decodeCNF x = none → twoDimensionalBandwidthDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoDimensionalBandwidth
  refine ⟨f, hf, fun x hx => ?_⟩
  rw [← h]
  exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth
