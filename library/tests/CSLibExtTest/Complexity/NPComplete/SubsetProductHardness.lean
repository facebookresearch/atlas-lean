/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SubsetProductHardness
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete

/-! # Tests for the reduction to SUBSET PRODUCT -/

namespace MetaMathlibExt.Complexity.NPComplete.SubsetProduct

open BitstringEncoding Computability Cslib.Complexity.Karp

example : Cslib.Complexity.NPHard subsetProductDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed subsetSumDec_npHard
    subsetSumDec_polyManyOneRed_subsetProduct

-- For one edge, each endpoint contributes both labels. Choosing just one endpoint
-- requires the extra edge factor to hit the target.
example : transform (project (encodeKG 1 2 [true])) (reduceSS (encodeKG 1 2 [true])) =
    bitEncode (([6, 6, 2], 12) : SubsetProductInstance) := by
  change delimit (rows 1 (bitEncode ([5, 5, 1] : List ℕ))) ++ encodeNat (target 1 [true]) = _
  rw [rows_encode]
  simp only [List.map_cons, List.map_nil, weight, row, target, code, List.length_cons,
    List.length_nil, Finset.prod_range_succ, Finset.prod_range_zero]
  decide

-- Empty graph, empty cover: the empty product suffices.
example : transform (project (encodeKG 0 0 [])) (reduceSS (encodeKG 0 0 [])) =
    bitEncode (([], 1) : SubsetProductInstance) := by
  change delimit (rows 0 (bitEncode ([] : List ℕ))) ++ encodeNat (target 0 []) = _
  rw [rows_encode, show target 0 [] = 1 by simp [target, code]]
  rfl

-- The same header with a spurious pair bit must be rejected.
example : transform (project (encodeKG 0 0 [false])) (reduceSS (encodeKG 0 0 [false])) =
    [] := by decide

end MetaMathlibExt.Complexity.NPComplete.SubsetProduct
