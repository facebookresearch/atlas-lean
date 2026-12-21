/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DCollapsibilityMemNP

/-! # Checks for the d-COLLAPSIBILITY verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.DCollapsibility

open MetaMathlibExt.BitstringEncoding

example : dCollapsibilityDec 4 ∈ Cslib.Complexity.NP := dCollapsibility_mem_NP 4 le_rfl

-- The empty complex takes no steps. The complex containing just the empty face takes one.
example : verify 4 ([], bitEncode (indices 0, ([] : List State))) = true := by decide

example : verify 4 (bitEncode ([[]] : State), bitEncode (indices 1, ([[]] : List State))) =
    true := by decide

example : traceOK 4 (bitEncode ([[]] : State)) [] = false := by decide

-- Two distinct facets contain the empty face, so it cannot remove the whole complex.
example : step 4 (bitEncode ([[], [0], [1]] : State)) [] = false := by decide

-- A different order of the same vertices does not make a second face.
example : distinct faceEq (bitEncode (indices 2)) (bitEncode ([[0, 1], [1, 0]] : State)) =
    false := by decide

-- A table cannot skip an intermediate position, even if it supplies the length.
example : tableOK (bitEncode ([(0, []), (2, [false, false])] : Table)) = false := by decide

-- Missing a codimension-one subface violates downward closure.
example : closed (bitEncode ([[], [0], [0, 1]] : State)) = false := by decide

-- Incomplete framing in either argument is rejected.
example : verify 4 ([true], bitEncode (indices 0, ([] : List State))) = false := by decide
example : verify 4 ([], [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.DCollapsibility
