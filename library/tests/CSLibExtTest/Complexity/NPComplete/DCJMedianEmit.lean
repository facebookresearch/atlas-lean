/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.DCJMedian.Emit

namespace CSLibExtTest.Complexity.NPComplete.DCJMedianEmit

open MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal
open MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Emit

-- Check helper lengths and `countFalsePairs` on concrete inputs.
example : g3Pairs.length = 45 := g3Pairs_length
example : internalEdges.length = 24 := internalEdges_length
example : countFalsePairs [true, false, false] false = some 1 := rfl
example : countFalsePairs [true, false] false = none := rfl
example : countFalsePairs [] false = some 0 := rfl

-- Check `Nonempty PC`, entry and exit instructions of `dcjCode`, and next-counter transitions.
example : Nonempty PC := ⟨.p0_rdN⟩
example : dcjCode .p0_rdN = .rdUnary .rN .p0_cntE .done := rfl
example : dcjCode .done = .halt := rfl
example : p2bNextA 0 5 = .p2b_bInc1 0 := rfl
example : p2bNextB 2 = .p2b_eDec := rfl
example : p2bNextB 8 = .p2b_vcClrU := rfl
example : p2dNextP 2 5 = .p2d_wClrB1 := rfl
example : p2dNextWL 2 2 = .p2d_wNext1 := rfl

-- Check empty-list encoding and `bitEncode_list_len_le` on a concrete pair list.
example : MetaMathlibExt.BitstringEncoding.bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
example : (MetaMathlibExt.BitstringEncoding.bitEncode [(0, 1), (1, 0)]).length ≤
    2 * (6 * 1 + 12) :=
  bitEncode_list_len_le [(0, 1), (1, 0)] 1 (by decide)

end CSLibExtTest.Complexity.NPComplete.DCJMedianEmit
