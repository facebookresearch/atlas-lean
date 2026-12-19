/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KAnonymityMemNP

/-!
# Tests for framed tables and unary length checks
-/

namespace CSLibExtTest.Complexity.NPComplete.KAnonymity

open MetaMathlibExt.Complexity.NPComplete.KAnonymity
open MetaMathlibExt.BitstringEncoding
open Computability (encodeNat)

-- A complete outer frame with an incomplete inner frame is not a table.
example : tableOK (delimit [true]) = false := by decide

example : tableOK (enc2 [[], [[], [true]]]) = true := tableOK_enc2 _

-- A noncanonical numeral with a missing high bit is normalized inside both frames.
example : canonRows (enc2 [[[false]]]) = enc2 [[[false, true]]] := by decide

example : MetaMathlibExt.Complexity.NPComplete.KAnonymity.guard (encodeNat 7) (encodeNat 5)
    [true, false] = true := by simp [guard_iff]

example : kAnonymityDec ∈ Cslib.Complexity.NP := kAnonymity_mem_NP

end CSLibExtTest.Complexity.NPComplete.KAnonymity
