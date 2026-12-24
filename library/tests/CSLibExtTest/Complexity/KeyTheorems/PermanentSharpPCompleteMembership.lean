/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership

/-!
# Tests for the membership of the permanent in `#P`

The membership theorem at its type, the syntax check on well-formed and malformed matrix
encodings, and the verifier on the `2 × 2` identity matrix with accepted and rejected
certificates.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPCompleteMembershipTest

open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership
open MetaMathlibExt.BitstringEncoding

example : permValue ∈ Cslib.Complexity.Classes.SharpP := permValue_mem_sharpP

-- The 2 × 2 identity matrix: dimension block `[false, true]` (binary 2), entries `1, 0, 0, 1`.
example : syntaxOk (delimit [false, true] ++ delimit [true] ++ delimit [] ++ delimit [] ++
    delimit [true]) = true := by decide

-- An entry `2` (block `[false, true]`) is not a 0-1 entry.
example : syntaxOk (delimit [false, true] ++ delimit [false, true]) = false := by decide

-- A truncated dimension block is rejected.
example : syntaxOk [true, false] = false := by decide

-- The identity permutation's certificate, padded to the input length 13, is accepted.
example : coreN 300 600 (delimit (delimit [false, true] ++ delimit [true] ++ delimit [] ++
    delimit [] ++ delimit [true]) ++
    delimit ([true, false, false, true] ++ List.replicate 9 false)) = [true] := by
  decide +kernel

-- The swap permutation hits the zero entries, so its certificate is rejected.
example : coreN 300 600 (delimit (delimit [false, true] ++ delimit [true] ++ delimit [] ++
    delimit [] ++ delimit [true]) ++
    delimit ([false, true, true, false] ++ List.replicate 9 false)) = [false] := by
  decide +kernel

-- A certificate with a `true` in the padding is rejected.
example : coreN 300 600 (delimit (delimit [false, true] ++ delimit [true] ++ delimit [] ++
    delimit [] ++ delimit [true]) ++
    delimit ([true, false, false, true] ++ true :: List.replicate 8 false)) = [false] := by
  decide +kernel

-- Accepted certificates are exactly padded permutation matrices on `1` entries.
example (x w : List Bool) (hw : w.length = x.length) :
    verifier (x, w) = true ↔ ∃ nb bs, Valid x nb bs ∧
      Target (Computability.decodeNat nb) (bs.map fun b => !b.isEmpty) w :=
  verifier_iff x w hw

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPCompleteMembershipTest
