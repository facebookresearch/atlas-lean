/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.AlternatingTreeCertificates
meta import CSLibExt.Complexity.BooleanFunctions.AlternatingTreeCertificates

open Cslib.QueryComplexity Cslib.QueryComplexity.AlternatingTree

-- At height three the two output classes need different certificate sizes. The first
-- pair of leaves is a winning OR subtree, but does not alone certify the AND above it.
#guard (formula 3 true (fun i ↦ decide (i.val = 0 ∨ i.val = 2)),
  formula 3 true (fun i ↦ decide (i.val = 0 ∨ i.val = 1))) == (true, false)

example (x : Fin 8 → Bool) (hx : formula 3 true x = true) :
    certificateComplexityAt (formula 3 true) x = 2 := by rw [certificate_at, hx]; decide

example (x : Fin 8 → Bool) (hx : formula 3 true x = false) :
    certificateComplexityAt (formula 3 true) x = 4 := by rw [certificate_at, hx]; decide

example (v : Bool) : certificateComplexity (formula 0 v) = 1 := certificate_worst 0 v

example : certificateComplexity (formula 6 false) = 8 := certificate_worst 6 false
