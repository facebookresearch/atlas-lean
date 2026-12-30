/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.RandomThreeSat.Internal.Rates

/-!
# Positive and negative examples for the degree certificate
-/

namespace CSLibExtTest.RandomThreeSat.Certificate

open MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
open MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

-- Compare 1 with 1 + X. A borrow in X - 1 must not pass the same test.
example : checkPacked 10 2 1 1 2 11 = true := by decide +kernel
example : checkPacked 10 2 1 1 1 10 = false := by decide +kernel
example : checkPacked 10 2 1 10 1 1 = false := by decide +kernel
example : checkPacked 10 2 0 0 10 10 = false := by decide +kernel

private def emptyTable : Slab := ⟨1000000000, 900000000, 0, 1000000, 0⟩

private def fullTable : Slab := ⟨clock, clock, 0, 0, (1 <<< (640 * 136)) - 1⟩

-- A sparse interval passes the resource bounds, but cannot be the initial one.
example : checkSlab emptyTable = true := by decide +kernel
example : checkSlab { emptyTable with y := emptyTable.w } = false := by decide +kernel
example : checkStart emptyTable = false := by decide +kernel
example : checkEnd emptyTable = true := by decide +kernel

-- Filling all the fields gives adequate initial coverage, but not a sparse endpoint.
example : checkStart fullTable = true := by decide +kernel
example : checkStart { fullTable with data := 0 } = false := by decide +kernel
example : checkEnd fullTable = false := by decide +kernel
example : checkJoin fullTable fullTable = true := by decide +kernel
example : checkJoin fullTable { fullTable with data := 0 } = false := by decide +kernel
example : checkJoin fullTable emptyTable = false := by decide +kernel

end CSLibExtTest.RandomThreeSat.Certificate
