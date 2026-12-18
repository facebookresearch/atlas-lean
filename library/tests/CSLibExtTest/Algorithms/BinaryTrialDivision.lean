/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.BinaryTrialDivision
meta import CSLibExt.Algorithms.BinaryTrialDivision

/-! # First hits, exhausting the divisor range, and zero padding -/

open Cslib.Algorithms.TrialDivision

#guard trial [] == (none, 0)
#guard trial [true, false] == (none, 0)
#guard trial (Nat.toBitsBE 5 25) == (some 5, 20)
#guard trial (Nat.toBitsBE 8 25) == (some 5, 32)
#guard trial (Nat.toBitsBE 5 29) == (none, 135)
#guard trial (Nat.toBitsBE 5 30) == (some 2, 5)
