/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidGroup.PermSeven

open MathlibExt.GroupTheory.BraidGroup.PermSeven

-- The digits of the code of a permutation are its values.
example : code 1 = 0o6543210 := by decide +kernel

example : code (Equiv.swap 0 1) = 0o6543201 := by decide +kernel

-- A three-cycle fixes four points, and its cube fixes all seven.
example : fxs (code (Equiv.swap 0 1 * Equiv.swap 1 2)) = 4 + 8 * (4 + 8 * 7) := by decide +kernel

-- The test finds a primitive word with other fixed points for a pair of three-cycles.
example : test (code (Equiv.swap 0 1 * Equiv.swap 1 2)) (code (Equiv.swap 1 2 * Equiv.swap 2 3)) =
    true := by
  decide +kernel

-- It finds none for two commuting double transpositions, the exception in the statement.
example : test (code (Equiv.swap 0 2 * Equiv.swap 1 3)) (code (Equiv.swap 0 1 * Equiv.swap 2 3)) =
    false := by
  decide +kernel
