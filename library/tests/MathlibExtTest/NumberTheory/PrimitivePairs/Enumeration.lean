/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.Enumeration

open MetaMathlibExt.PrimitivePairs

private def check (q : ℕ) (ps : List ℕ) (x : ℕ) := q == x && ps == [2]

-- Exactly the powers of two from 2 through 64 occur in this subtree.
example : (search [2] 0 [3]).run check [3, 5, 9, 17, 33, 65] = some [] := by decide +kernel

-- A wrong size, a missing prime, and exhausted fuel must each fail.
example : (search [2] 0 [3]).run check [3, 5, 9, 17, 33, 64] = none := by decide +kernel

example : (search [] 2 [2]).run check [] = none := by decide +kernel

example : (multiples [2] 64 2 2 [2]).run check [3] = none := by decide +kernel
