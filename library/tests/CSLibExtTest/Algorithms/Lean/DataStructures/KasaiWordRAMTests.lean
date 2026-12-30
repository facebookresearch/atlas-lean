/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.KasaiWordRAM
import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
import Mathlib.Logic.Equiv.Basic
meta import CSLibExt.Algorithms.Lean.DataStructures.KasaiWordRAM
meta import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
meta import Mathlib.Logic.Equiv.Basic

/-!
# Tests for the predecessor scan with natural-number letters

Each test supplies the suffix array and exchanges letter codes zero and one. The step budget
is exact: halting early, stepping out of memory or failing to halt gives no output.
-/

namespace CSLibExtTest.KasaiWordRAM

open Cslib.Algorithms.Lean.SuffixArray Cslib.Computability.Machines.WordRAM
open Cslib.Algorithms.Lean.SuffixArray.KasaiRAM

private def scan (s : List ℕ) (t : ℕ) : Option (List ℕ × ℕ) := do
  let x := input s (suffixArray s) (Equiv.swap 0 1)
  let z ← runExact program t (start x)
  return (output s.length z, comparisons t (start x))

-- Neither size has a pair of adjacent suffixes.
#guard scan [] 9 == some ([], 0)
#guard scan [7] 26 == some ([], 0)

-- Count the mismatch, but not a test for the end of a suffix.
#guard scan [0, 1] 59 == some ([0], 1)
#guard scan [0, 0] 68 == some ([1], 1)

-- After three successful comparisons at position zero, each remaining prefix is carried.
#guard scan [7, 7, 7, 7] 152 == some ([1, 2, 3], 3)

-- The smallest suffix is at an interior position. The last output is not in text order.
#guard scan [0, 1, 0, 1] 143 == some ([2, 0, 1], 3)

-- The next predecessor can extend the carried length before the first mismatch.
#guard scan [0, 0, 0, 1, 0, 0] 239 == some ([1, 2, 2, 1, 0], 7)
#guard scan [1, 0, 2, 0, 2, 0] 218 == some (lcpArray [1, 0, 2, 0, 2, 0], 5)

end CSLibExtTest.KasaiWordRAM
