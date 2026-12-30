/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityMemNP

/-!
# Tests for the CHROMATIC INDEX of k-regular comparability graphs verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular (ChromaticIndexRegularInstance)

-- The complete graph on `0, 1, 2, 3` is `3`-regular; ordering its vertices by size orients it
-- transitively, and its three perfect matchings give a proper edge coloring with `3` colors.
private def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def rows : List ((ℕ × ℕ) × ℕ) :=
  [((0, 1), 0), ((2, 3), 0), ((0, 2), 1), ((1, 3), 1), ((0, 3), 2), ((1, 2), 2)]

private def cert (rs : List ((ℕ × ℕ) × ℕ)) : List Bool :=
  delimit (bitEncode edges) ++ (delimit (bitEncode (List.replicate 4 0)) ++ bitEncode rs)

example : verify 3 (bitEncode ((4, edges) : ChromaticIndexRegularInstance), cert rows) = true := by
  decide +kernel

-- For `k = 4` the degree sum `12` is not `4 · 4`.
example : verify 4 (bitEncode ((4, edges) : ChromaticIndexRegularInstance), cert rows) = false := by
  decide +kernel

-- The edges `(2, 3)` and `(1, 3)` share vertex `3` and get the same color.
example : verify 3 (bitEncode ((4, edges) : ChromaticIndexRegularInstance),
    cert [((0, 1), 0), ((2, 3), 1), ((0, 2), 1), ((1, 3), 1), ((0, 3), 2), ((1, 2), 2)]) =
      false := by
  decide +kernel

-- The orientation `2 → 0 → 1` needs `2 → 1`, but the edge `1 - 2` points the other way.
example : verify 3 (bitEncode ((4, edges) : ChromaticIndexRegularInstance),
    cert [((0, 1), 0), ((2, 3), 0), ((2, 0), 1), ((1, 3), 1), ((0, 3), 2), ((1, 2), 2)]) =
      false := by
  decide +kernel

example : chromaticIndexRegularComparabilityDec 3 ∈ Cslib.Complexity.NP :=
  chromaticIndexRegularComparability_mem_NP 3 le_rfl

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability
