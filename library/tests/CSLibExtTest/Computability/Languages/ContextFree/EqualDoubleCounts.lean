/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.ContextFree.EqualDoubleCounts

open Cslib.Language (equalDoubleCounts)
open Cslib.Algorithms.Lean.StringMatching (occurrences)

example : [] ∈ equalDoubleCounts := rfl
example : [true] ∈ equalDoubleCounts := rfl
example : [false, true, true, false, false] ∈ equalDoubleCounts := rfl
example : [true, false, false, true, true] ∈ equalDoubleCounts := rfl
example : [false, false, false, true, true, true] ∈ equalDoubleCounts := rfl

-- In 00011 the two matches for 00 overlap. Counting disjoint matches would accept this word.
example : occurrences [false, false] [false, false, false, true, true] = [0, 1] := rfl
example : [false, false, false, true, true] ∉ equalDoubleCounts := by
  change 2 ≠ 1
  decide

example : equalDoubleCounts.IsContextFree := Cslib.Language.equalDoubleCounts_isContextFree
example : ¬equalDoubleCounts.IsRegular := Cslib.Language.equalDoubleCounts_not_isRegular
