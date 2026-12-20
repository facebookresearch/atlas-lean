/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineMemNP

/-! # Membership in NP for 3-colorability with girth at least nine -/

open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine

example : threeColorabilityGirthNineDec ∈ Cslib.Complexity.NP :=
  threeColorabilityGirthNine_mem_NP

-- A single edge cannot serve as its own detour, even with many isolated vertices.
example : girthTest (MetaMathlibExt.BitstringEncoding.bitEncode
    ((2 ^ 40, [(0, 1)], 3) : ℕ × List (ℕ × ℕ) × ℕ)) = true := by decide

-- Both sides of the cutoff, with some edges listed backwards.
example : shortCycle [(0, 1), (2, 1), (2, 3), (3, 4), (5, 4), (5, 6), (6, 7), (7, 0)] =
    true := by decide

example : shortCycle [(0, 1), (2, 1), (2, 3), (3, 4), (5, 4), (5, 6), (6, 7), (7, 8), (8, 0)] =
    false := by decide

#print axioms threeColorabilityGirthNine_mem_NP
