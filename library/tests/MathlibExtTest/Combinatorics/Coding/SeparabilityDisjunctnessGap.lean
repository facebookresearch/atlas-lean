/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SeparabilityDisjunctnessGap
import Mathlib.Tactic

namespace SeparabilityGapTest
open GroupTesting.SeparabilityGap Finset

-- In the four-row, three-column example, inspection of all supports of size at most two
-- distinguishes them. Yet the two ordinary columns already cover the entire extra column.
private abbrev I := Option (Fin 2)
private abbrev R := Fin 2 × Bool
example : (∀ S T : Finset I, S.card ≤ 2 → T.card ≤ 2 →
    S.biUnion (columns 2) = T.biUnion (columns 2) → S = T) ∧
    columns 2 none ⊆ ({some 0, some 1} : Finset I).biUnion (columns 2) := by decide +kernel

-- Removing the only distinguishing row from these two nested supports gives identical reports.
-- Thus ordinary separability does not imply even one-erasure robustness.
example : let A : Finset I := {some 0}
    let B := insert none A
    let erased : Finset R := {(1, false)}
    A.biUnion (columns 2) ≠ B.biUnion (columns 2) ∧
    A.biUnion (columns 2) \ erased = B.biUnion (columns 2) \ erased := by decide +kernel

-- Repeating every test once guarantees that any separating row has a surviving copy.
-- In this tiny double-row table, each column has two private rows against the other one.
private def twins (j : Fin 2) : Finset R := {(j, true), (j, false)}
example : Separates twins 2 1 ∧ ∀ i j : Fin 2, i ≠ j → 1 < (twins i \ twins j).card := by
  constructor
  · unfold Separates; decide +kernel
  · decide +kernel

end SeparabilityGapTest
