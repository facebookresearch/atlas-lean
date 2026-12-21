/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.RandomCodePairDistances
import Mathlib.Tactic.NormNum

/-! # Enumeration of independently sampled one-bit codebooks -/

namespace MathlibExtTest.Combinatorics.Coding.RandomCodePairDistances

open MathlibExt.Combinatorics.Coding.RandomCodePairDistances Finset

private abbrev B := Fin 3 → Fin 1 → Bool

-- Among the eight tables, two have all labels colliding (three pairs) and six have one pair.
-- Exactly two tables satisfy both collision events (0,1) and (1,2): probability 1/4, although
-- the events share the middle message. All three events together still have probability 1/4.
example : (univ.filter (fun C : B ↦ closePairs 0 C = 3)).card = 2 ∧
    (univ.filter (fun C : B ↦ closePairs 0 C = 1)).card = 6 ∧
    (univ.filter (fun C : B ↦ C 0 = C 1 ∧ C 1 = C 2)).card = 2 := by decide +kernel

example : avg (fun C : B ↦ (closePairs 0 C : ℝ)) = 3 / 2 ∧
    avg (fun C : B ↦ ((closePairs 0 C : ℝ) - 3 / 2) ^ 2) = 3 / 4 := by
  have h := closePair_moments Bool 3 1 0
  norm_num [ballRatio, Nat.choose] at h ⊢
  exact h

-- With just one label, no collision is possible, even if the ball is the whole word space.
example (C : Fin 1 → Fin 1 → Bool) : closePairs 1 C = 0 := by revert C; decide +kernel

end MathlibExtTest.Combinatorics.Coding.RandomCodePairDistances
