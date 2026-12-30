/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.ModelTheory.TruncatedPDivisibility

namespace MathlibExt.ModelTheory.TruncatedPDivisibilityTest

open MathlibExt.ModelTheory.TruncatedPDivisibility

-- Truncated addition in `I₁₀`: `3 ⊕ 4 = 7`, `6 ⊕ 4 = ∞` since `10` is not below `N`, and `∞`
-- absorbs.
example :
    (truncatedPDivisibility 2 10).1 (some 3) (some 4) = some 7 ∧
      (truncatedPDivisibility 2 10).1 (some 6) (some 4) = none ∧
      (truncatedPDivisibility 2 10).1 none (some 0) = none ∧
      (truncatedPDivisibility 2 10).1 (some 0) none = none := by
  decide

-- `0` is the neutral element on the finite part, for every `N` and `p`.
example (p N : ℕ) (b : Fin N) (h : 0 < N) :
    (truncatedPDivisibility p N).1 (some ⟨0, h⟩) (some b) = some b := by
  simp [truncatedPDivisibility, b.isLt]

-- In `I₁₂` with `p = 2`: `1 ∣₂ 2` (`2 = 2¹ · 1`, both in `[1, 4)`), but `1 ∣₂ 4` fails because `4`
-- is not below `12 / 3`.
example : (truncatedPDivisibility 2 12).2 (some 1) (some 2) ∧
    ¬ (truncatedPDivisibility 2 12).2 (some 1) (some 4) := by
  refine ⟨⟨1, 2, rfl, rfl, Nat.le_refl 1, by decide, by decide, by decide, 1, rfl⟩, ?_⟩
  rintro ⟨a, b, ha, hb, -, -, -, hb3, -⟩
  cases ha
  cases hb
  exact absurd hb3 (by decide)

-- The relation is false when an input is `0` or `∞`.
example (p N : ℕ) (y : Option (Fin N)) (h : 0 < N) :
    ¬ (truncatedPDivisibility p N).2 (some ⟨0, h⟩) y ∧ ¬ (truncatedPDivisibility p N).2 none y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, -, ha1, -⟩
    cases ha
    exact Nat.not_succ_le_zero 0 ha1
  · rintro ⟨a, b, ha, -⟩
    cases ha

-- The structure `I₁₂` for `p = 2`: the constant symbols denote `0`, `1` and `∞`, the function
-- symbol adds `3` and `4` to `7`, and the relation symbol holds at `1` and `2`.
example :
    (truncatedPDivisibilityStructure 2 12 (by decide)).funMap
        (show truncatedPDivisibilityLanguage.Functions 0 from (1 : Fin 3)) ![] = some 1 ∧
      (truncatedPDivisibilityStructure 2 12 (by decide)).funMap
        (show truncatedPDivisibilityLanguage.Functions 0 from (2 : Fin 3)) ![] = none ∧
      (truncatedPDivisibilityStructure 2 12 (by decide)).funMap
        (show truncatedPDivisibilityLanguage.Functions 2 from ()) ![some 3, some 4] = some 7 :=
  ⟨rfl, rfl, rfl⟩

example :
    (truncatedPDivisibilityStructure 2 12 (by decide)).RelMap
      (show truncatedPDivisibilityLanguage.Relations 2 from ()) ![some 1, some 2] :=
  ⟨1, 2, rfl, rfl, Nat.le_refl 1, by decide, by decide, by decide, 1, rfl⟩

end MathlibExt.ModelTheory.TruncatedPDivisibilityTest
