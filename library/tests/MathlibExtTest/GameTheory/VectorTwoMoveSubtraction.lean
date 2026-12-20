/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.VectorTwoMoveSubtraction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

open MathlibExt.GameTheory.VectorSubtraction

namespace MathlibExtTest.GameTheory.VectorTwoMoveSubtraction

-- The last coordinate is untouched by either move. The first two coordinates separately
-- constrain the labels, while the third is consumed by both labels at different rates.
private def R : Rules 4 where
  step i := if i then ![0, 3, 2, 0] else ![2, 0, 1, 0]
  ne_zero i := by cases i <;> decide

private def boundary : Fin 4 → ℕ := ![6, 6, 2, 17]
private def translated : Fin 4 → ℕ := ![2006, 3006, 3002, 17]

-- The sum fits exactly 1000 times. The unchanged fourth coordinate does not enter division.
example : copies R.period translated R.period_ne = 1000 ∧ R.remainder translated = boundary := by
  decide

-- Both labels initially fit at the boundary but they cannot be mixed. Repeating the first
-- label would give two moves, whereas the second label wins immediately.
example : R.step false ≤ boundary ∧ R.step true ≤ boundary ∧ ¬ R.period ≤ boundary ∧
    copies (R.step false) boundary (R.ne_zero false) = 2 ∧
    copies (R.step true) boundary (R.ne_zero true) = 1 := by decide

example : ¬ R.Loses translated := by
  rw [R.loses_iff_even_copies]
  exact fun h => (by decide : copies (R.step true) (R.remainder translated) _ % 2 ≠ 0) (h true)

example : R.Loses (boundary - R.step true) ∧ ¬ R.Loses (boundary - R.step false) := by
  constructor <;> rw [R.loses_iff_even_copies] <;> decide

-- Only the first move fits, twice. A terminal position need not be the zero vector.
example : R.Loses ![4, 0, 2, 7] ∧ R.Loses ![1, 20, 0, 9] := by
  constructor <;> rw [R.loses_iff_even_copies] <;> decide

end MathlibExtTest.GameTheory.VectorTwoMoveSubtraction
