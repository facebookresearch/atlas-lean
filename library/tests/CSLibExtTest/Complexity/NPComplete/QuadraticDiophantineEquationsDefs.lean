/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : QuadraticDiophantineEquationsInstance) :
    quadraticDiophantineEquationsDec (bitEncode i) = true ↔
      WellFormed i ∧ QuadraticDiophantineEquationsFeasible i := by
  simp [quadraticDiophantineEquationsDec, bitDecode_bitEncode]

/-- The decision problem accepts `(1, 1, 5)`: `1 · 2² + 1 · 1 = 5`. -/
example : quadraticDiophantineEquationsDec
    (bitEncode ((1, 1, 5) : QuadraticDiophantineEquationsInstance)) = true := by
  have hw : WellFormed ((1, 1, 5) : QuadraticDiophantineEquationsInstance) := by
    unfold WellFormed; decide
  have hf : QuadraticDiophantineEquationsFeasible (1, 1, 5) :=
    ⟨2, 1, by decide, by decide, by decide⟩
  simp [quadraticDiophantineEquationsDec, bitDecode_bitEncode, hw, hf]

/-- `2x² + 2y = 3` has no solution: the left side is even. -/
private theorem parity_infeasible : ¬ QuadraticDiophantineEquationsFeasible (2, 2, 3) := by
  rintro ⟨x, y, -, -, h⟩
  dsimp only at h
  omega

/-- The decision problem rejects the well-formed instance `(2, 2, 3)`. -/
example : WellFormed ((2, 2, 3) : QuadraticDiophantineEquationsInstance) ∧
    quadraticDiophantineEquationsDec
      (bitEncode ((2, 2, 3) : QuadraticDiophantineEquationsInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [quadraticDiophantineEquationsDec, bitDecode_bitEncode, parity_infeasible]⟩

/-- Both unknowns must be positive: `x² + y = 1` would need `x = 0` or `y = 0`. -/
example : ¬ QuadraticDiophantineEquationsFeasible (1, 1, 1) := by
  rintro ⟨x, y, hx, hy, h⟩
  dsimp only at h
  have : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ hx
  omega

/-- A zero coefficient `a` is malformed, although `0 · 1² + 1 · 2 = 2`. -/
example : QuadraticDiophantineEquationsFeasible (0, 1, 2) ∧
    ¬ WellFormed ((0, 1, 2) : QuadraticDiophantineEquationsInstance) :=
  ⟨⟨1, 2, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A zero coefficient `b` is malformed, although `1 · 2² + 0 · 1 = 4`. -/
example : QuadraticDiophantineEquationsFeasible (1, 0, 4) ∧
    ¬ WellFormed ((1, 0, 4) : QuadraticDiophantineEquationsInstance) :=
  ⟨⟨2, 1, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : quadraticDiophantineEquationsDec [true] = false := by
  have h : bitDecode (α := QuadraticDiophantineEquationsInstance) [true] = none := rfl
  simp [quadraticDiophantineEquationsDec, h]

end MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations
