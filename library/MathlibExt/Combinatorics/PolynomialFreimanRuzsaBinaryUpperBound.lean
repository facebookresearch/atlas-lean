/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinary

import MathlibExt.Combinatorics.PolynomialFreimanRuzsaExponentNine

/-!
# Upper bound for the binary coset-cover exponent

The number $7 + \sqrt{17}$ is an admissible asymptotic coset-cover exponent over the two-element
field. This follows from the admissibility of $9$, since $9 \le 7 + \sqrt{17}$ and every real number
above an admissible exponent is admissible.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted

/-- **Statement of the Gowers–Green–Manners–Tao exponent $7 + \sqrt{17}$.** The proposition that
$7 + \sqrt{17}$ is an admissible asymptotic coset-cover exponent.

Source: GGMT, arXiv:2311.05762, and Optimization Problems constant 18a. -/
def ggmt2025UpperBound7Sqrt17 : Prop :=
  IsAsymptoticCosetCoverExponent (7 + Real.sqrt 17)

/-- **Gowers–Green–Manners–Tao exponent $7 + \sqrt{17}$.** The number $7 + \sqrt{17}$ is an
admissible asymptotic coset-cover exponent.

Source: GGMT, arXiv:2311.05762, and Optimization Problems constant 18a. -/
public theorem ggmt2025UpperBound7Sqrt17_holds : ggmt2025UpperBound7Sqrt17 := by
  intro ε hε
  obtain ⟨K₀, hK₀, h⟩ := liao2024UpperBound9_holds ε hε
  refine ⟨K₀, hK₀, fun K hK n A hA hAK ↦ ?_⟩
  obtain ⟨H, hH, hcov⟩ := h K hK n A hA hAK
  have h17 : 2 ≤ √17 := Real.le_sqrt_of_sq_le (by norm_num)
  exact ⟨H, hH, hcov.mono (Real.rpow_le_rpow_of_exponent_le (hK₀.trans hK) (by linarith))⟩

end MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
