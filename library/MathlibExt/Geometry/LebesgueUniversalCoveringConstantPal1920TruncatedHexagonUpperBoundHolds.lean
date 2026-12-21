/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LebesgueUniversalCoveringConstant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.LebesgueUniversalCoveringHansen

/-!
# Pál's truncated hexagon upper bound for Lebesgue's universal covering constant

The Lebesgue universal covering constant is at most $2 - 2/\sqrt{3}$, the bound
given by Pál's truncated hexagon. The statement is
`pal1920TruncatedHexagonUpperBound`, proved in
`pal1920TruncatedHexagonUpperBound_holds` by combining Hansen's corrected upper
bound $0.844137708398$ with the numerical estimate
$0.844137708398 \le 2 - 2/\sqrt{3}$.

## References

* Julius Pál, *Über ein elementares Variationsproblem*, Danske Vid. Selsk. Math.-Fys. Medd. 3
  (1920), no. 2: truncated hexagon bound.
-/

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

@[expose] public noncomputable section

/-- **Statement of Pál's truncated hexagon bound.** The proposition that the Lebesgue universal
covering constant is at most $2 - 2/\sqrt{3}$, the bound given by Pál's truncated hexagon. -/
def pal1920TruncatedHexagonUpperBound : Prop :=
  lebesgueUniversalCoveringConstant ≤
    ENNReal.ofReal (2 - 2 / Real.sqrt 3)

/-- A lower bound on $\sqrt{3}$ used for the numerical estimate. -/
private theorem sqrt_three_gt : (1.7304 : ℝ) < Real.sqrt 3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Hansen's decimal bound implies Pál's truncated hexagon bound. -/
private theorem hansen_bound_le_truncated_hexagon_bound :
    (0.844137708398 : ℝ) ≤ 2 - 2 / Real.sqrt 3 := by
  have hdiv : (2 : ℝ) / Real.sqrt 3 < 2 / 1.7304 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_three_gt
  have hnum : (0.844137708398 : ℝ) ≤ 2 - 2 / 1.7304 := by norm_num
  linarith

/-- **Pál's truncated hexagon bound.** The Lebesgue universal covering constant is at most
$2 - 2/\sqrt{3}$.

Source: Pál, Über ein elementares Variationsproblem (1920), truncated hexagon bound. -/
theorem pal1920TruncatedHexagonUpperBound_holds : pal1920TruncatedHexagonUpperBound := by
  unfold pal1920TruncatedHexagonUpperBound
  calc
    lebesgueUniversalCoveringConstant ≤ ENNReal.ofReal 0.844137708398 :=
      hansen1992CorrectedBBG2015UpperBound_holds
    _ ≤ ENNReal.ofReal (2 - 2 / Real.sqrt 3) :=
      ENNReal.ofReal_le_ofReal hansen_bound_le_truncated_hexagon_bound

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
