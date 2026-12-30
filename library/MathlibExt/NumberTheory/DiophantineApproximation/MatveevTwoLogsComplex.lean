/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.Height.NumberField
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Construction

/-!
# Matveev's lower bound for two logarithms (complex case)

`MetaMathlibExt.matveev_two_logs_complex_lower_bound` bounds `‖f η₁ ^ b₁ * f η₂ ^ b₂ - 1‖` from
below when this number is not zero, for nonzero elements `η₁` and `η₂` of a number field `K`, a
field embedding `f : K →+* ℂ` and integers `b₁` and `b₂`.

## References

* E. M. Matveev, "An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers, II", Izv. Math. 64 (2000), 1217–1269: formalized here for two logarithms in
  the complex case.
* Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares Which Are Again Perrin*,
  INTEGERS 25 (2025), Article A70, Theorem 6: the statement.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Matveev's lower bound for two logarithms (complex case).** Let $K$ be a number field of
degree $D = [K : \mathbb{Q}]$ with a field embedding $f : K \to \mathbb{C}$, let
$\eta_1, \eta_2 \in K$ be nonzero, and let $b_1, b_2$ be integers. Let $B$ be a real number with
$|b_1| \le B$ and $|b_2| \le B$, and let $A_1, A_2$ be real numbers with
$A_j \ge \max(D\,h(\eta_j), |\log f(\eta_j)|, 0.16)$ for $j = 1, 2$, where $h$ is the absolute
logarithmic Weil height and $\log$ is the principal branch of the complex logarithm. Put
$\Lambda = f(\eta_1)^{b_1} f(\eta_2)^{b_2} - 1$. If $\Lambda \ne 0$, then

$$|\Lambda| > \exp\bigl(-9.20483 \cdot 10^{11} \, D^2 A_1 A_2 (1 + \log D)(1 + \log(2B))\bigr).$$

Source: Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares
Which Are Again Perrin*, INTEGERS 25 (2025), Article A70, Theorem 6
(`integers-2025-A70-thm-6`). -/
public theorem matveev_two_logs_complex_lower_bound
    {K : Type*} [Field K] [NumberField K] (f : K →+* ℂ)
    {η₁ η₂ : K} (h₁ : η₁ ≠ 0) (h₂ : η₂ ≠ 0) (b₁ b₂ : ℤ) {B A₁ A₂ : ℝ}
    (hB₁ : |(b₁ : ℝ)| ≤ B) (hB₂ : |(b₂ : ℝ)| ≤ B)
    (hA₁ : max (max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ η₁)
      ‖Complex.log (f η₁)‖) 0.16 ≤ A₁)
    (hA₂ : max (max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ η₂)
      ‖Complex.log (f η₂)‖) 0.16 ≤ A₂)
    (hΛ : f η₁ ^ b₁ * f η₂ ^ b₂ - 1 ≠ 0) :
    Real.exp (-(9.20483 * 10 ^ 11 * (Module.finrank ℚ K : ℝ) ^ 2 * A₁ * A₂ *
        (1 + Real.log (Module.finrank ℚ K : ℝ)) * (1 + Real.log (2 * B)))) <
      ‖f η₁ ^ b₁ * f η₂ ^ b₂ - 1‖ := by
  rw [MatveevTwoLogsComplex.Internal.normalized] at hA₁ hA₂
  by_contra! hs
  exact MatveevTwoLogsComplex.Internal.extract
    (MatveevTwoLogsComplex.Internal.reduce f h₁ h₂ hB₁ hB₂ hA₁ hA₂ rfl hΛ hs)

end

end MetaMathlibExt
