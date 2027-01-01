/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
import MathlibExt.Probability.BerryEsseen.VanBeek.Large
import MathlibExt.Probability.BerryEsseen.VanBeek.Middle
import MathlibExt.Probability.BerryEsseen.VanBeek.Small

/-!
# An upper bound for the Berry–Esseen constant

For a standardized law with finite third absolute moment and a positive
sample size, split according to the ratio of that moment to the square
root of the sample size. Up to 7/10 the smoothing estimate applies with
two bounds for the Fourier sum, meeting at 1/10. From 7/10 on, a direct
tail estimate suffices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

namespace BerryEsseenWanted

/-- **Statement of van Beek's Berry–Esseen bound.** The proposition that the Berry–Esseen
constant $C_0$ is at most $0.7975$. Here $C_0$ is the infimum of the real numbers $C$ such that
for every probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third
absolute moment $\beta_3 = \int |x|^3 \, d\mu(x)$, and every integer $n \ge 1$, the distribution
function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, where $X_1, \dots, X_n$ are independent with
law $\mu$, satisfies $\sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)| \le C \beta_3 / \sqrt{n}$; here
$\Phi$ is the standard normal distribution function.

Source: catalogue C19a, upper row vB1972; original primary text is not retained here. -/
def vanBeek1972UpperBound : Prop := value ≤ (7975 / 10000 : ℝ)

/-- **Van Beek's upper bound for the Berry–Esseen constant.** The Berry–Esseen constant $C_0$ is
at most $0.7975$. Here $C_0$ is the infimum of the real numbers $C$ such that for every
probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute
moment $\beta_3 = \int |x|^3 \, d\mu(x)$, and every integer $n \ge 1$, the distribution function
$F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, where $X_1, \dots, X_n$ are independent with law $\mu$,
satisfies $\sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)| \le C \beta_3 / \sqrt{n}$; here $\Phi$ is
the standard normal distribution function.

Source: catalogue C19a, vB1972 upper row. -/
theorem vanBeek1972UpperBound_holds : vanBeek1972UpperBound := by
  apply value_le_of_isAdmissible
  intro μ h n
  rw [mul_div_assoc]
  let δ := thirdMoment μ / Real.sqrt (n.val : ℝ)
  have hp : 0 < δ := by
    have := thirdMoment_positive h
    have := n.property
    unfold δ
    positivity
  rcases le_total (7 / 10) δ with hd | hd
  · exact BerryEsseen.VanBeek.error_large h hd
  refine BerryEsseen.VanBeek.error_of_grid h rfl hd ?_
  rcases le_total δ (1 / 10) with hu | hu
  · exact BerryEsseen.VanBeek.grid_small hp hu
  exact BerryEsseen.VanBeek.grid_middle hu hd

end BerryEsseenWanted
