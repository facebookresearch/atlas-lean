/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Diagnostics.DifferenceVersusMean
public import MathlibExt.Probability.FiniteProbability

/-!
# Estimated limits of agreement for paired devices

The estimated 95% limits of agreement of two devices are the mean of the paired differences minus
and plus 1.96 sample standard deviations of those differences.

## Main definitions

* `Domains.Biology.Diagnostics.agreementLimits`: the pair of the lower and the upper limit.
-/

@[expose] public section

namespace Domains.Biology.Diagnostics

open MathlibExt.Probability.FiniteProbability
open WantedExt.Biology.DifferenceVersusMeanWanted

/-- **Estimated limits of agreement for paired devices.** Let two devices A and B give one pair of
readings $(a_i, b_i)$, in the same unit, on each subject $i$ of a finite sample. Let
$d_i = a_i - b_i$ be the vertical coordinates of the difference-versus-mean plot, and put

$$\bar d = \frac1n \sum_i d_i, \qquad s_d = \sqrt{\frac1{n-1} \sum_i (d_i - \bar d)^2},$$

where $n$ is the number of subjects. The estimated 95% limits of agreement, using the 1.96
convention, are the lower limit $\bar d - 1.96\, s_d$ and the upper limit $\bar d + 1.96\, s_d$; the
value is this pair, in this order.

The definition is meant for $n \ge 2$. With one subject the division by $n - 1 = 0$ gives $0$, so
both limits are the single difference, and with none both limits are $0$. The limits are estimates
computed from the sample: nothing is claimed about how many of its differences, or of the
differences in another sample, lie between them.

Source: J. M. Bland and D. G. Altman, *Statistical methods for assessing agreement between two
methods of clinical measurement*, The Lancet (1986), sections on measuring agreement and on the
precision of estimated limits of agreement. -/
noncomputable def agreementLimits {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ × ℝ :=
  let d : ι → ℝ := fun i => ((differenceVersusMeanPlot ι).1 a b i).2
  (sampleMean d - 49 / 25 * √(sampleVarUnbiased d), sampleMean d + 49 / 25 * √(sampleVarUnbiased d))

end Domains.Biology.Diagnostics
