/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntegerScoreMaximumMeanInversion
import Mathlib.Tactic

/-! # Inversion from means of iid score maxima

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, sampling finite oracle scores, p. 24; §2.2.3, independent repetitions, pp. 22–23. Vadhan averages finite oracle scores on independent reads. Here only the expectation of the maximum at each batch size is available. -/

open MathlibExt.Probability.IntegerScoreMaximumMeanInversion
namespace IntegerScoreMaximumMeanInversionTest
-- On a binary score scale, two independent fair readings give an expected maximum of
-- three quarters.
example : maximumMean (fun _ : Fin 1 ↦ 1/2) 2=3/4 := by norm_num [maximumMean]
end IntegerScoreMaximumMeanInversionTest
