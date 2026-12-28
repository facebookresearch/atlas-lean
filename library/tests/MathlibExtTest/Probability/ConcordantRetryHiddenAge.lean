/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConcordantRetryHiddenAge
import Mathlib.Tactic

/-! # Unknown launch age in concordance-selected retry curves

Vadhan amplifies one-sided tests by repetition. Here class reuse and an agreement-selected second
cohort calibrate an unknown retry origin.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.2, one-sided error reduction by repetition, p.
19)][vadhan2012pseudorandomness]. -/

namespace ConcordantRetryHiddenAgeTest
open MathlibExt.Probability.ConcordantRetryHiddenAge

example : pair (1/4) (1/2) 2 1 4 1 2 0 0=(6,9/2) := by norm_num [pair]

end ConcordantRetryHiddenAgeTest
