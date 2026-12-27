/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DeadlineNormalizedRenewalSupport
import Mathlib.Tactic

/-! # Possible misses in deadline-conditioned renewal histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan discusses hitting events along sampled walks. The support
criterion with an unobserved recording rate is local. -/

namespace DeadlineNormalizedRenewalSupportTest
open MathlibExt.Probability.DeadlineNormalizedRenewalSupport

example : ¬∃ p<1, fits 2 (fun k ↦ if k=0 then 1 else 0) p := by
  intro fit
  have c := (criterion 2 (fun k ↦ if k=0 then 1 else 0)
    (by intro i _; split <;> norm_num) (by norm_num [Fin.sum_univ_succ])).1.1 fit
  have z := c 0 0 (by decide) (by norm_num) (by norm_num)
  norm_num at z

end DeadlineNormalizedRenewalSupportTest
