/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscountedHiddenSiteIntersection
import Mathlib.Tactic

/-! # Normalized return curves through one hidden site

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan studies transitions along a walk. We discount visits to an unobserved site and discard the missing row mass. -/

namespace DiscountedHiddenSiteIntersectionTest
open MathlibExt.Probability.DiscountedHiddenSiteIntersection

example : row (1/4) 0 (2/5) (3/10) 1 = row (1/2) 0 (2/5) (7/20) 1 := by
  norm_num [row]

end DiscountedHiddenSiteIntersectionTest
