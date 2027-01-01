/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FixedSizeOddsExchangeAudit
import Mathlib.Tactic

/-! # Product odds on a fixed-cardinality slice

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan studies independent repeated trials. The exchange audit of the unnormalized product weights on the sets of one cardinality and the identifiability of relative odds are proved here. -/

open MathlibExt.Combinatorics.FixedSizeOddsExchangeAudit
open MathlibExt.Probability.ProductPanelRatioShift (weight)
namespace FixedSizeOddsExchangeAuditTest
-- A two-label subset with odds two and three has product weight six.
example : weight (fun i : Bool ↦ if i then 2 else 3) Finset.univ=6 := by
  norm_num [weight,Fintype.prod_bool]
end FixedSizeOddsExchangeAuditTest
