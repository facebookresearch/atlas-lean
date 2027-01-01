/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PivotParityConditionalIndependence
import Mathlib.Tactic

/-! # Pairwise independence after disclosing a pivot parity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5, pairwise independence, pp. 64–65; §3.6, signed moments, p. 76. Vadhan studies pairwise independence and products of signs. The simultaneous independence criterion in the two conditional laws is proved here. -/

namespace PivotParityConditionalIndependenceTest
open MathlibExt.Probability.PivotParityConditionalIndependence
local notation "sign" => MathlibExt.Probability.MarkovMixing.sgn
example (a b : Bool) : sign a*sign b=if a=b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [MathlibExt.Probability.MarkovMixing.sgn]
end PivotParityConditionalIndependenceTest
