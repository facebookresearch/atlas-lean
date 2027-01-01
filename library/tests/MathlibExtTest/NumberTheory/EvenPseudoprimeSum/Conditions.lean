/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Conditions

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : ¬ orderOf (2 : ZMod 7) ∣ 5 := by
  rw [order_dvd_iff (by decide)]
  decide

example (h : Allowed 73) : orderOf (2 : ZMod 73) ∣ 9 := by
  have he := (powCriterion (B := 10) h (by decide)).1
  exact he

end MathlibExt.NumberTheory.EvenPseudoprimeSum
