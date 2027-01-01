/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.OrderSum

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Real

example (h : orderOf (2 : ZMod 7) = 3) : log 7 ≤ 0.7 * 3 := by
  simpa using order_logs (l := 3) (by decide) {7} (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨by decide, h⟩)

example (h : Allowed 7) : log 7 * errorTerm (orderOf (2 : ZMod 7)) ≤ (384 + 550) * 0.7 := by
  simpa using order_bound {7} (by simpa using h)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
