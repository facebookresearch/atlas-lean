/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Upper

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : Summable (fun n : evenPseudoprimes => (n.val : ℝ)⁻¹) := by
  simpa only [one_div] using summable

example (n : evenPseudoprimes) : 1 / (n.val : ℝ) ≤ 577 / 100000 := by
  simpa using finite_bound {n}

example : (∑' n : evenPseudoprimes, 1 / (n.val : ℝ)) < 59 / 10000 := upper

end MathlibExt.NumberTheory.EvenPseudoprimeSum
