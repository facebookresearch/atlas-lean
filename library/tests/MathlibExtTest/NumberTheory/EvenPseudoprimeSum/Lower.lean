/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Lower

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : 11 / 1000000 < ∑' n : evenPseudoprimes, (n.val : ℝ)⁻¹ := by
  simpa only [one_div] using lower

end MathlibExt.NumberTheory.EvenPseudoprimeSum
