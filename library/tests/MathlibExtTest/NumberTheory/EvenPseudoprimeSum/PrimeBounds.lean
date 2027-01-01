/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.PrimeBounds

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example {p : ℕ} (ha : Allowed p) (hp : 1024 ≤ p) :
    coefficient p / ((p : ℝ) * orderOf (2 : ZMod p)) < 55 / 10000 := by
  simpa using prime_bound {p} (by simpa using And.intro ha hp)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
