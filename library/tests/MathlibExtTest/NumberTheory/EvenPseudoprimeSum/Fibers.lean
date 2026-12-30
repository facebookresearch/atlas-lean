/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Fibers

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example : coefficient 1024 = 4 / 3 + (1 + log 1024) / 8 * 2 := by
  norm_num [coefficient, smoothCap]

example {p m : ℕ} (hp : 1024 ≤ p) (ha : Allowed p) (h : IsEvenPseudoprime (2 * m))
    (hm : p ∈ m.primeFactors) (hle : ∀ q ∈ m.primeFactors, q ≤ p) :
    1 / (2 * (m : ℝ)) ≤ coefficient p / ((p : ℝ) * orderOf (2 : ZMod p)) := by
  simpa using fiber_bound hp ha {m} (by simpa using And.intro h (And.intro hm hle))

end MathlibExt.NumberTheory.EvenPseudoprimeSum
