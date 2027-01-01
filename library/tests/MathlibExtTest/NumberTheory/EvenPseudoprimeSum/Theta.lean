/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Theta

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example {p : ℕ} (hp : Nat.Prime p) (h : 262144 ≤ p) :
    log p / scale p ^ 11 ≤ 1.39 * 262144 * (11 / 3) := by
  simpa using theta_bound {p} (by simpa using And.intro hp h)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
