/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ForeheadColumnHistograms

open MathlibExt.Computability.CommunicationComplexity

-- For four parties, disagreement in the intersection count forces a gap of six in weight two.
example (A B : ℕ → ℕ)
    (h : ∀ j < 4, (4 - j) * A j + (j + 1) * A (j + 1) =
      (4 - j) * B j + (j + 1) * B (j + 1))
    (hne : A 4 ≠ B 4) : (6 : ℤ) ≤ |(A 2 : ℤ) - B 2| :=
  histogram_binomial_separation 4 A B h hne 2 (by decide)
