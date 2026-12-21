/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.OddDivisors

-- Order zero counts odd divisors.
example {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => ((n.divisors.filter Odd).card : ℂ)) s =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta s * riemannZeta s := by
  simpa using (Nat.LSeriesHasSum_oddDivisorPow 0 (by simpa using hs)).LSeries_eq
