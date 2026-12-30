/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.PrimeSum

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example : (∑ p ∈ Nat.primesLE 1, log p / (p : ℝ)) ≤ log 1 + log 4 := by
  simpa using DuffinSchaeffer.sum_primesLE_log_div_le (N := 1) le_rfl

example : (∑ p ∈ Nat.primesLE 2, log p / ((p : ℝ) - 1)) ≤ log 2 + 4 := by
  simpa using prime_sum (n := 2) le_rfl

end MathlibExt.NumberTheory.EvenPseudoprimeSum
