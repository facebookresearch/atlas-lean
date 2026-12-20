/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubleDiscoveryCountCompression
import Mathlib.Tactic

/-! # Two-horizon compression of repeated-discovery counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan analyzes independent observations. The universal unbiasedness criterion for a coarsened Poisson discovery count is local. -/

namespace DoubleDiscoveryCountCompressionTest
open MathlibExt.Probability.DoubleDiscoveryCountCompression Real

-- Erasing the distinction between zero and one retains unbiasedness at both horizons.
example : ∃ g : ℕ → ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    HasSum (fun k : ℕ ↦ r^k/k.factorial*g (k-1)) (1-exp (-(2*r))*(1+2*r)) := by
  have f := compression (fun k : ℕ ↦ k-1) 1 2 (by norm_num) (by norm_num)
  exact (f.2 (fun i j h ↦ by omega)).2

end DoubleDiscoveryCountCompressionTest
