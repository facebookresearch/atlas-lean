/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedAnchorVarianceProbes
import Mathlib.Tactic

/-! # Variance cost of a shared probe anchor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan analyzes the variance of sampled scores. Reusing an anchor in squared-difference measurements and its exact excess second moment are treated here. -/

open MathlibExt.Probability.SharedAnchorVarianceProbes
namespace SharedAnchorVarianceProbesTest
-- The raw difference probe is zero for equal values and four across a two-unit gap.
example : probe (fun i : Bool ↦ if i then 3 else 1) false false=0 ∧
    probe (fun i : Bool ↦ if i then 3 else 1) false true=4 := by norm_num [probe]
end SharedAnchorVarianceProbesTest
