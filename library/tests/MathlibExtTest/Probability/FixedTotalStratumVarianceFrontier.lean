/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FixedTotalStratumVarianceFrontier
import Mathlib.Tactic

/-! # Worst-case mark allocation for fixed stratified sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite oracle scores, p. 24; §3.5.4, sample variance expansion, pp. 68–69. Vadhan estimates finite averages and expands sample covariances. The adversarial placement of a fixed total of marks, not allocation of the sampler budget, is optimized here. -/

open MathlibExt.Probability.FixedTotalStratumVarianceFrontier
namespace FixedTotalStratumVarianceFrontierTest
-- For sizes three and three, splitting two marks gives higher variance than concentrating them.
example : noise (fun _ : Bool ↦ 3) (fun _ ↦ 1)>
    noise (fun _ : Bool ↦ 3) (fun b ↦ if b then 2 else 0) := by
  norm_num [noise,Fintype.sum_bool]
end FixedTotalStratumVarianceFrontierTest
