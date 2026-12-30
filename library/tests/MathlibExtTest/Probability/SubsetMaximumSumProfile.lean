/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SubsetMaximumSumProfile
import Mathlib.Tactic

/-! # Reconstructing finite score populations from expected maxima

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, numerical sampling, pp. 24–25. Vadhan estimates numerical oracle averages. Sampling without replacement and the inverse from maximum profiles are proved here. -/

open MathlibExt.Probability.SubsetMaximumSumProfile
namespace SubsetMaximumSumProfileTest
example : decode 2 (fun k ↦ if k=0 then 5 else 3)=[3,2] := by
  norm_num [decode]
end SubsetMaximumSumProfileTest
