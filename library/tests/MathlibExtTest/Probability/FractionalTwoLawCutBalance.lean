/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FractionalTwoLawCutBalance
import Mathlib.Tactic

/-! # Directional two-law split with fractional shores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31. Vadhan defines a cut by separated endpoints. Independent shore randomization and the directional two-law optimum are derived here. -/

namespace FractionalTwoLawCutBalanceTest
open MathlibExt.Probability.FractionalTwoLawCutBalance

example : dotProduct (fun _ : Bool ↦ (1/2:ℝ)) (fun i ↦ if i then 1 else 0)=1/2 := by
  norm_num [dotProduct,Fintype.sum_bool]

end FractionalTwoLawCutBalanceTest
