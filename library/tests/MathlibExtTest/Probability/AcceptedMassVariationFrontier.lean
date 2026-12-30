/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AcceptedMassVariationFrontier
import Mathlib.Tactic

/-! # Variation frontier for thinning at a fixed rate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169. Vadhan compares a deterministic output law with uniform. Here randomized symbol-dependent rejection is permitted, the comparison law may be nonuniform, and the acceptance budget is fixed. -/

open MathlibExt.Probability.AcceptedMassVariationFrontier Finset
namespace AcceptedMassVariationFrontierTest
-- From masses 1/4 and 3/4, accepting half the draws can yield a fair bit. At acceptance
-- 3/4 the scarce symbol falls short by 1/8 in raw mass, hence by 1/6 after conditioning.
private noncomputable def p (i : Bool) : ℝ := if i then 1/4 else 3/4
example : deficit p (fun _ ↦ 1/2) (1/2)=0 ∧ deficit p (fun _ ↦ 1/2) (3/4)/(3/4)=1/6 := by
  norm_num [deficit,p,Fintype.sum_bool]
end AcceptedMassVariationFrontierTest
