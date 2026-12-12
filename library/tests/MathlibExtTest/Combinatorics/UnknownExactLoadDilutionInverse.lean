/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnknownExactLoadDilutionInverse
import Mathlib.Tactic

/-! # Threshold and inventory identification from exact-load readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, pp. 66–67. Vadhan analyzes collisions in a static directory. The exact-load thinning experiment with an unknown threshold is proved here. -/

namespace UnknownExactLoadDilutionInverseTest
open MathlibExt.Combinatorics.UnknownExactLoadDilutionInverse
example : (curve 3 2 (fun i ↦ if i=3 then 1 else 0)).eval (1/2)=3/8 := by
  norm_num [curve,invPoly,Polynomial.eval_comp,Finset.sum_range_succ,Nat.choose]
end UnknownExactLoadDilutionInverseTest
