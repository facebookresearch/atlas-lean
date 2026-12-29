/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SplitCountInteriorFiber
import Mathlib.Tactic

/-! # Count ambiguity after unanimous panels are dropped

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), pp. 1–336,
§2.2.3, Theorem 2.21, p. 22. Vadhan describes independent repetitions for error reduction. The
indistinguishable count laws under censoring are local. -/

namespace SplitCountInteriorFiberTest
open MathlibExt.Probability.SplitCountInteriorFiber Polynomial

example : (count ![(1/4:ℝ),1/2,3/4]).eval 2 = 105/32 := by
  norm_num [count,Fin.prod_univ_succ, eval_prod]

end SplitCountInteriorFiberTest
