/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReciprocalOracleBudgetSurvey
import Mathlib.Tactic

/-! # A hidden lower load behind product-estimator budgets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan motivates estimating a mean by oracle queries.
The per-unit loads $v$ and $c/v$ have fixed product $c>0$, with $0<l\le v\le h$.
For budget $B>0$ and ratio $x>0$, continuous efforts $E_1=Bx/(1+x)$ and $E_2=B/(1+x)$
yield independent nonzero-mean estimates with relative variances $v/E_1$ and $c/(vE_2)$.
The physical excess is the relative variance of their product. -/

namespace ReciprocalOracleBudgetSurveyTest
open MathlibExt.Probability.ReciprocalOracleBudgetSurvey

example : survey 4 1 (3/2) (1/4) = 8/5 ∧ survey 4 1 (3/2) 1 = 9/4 := by
  norm_num [survey]

end ReciprocalOracleBudgetSurveyTest
