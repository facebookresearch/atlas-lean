/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.FixedSharePrior
import Mathlib.Tactic

/-!
# Tests for the Fixed-Share prior and the share rate

* With $N = 2$ experts and $3$ rounds, the prior with $\alpha = 1/2$ gives the sequence
  $(0, 0, 1)$, with one switch, the mass $3/32$.
* The prior with $N = 2$, $\alpha = 1/2$ sums to $1$ over the sequences of $3$ experts.
* With $T = 11$ rounds and $k = 2$ switches the best share rate is $1/5$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.FixedSharePrior

open CSLibExt.MachineLearning.FixedSharePrior

/-- With $N = 2$ experts and $3$ rounds, the prior with $\alpha = 1/2$ gives the sequence
$(0, 0, 1)$ the mass $3/32$, and it has one switch. -/
example : prior 2 (1 / 2) (![0, 0, 1] : Fin 3 → Fin 2) = 3 / 32 ∧
    switches (![0, 0, 1] : Fin 3 → Fin 2) = 1 := by
  constructor
  · simp [prior, transition, Fin.prod_univ_two]
    norm_num
  · decide

/-- The prior with $N = 2$, $\alpha = 1/2$ sums to $1$ over the sequences of $3$ experts. -/
example : ∑ a : Fin 3 → Fin 2, prior 2 (1 / 2) a = 1 := sum_prior _ 2

/-- With $T = 11$ rounds and $k = 2$ switches the best share rate is $1/5$: its penalty is at most
that of every share rate in $(0, 1)$. -/
example (N : ℕ) {η α : ℝ} (hη : 0 < η) (hα0 : 0 < α) (hα1 : α < 1) :
    penalty N 11 2 η (1 / 5) ≤ penalty N 11 2 η α := by
  have h := penalty_rate_le (N := N) (T := 11) (k := 2) (by norm_num) (by norm_num) hη hα0 hα1
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.FixedSharePrior
