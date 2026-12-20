/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sieve.SmallSieveLargeBudget

open MathlibExt.NumberTheory.SmallSieveReciprocalSumErdosProblem784Wanted

-- Even a budget arbitrarily close to one from above cannot support the proposed bound.
example (n : ℕ) : ¬ SieveLowerBound (1 + 1 / (n + 1 : ℝ)) :=
  fun h ↦ sieveLowerBoundLargeReciprocalSum_refuted ⟨_, by
    have hpos := one_div_pos.mpr (show 0 < (n + 1 : ℝ) by positivity)
    linarith, h⟩

#print axioms sieveLowerBoundLargeReciprocalSum_refuted
