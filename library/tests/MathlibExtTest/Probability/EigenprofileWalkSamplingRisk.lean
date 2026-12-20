/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EigenprofileWalkSamplingRisk
import Mathlib.Tactic

/-! # Finite-horizon risk for a walk eigenfunction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Theorem 4.22, p. 98. Vadhan bounds concentration for walks using spectral expansion. The exact finite-horizon second moment for a single real eigenprofile is derived here. -/

open MathlibExt.Probability.EigenprofileWalkSamplingRisk Finset
namespace EigenprofileWalkSamplingRiskTest
-- A deterministic two-state flip has eigenvalue -1 on the centered sign score. Two
-- successive observations cancel, whereas three have squared sum one from either state.
private def P (i j : Bool) : ℝ := if i=j then 0 else 1
private def f (i : Bool) : ℝ := if i then 1 else -1
example : moments P f 2 false = (0,0) ∧ moments P f 3 true = (1,1) := by
  norm_num [moments,P,f,Fintype.sum_bool]
end EigenprofileWalkSamplingRiskTest
