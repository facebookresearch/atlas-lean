/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoncollisionMarginalFlattening
import Mathlib.Tactic

/-! # Marginals conditioned on avoiding a collision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.2, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, entropy measures, pp. 171–173. Vadhan defines collision probability using two independent samples. The order and partial-mass identities for a surviving sample are proved here. -/

open MathlibExt.Probability.NoncollisionMarginalFlattening
namespace NoncollisionMarginalFlatteningTest
-- With only two labels, rejecting equal pairs makes the marginal fair even at a 3:1 input split.
private noncomputable def p (a : Bool) : ℝ := if a then 3/4 else 1/4
example : kept p true=1/2 ∧ kept p false=1/2 := by norm_num [kept,p,Fintype.sum_bool]
end NoncollisionMarginalFlatteningTest
