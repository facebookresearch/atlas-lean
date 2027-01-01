/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NestedSeedEventCoupling
import Mathlib.Tactic

/-! # Extremal shared seeds for binary responses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §3.5.4, Proposition 3.28, pp. 68–69. Vadhan treats independent pairs to bound fluctuations. This extremal dependence construction instead preserves only the one-coordinate marginals. -/

open MathlibExt.Probability.NestedSeedEventCoupling Finset
namespace NestedSeedEventCouplingTest
-- Two coordinates respond on two of four seeds each. Opposite active sets have constant
-- total one; nested sets give total two on half the seeds and zero on the other half.
private def S : Finset (Fin 4) := {0,1}
private def T : Finset (Fin 4) := {2,3}
example : #(S ∩ T) = 0 ∧ #(Finset.prefixIdx 4 S.card ∩ Finset.prefixIdx 4 T.card) = 2 := by decide +kernel
example : (∑ r : Fin 4, (response (fun _ : Bool ↦ 1) (fun i ↦ if i then S else T) r)^2) = 4 ∧
    (∑ r : Fin 4, (response (fun _ : Bool ↦ 1) (fun _ ↦ S) r)^2) = 8 := by
  simp only [response,Fintype.sum_bool,Fin.sum_univ_four]
  norm_num [S,T]
end NestedSeedEventCouplingTest
