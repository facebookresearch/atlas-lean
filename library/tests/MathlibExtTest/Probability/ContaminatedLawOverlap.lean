/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ContaminatedLawOverlap
import Mathlib.Tactic

/-! # Exact separation of contaminated laws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan introduces statistical distance and its half-norm identity. The optimization with two retained subprobability floors and its explicit optimizers are derived here. -/

open MathlibExt.Probability.ContaminatedLawOverlap Finset
namespace ContaminatedLawOverlapTest
-- Opposite point masses whose retained fractions are 3/4 and 2/3 have minimum distance
-- 5/12. Reducing the second retained fraction to 1/4 allows exactly one common completion.
private noncomputable def p (i : Bool) : ℝ := if i then 0 else 3/4
private noncomputable def q (i : Bool) : ℝ := if i then 2/3 else 0
example : ¬∃ x, Completes p x ∧ Completes q x := by
  rintro ⟨x,a,b⟩; have h := a.1 false; have k := b.1 true; have e := a.2
  norm_num [p,q,Fintype.sum_bool] at h k e; linarith
example : excess (fun i : Bool ↦ if i then 1/4 else 3/4)
    (fun i : Bool ↦ if i then 2/3 else 1/3) = 5/12 := by
  norm_num [excess, MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv, Fintype.sum_bool]
end ContaminatedLawOverlapTest
