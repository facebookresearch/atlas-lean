/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoLinkMultiplicativeWeights
import Mathlib.Tactic.NormNum

/-!
# Tests for multiplicative weights on two equal links

* With the step $4$, the shares from $1/10$ converge to $1/2$.
* With the step $5$, some start with both links used does not converge to $1/2$, and some share in
  $(1/2, 1)$ is sent to its complement and back.
* For every step, the even split stays even.

The examples have no hypothesis.
-/

namespace MathlibExtTest.GameTheory.TwoLinkMultiplicativeWeights

open MathlibExt.GameTheory.TwoLinkMultiplicativeWeights Filter Topology Set

/-- With the step $4$, the shares from $1/10$ converge to $1/2$. -/
example : Tendsto (fun t => (mwuStep 4)^[t] (1 / 10)) atTop (𝓝 (1 / 2)) :=
  (tendsto_iterate_mwuStep_iff (by norm_num)).2 le_rfl _ ⟨by norm_num, by norm_num⟩

/-- With the step $5$, some start with both links used does not converge to $1/2$, and some share in
$(1/2, 1)$ is sent to its complement and back. -/
example : (∃ x₀ ∈ Ioo (0 : ℝ) 1, ¬ Tendsto (fun t => (mwuStep 5)^[t] x₀) atTop (𝓝 (1 / 2))) ∧
    ∃ x ∈ Ioo (1 / 2 : ℝ) 1, mwuStep 5 x = 1 - x ∧ mwuStep 5 (1 - x) = x := by
  refine ⟨?_, exists_period_two (by norm_num)⟩
  by_contra h
  push Not at h
  have := (tendsto_iterate_mwuStep_iff (by norm_num : (0 : ℝ) < 5)).1 h
  norm_num at this

/-- For every step, the even split stays even. -/
example (ε : ℝ) : mwuStep ε (1 / 2) = 1 / 2 :=
  (mwuStep_mem_Ioo ε (x := 1 / 2) ⟨by norm_num, by norm_num⟩).2.2

end MathlibExtTest.GameTheory.TwoLinkMultiplicativeWeights
