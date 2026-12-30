/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FrozenMapTwoStepDrift
import Mathlib.Tactic

/-! # Two-step drift from a frozen random successor table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition rows, pp. 35–36; §3.5.2, finite random mappings, p. 64. Vadhan uses fresh walk steps and also views a random function as a joint table. The two-step correction here compares reusing that table with fresh independent choices under arbitrary row-specific laws. -/

open MathlibExt.Probability.FrozenMapTwoStepDrift Finset
namespace FrozenMapTwoStepDriftTest
-- Fresh independent fair rows give a uniform second endpoint. With one frozen table,
-- an initial self-loop repeats for certain, raising the return probability to 3/4.
example : frozen (fun _ _ : Bool ↦ (1/2:ℝ)) false false=3/4 := by
  have h := (discrepancy (fun _ _ : Bool ↦ (1/2:ℝ)) (by intros; norm_num)
    (by intro i; norm_num [Fintype.sum_bool]) false).1 false
  norm_num [Fintype.sum_bool] at h; exact h
end FrozenMapTwoStepDriftTest
