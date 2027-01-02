/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Shell

open MetaMathlibExt.ZetaTwelfthMoment
open scoped SchwartzMap

example (A : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (G d t : ℝ) :
    shell A hX G d t X = 0 ∧ shell A hX G d t (4 * X) = 0 :=
  ⟨piece_zero A hX G d t (Or.inl le_rfl), piece_zero A hX G d t (Or.inr le_rfl)⟩

example : logRatio 1 1 = Real.log 2 := by
  rw [logRatio_eq zero_lt_one zero_lt_one]
  norm_num
