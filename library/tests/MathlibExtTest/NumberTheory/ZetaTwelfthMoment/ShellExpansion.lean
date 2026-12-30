/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.ShellExpansion

open MetaMathlibExt.ZetaTwelfthMoment

-- The last shell can end exactly at the upper index cutoff.
example (t : ℝ) :
    (∑ h ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2, pair (1 / 32) 2 t (n + h) n) =
      shellSum window (1 / 32) 1 2 t := by
  have h := pairs_eq_shells (T := 1 / 32) (G := 2) (K := 1) (by norm_num) le_rfl
    (by norm_num [scale]) t
  norm_num [scale] at h
  exact h
