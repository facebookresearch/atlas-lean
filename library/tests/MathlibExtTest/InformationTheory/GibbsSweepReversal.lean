/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GibbsSweepReversal

open InformationTheory Finset

-- A correlated positive bit law is stationary but its fixed-order sweep is not reversible.
example := by
  let p := fun x y : Bool => if x = y then (3 : ℝ) / 8 else 1 / 8
  have h := gibbs_sweep_reversal p (by intro x y; dsimp [p]; split <;> norm_num)
    (by norm_num [p])
  have dep : ¬ ∀ x y, p x y = (∑ b,p x b) * (∑ a,p a y) := by
    intro hyp; have z := hyp true true; norm_num [p] at z
  exact h.2.2.2.not.mpr dep
