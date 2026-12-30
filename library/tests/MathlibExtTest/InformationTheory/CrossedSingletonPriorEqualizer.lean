/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossedSingletonPriorEqualizer
import Mathlib.Tactic

open InformationTheory Set

-- The counters are equally informative at the design center, but their slopes differ.
-- Only fraction 16/25 ensures information at least one throughout [-1/4,1/4].
example (w : ℝ) : let I := fun t : ℝ =>
      w*(2/5)^2/((1/5+(2/5)*t)*(1-(1/5+(2/5)*t)))+
      (1-w)*(3/10)^2/((9/10+(3/10)*t)*(1-(9/10+(3/10)*t)))
    (∀ t∈Icc (-(1/4):ℝ) (1/4),1≤I t) ↔ w=16/25 := by
  intro I
  have h := (crossed_singleton_prior_equalizer (1/5) (9/10) (2/5) (3/10) (-(1/4)) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; rcases ht with ⟨l,h⟩; exact ⟨⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩⟩) (by norm_num)).2.2 w
  convert h using 1 <;> norm_num [I]
