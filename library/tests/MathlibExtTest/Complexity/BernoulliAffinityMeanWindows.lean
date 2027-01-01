/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BernoulliAffinityMeanWindows
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (π/2)) (hv : v ∈ Set.Icc (0:ℝ) (π/2)) :
    let p := sin u^2; let q := sin v^2
    sqrt (p*q)+sqrt ((1-p)*(1-q))=cos (u-v) := by
  intro p q
  have su : 0≤sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith only [hu.2,pi_pos])
  have sv : 0≤sin v := sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith only [hv.2,pi_pos])
  have cu := cos_nonneg_of_mem_Icc (show u∈Set.Icc (-(π/2)) (π/2) by exact ⟨by linarith [hu.1,pi_pos],hu.2⟩)
  have cv := cos_nonneg_of_mem_Icc (show v∈Set.Icc (-(π/2)) (π/2) by exact ⟨by linarith [hv.1,pi_pos],hv.2⟩)
  dsimp only [p,q]; rw [show 1-sin u^2=cos u^2 by linarith only [sin_sq_add_cos_sq u],
    show 1-sin v^2=cos v^2 by linarith only [sin_sq_add_cos_sq v],←mul_pow,←mul_pow,
    sqrt_sq (mul_nonneg su sv),sqrt_sq (mul_nonneg cu cv),cos_sub,add_comm]
