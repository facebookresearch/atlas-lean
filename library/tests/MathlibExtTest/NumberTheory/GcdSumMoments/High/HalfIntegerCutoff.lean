/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.HalfIntegerCutoff

open MetaMathlibExt Real
open Complex (I)

example {T : ℝ} (ht : (3 / 2 : ℝ) ^ 4 ≤ T) :
    ‖1 / (2 * (π : ℂ)) * (∫ t in -T..T, (↑(3 / 2 : ℝ) : ℂ) ^ ((↑(2 : ℝ) : ℂ) + t * I) *
        LSeries (fun _ => 1) (↑(2 : ℝ) + t * I) / (↑(2 : ℝ) + t * I)) -
      ∑ _n ∈ Finset.Icc 1 (1 : ℕ), (1 : ℂ)‖ ≤ 4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 :=
  norm_perron_sub_sum_le (k := 0) (by simp) (by norm_num) (by norm_num) (by norm_num) ht
