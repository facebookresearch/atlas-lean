/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AdditiveNoiseDispersion
import Mathlib.Data.ZMod.Basic

-- On the trivial additive alphabet, variance vanishes because positive noise masses agree.
example := (InformationTheory.additive_noise_dispersion (fun _ : ZMod 1 => (1:ℝ))
  (by norm_num) (by simp)).2.2.2.mpr (by simp)

open Real

-- The Bernoulli noise specialization gives the usual BSC dispersion in squared nats.
example {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    let a := log (2 * d)
    let b := log (2 * (1 - d))
    let c := d * a + (1 - d) * b
    d * (a - c) ^ 2 + (1 - d) * (b - c) ^ 2 = d * (1 - d) * log (d / (1 - d)) ^ 2 := by
  intro a b c
  have h : log (d / (1 - d)) = a - b := by
    dsimp [a, b]; rw [log_div hd.ne' (sub_pos.mpr hd').ne', log_mul (by norm_num) hd.ne',
      log_mul (by norm_num) (sub_pos.mpr hd').ne']; ring
  rw [h]; dsimp only [c]; ring
