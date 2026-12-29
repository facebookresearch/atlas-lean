/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexSigmaMexOverpartitionRAsymptotic

open MetaMathlibExt Filter

-- At threshold four the leading denominator is sixteen, not thirty-two.
example : Asymptotics.IsEquivalent atTop (fun n : ℕ => (sigmaMexOverpartition 4 n : ℝ))
    (fun n => Real.exp (Real.pi * Real.sqrt n) / (16 * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [Nat.cast_ofNat, hs, show (8 : ℝ) * 2 = 16 by norm_num] using
    sigmaMexOverpartition_r_asymptotic 4 (by decide)

-- A nonsquare threshold retains its square root when the equivalence is read as a ratio.
example : Tendsto (fun n : ℕ => (sigmaMexOverpartition 2 n : ℝ) /
    (Real.exp (Real.pi * Real.sqrt n) / (8 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 4))))
    atTop (nhds 1) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one (u := fun n => (sigmaMexOverpartition 2 n : ℝ))
    (v := fun n : ℕ => Real.exp (Real.pi * Real.sqrt n) /
      (8 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 4))) ?_).mp
  · simpa using sigmaMexOverpartition_r_asymptotic 2 (by decide)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
