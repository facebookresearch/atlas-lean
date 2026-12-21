/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PoolAllele

/-! # Checks for pool allele transitions and Gaussian recursions -/

open Domains.Biology.StatisticalGenetics.PoolAllele
open MathlibExt.Biology.CancerGenomics.DetectionPower
open Cslib.MachineLearning.Sequence.KalmanFilter
open Matrix WithLp

-- One carrier and one noncarrier: neither or both may switch without changing the count.
example : (poolTransition 2 (1 / 4) (by constructor <;> norm_num)).prob 1 1 = 5 / 8 := by
  norm_num [poolTransition, Finset.sum_range_succ, binomPmf, Nat.choose]

example : (poolTransition 3 1 (by constructor <;> norm_num)).IsReversible := by
  obtain ⟨_, _, _, _, h⟩ := poolTransition_reversible 3 1 (by constructor <;> norm_num)
  exact h

example : (∑ j ∈ Finset.range 9, ((1 / 2 : ℝ) - j / 8) ^ 2 * binomPmf 8 (1 / 2) j) =
    1 / 32 := by
  have h := (fractionMoments (x := 1 / 2) (by constructor <;> norm_num) (d := 8) (by decide)).2.1
  norm_num at h
  exact h

-- Missing data preserve the stationary prediction regardless of the placeholder value.
example (y : ℕ → ℝ) : poolSmoother 2 (1 / 4) (fun _ => 0) y 1 0 = (1 / 2, 1 / 8) := by
  norm_num [poolSmoother, poolFilter, predict, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead,
    dotProduct]

-- One observation of one at depth two gives gain 1/2. The backward gain is also 1/2.
example : poolSmoother 2 (1 / 4) (fun _ => 2) (fun _ => 1) 0 1 = (5 / 8, 7 / 64) := by
  norm_num [poolSmoother, poolFilter, step, predict, update, gain, Matrix.mul_apply, Matrix.mulVec,
    Matrix.vecMul, Matrix.vecHead, dotProduct, Ring.inverse_eq_inv]
