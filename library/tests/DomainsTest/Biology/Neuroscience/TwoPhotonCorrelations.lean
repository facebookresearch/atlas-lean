/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.TwoPhotonCorrelations

/-!
# Tests for the two-photon signal and noise correlations

Concrete checks of the empirical mean and covariance, the correlation normalization and the
signal covariance.
-/

namespace DomainsTest.Biology.Neuroscience.TwoPhotonCorrelations

open Domains.Biology.Neuroscience.TwoPhotonCorrelations

/-- The empirical mean of the two frames `1` and `3` is `2`. -/
example : empiricalMean (fun t : Fin 2 => fun _ : Fin 1 => (2 * (t : ℝ) + 1)) = fun _ => 2 := by
  funext j
  simp [empiricalMean, Fin.sum_univ_two]
  norm_num

/-- A constant sequence has zero empirical covariance. -/
example (c : Fin 2 → ℝ) : empiricalCov (fun _ : Fin 3 => c) (fun _ : Fin 3 => c) = 0 := by
  ext i j
  simp [empiricalCov, empiricalMean]

/-- A zero kernel matrix gives a zero signal covariance. -/
example (s : Fin 4 → (Fin 2 → ℝ)) : signalCov s (0 : Matrix (Fin 2) (Fin 3) ℝ) = 0 := by
  simp [signalCov]

/-- The diagonal entries of a correlation normalization with positive diagonal are `1`. -/
example (C : Matrix (Fin 2) (Fin 2) ℝ) (h : 0 < C 0 0) : correlationOf C 0 0 = 1 := by
  simp [correlationOf, Real.sqrt_mul_self h.le, h.ne']

/-- An off-diagonal entry: `2 / √(1 * 4) = 1`. -/
example : correlationOf !![1, 2; 2, 4] 0 1 = 1 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [correlationOf, h]

end DomainsTest.Biology.Neuroscience.TwoPhotonCorrelations
