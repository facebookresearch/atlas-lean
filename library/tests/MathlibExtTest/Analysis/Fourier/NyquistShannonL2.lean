/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.NyquistShannonL2
import Mathlib.Tactic.NormNum

/-! # Regression tests for square-integrable sampling -/

open MeasureTheory Set
open MathlibExt.Analysis.Fourier.NyquistShannonL2

-- A nonzero constant spectrum on the band of width four has four times its value at time zero.
example : bandLimitedSignal 2 (fun _ => (3 : ℂ)) 0 = 12 := by
  norm_num [bandLimitedSignal, intervalIntegral.integral_const, Complex.real_smul]

-- The sample-energy formula is available at equality in the sampling-rate bound.
example : HasSum (fun n : ℤ => ‖bandLimitedSignal (1 / 2) (fun _ => (1 : ℂ)) (n : ℝ)‖ ^ 2)
    1 := by
  have h : MemLp (fun _ : ℝ => (1 : ℂ)) 2 (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) :=
    memLp_const 1
  have hs := hasSum_sq_samples (B := 1 / 2) (T := 1)
    (by norm_num) (by norm_num) (by norm_num) h
  have hmass : (∫ _ in (-(1 / 2 : ℝ))..(1 / 2), ‖(1 : ℂ)‖ ^ 2) = (1 : ℝ) := by
    norm_num [intervalIntegral.integral_const]
  rw [hmass] at hs
  simpa only [one_mul, mul_one] using hs

-- The bundled theorem gives uniform convergence even with strict oversampling.
example : TendstoUniformly
    (fun N : ℕ => fun t : ℝ =>
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sincSampleTerm (1 / 2) (1 / 2) (fun _ => 1) n t)
    (bandLimitedSignal (1 / 2) (fun _ => 1)) Filter.atTop := by
  have h : MemLp (fun _ : ℝ => (1 : ℂ)) 2 (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) :=
    memLp_const 1
  obtain ⟨_, _, _, _, hu, _, _⟩ := nyquistShannon_sampling_l2 (B := 1 / 2) (T := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) h
  exact hu
