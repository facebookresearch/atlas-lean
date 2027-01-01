/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.NMRWaveletPrior
import Mathlib.Tactic.NormNum

/-! Tests of the coupled wavelet and threshold prior. -/

open MeasureTheory Domains.Biology.Biochemistry.NMRSpectrum

private noncomputable def params : Hyperparameters 1 where
  a := 1
  b := 1
  c _ := 1 / 4
  d _ := 1
  r := 1
  h := -1
  ha := one_pos
  hb := one_pos
  hc _ := by norm_num
  hd _ := one_pos
  hr := one_pos
  hh := neg_one_lt_zero

/-- A local shape below `1/2` gives a negative power in the displayed density. Even for
rectangular, rank-deficient synthesis the prior is proper. -/
example : IsProbabilityMeasure (waveletPrior params (0 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) :=
  (waveletPrior_proper _ _).2.2.2

/-- With identity synthesis, the latent signal `-2` is below the threshold `-1`. -/
example : priorKernel params (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    ((1, 1), fun _ => -2, fun _ => -1) = 0 := by
  rw [priorKernel, Set.indicator_of_notMem]
  rintro ⟨_, h⟩
  have : (-1 : ℝ) ≤ -2 := (h 0).1
  norm_num at this
