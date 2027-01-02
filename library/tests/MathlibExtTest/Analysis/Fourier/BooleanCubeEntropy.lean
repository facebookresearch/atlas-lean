/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.BooleanCubeEntropy

open BooleanCube

variable {n : ℕ}

-- A character puts all the mass on its own index, including the empty character when n = 0.
example (T : Finset (Fin n)) :
    boolSpectralSample (cubeChi n T) (fun x => sq_eq_one_iff.mp (by simp [sq])) = PMF.pure T := by
  ext S
  simp [boolFourierCoeff_cubeChi, PMF.pure_apply, eq_comm, apply_ite ENNReal.ofReal]

-- The zero coefficients of a constant function contribute nothing to the sum.
example : boolFourierEntropy (fun _ : BoolCube n => -1) (fun _ => Or.inr rfl) = 0 := by
  rw [boolFourierEntropy_eq_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases h : S = ∅ <;> simp [boolFourierCoeff_const, h]

-- A flat spectrum has n bits of entropy.
example (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hflat : ∀ S, boolFourierCoeff n f S ^ 2 = 1 / (2 : ℝ) ^ n) :
    boolFourierEntropy f hf = n := by
  have hlog (S) : Real.logb 2 (1 / boolFourierCoeff n f S ^ 2) = n := by
    rw [hflat, one_div_one_div, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [boolFourierEntropy_eq_sum]
  simp_rw [hlog]
  rw [← Finset.sum_mul, sum_boolFourierCoeff_sq_eq_one hf, one_mul]
