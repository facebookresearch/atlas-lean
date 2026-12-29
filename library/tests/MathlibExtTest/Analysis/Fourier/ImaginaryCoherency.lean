/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.ImaginaryCoherency
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Imaginary coherency at a quarter turn

The upper off-diagonal coefficient at lag `-1` contributes `3i`; its transpose at lag `1`
contributes `-3i`. The diagonal entries `4` and `9` give a divisor of `6`. Replacing `4` by
`0` or `-4` tests the totalized definition on lag matrices outside the positive-power domain,
without making the numerator zero.
-/

open MathlibExt.Analysis.Fourier.CrossSpectralDensity
open Complex (I)

example :
    let Γ : ℝ → ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun a h =>
      if h = 0 then !![a, 0; 0, 9] else if h = -1 then !![0, 3; 0, 0] else
        if h = 1 then !![0, 0; 3, 0] else 0
    imaginaryCoherency (Γ 4) 0 1 (Real.pi / 2) = 1 / 2 ∧
      imaginaryCoherency (Γ 4) 1 0 (Real.pi / 2) = -(1 / 2) ∧
      imaginaryCoherency (Γ 4) 0 0 (Real.pi / 2) = 0 ∧
      imaginaryCoherency (Γ 0) 0 1 (Real.pi / 2) = 0 ∧
      imaginaryCoherency (Γ (-4)) 0 1 (Real.pi / 2) = 0 := by
  intro Γ
  have hneg : Complex.exp (-(Real.pi / 2 * I)) = -I := by
    rw [← neg_mul, ← neg_div, Complex.exp_neg_pi_div_two_mul_I]
  have hS (a : ℝ) : crossSpectralDensityMatrix (Γ a) (Real.pi / 2) =
      !![(a : ℂ), 3 * I; -(3 * I), 9] := by
    unfold crossSpectralDensityMatrix
    rw [tsum_eq_sum (s := {-1, 0, 1})]
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [Γ, mul_comm I, hneg]
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
      simp [Γ, hh.1, hh.2.1, hh.2.2]
  have hHerm : (crossSpectralDensityMatrix (Γ 4) (Real.pi / 2)).IsHermitian := by
    rw [hS]
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Complex.star_def]
  rw [imaginaryCoherency_swap hHerm 0 1, imaginaryCoherency_self hHerm 0]
  norm_num [imaginaryCoherency_eq, hS, Complex.mul_im]
