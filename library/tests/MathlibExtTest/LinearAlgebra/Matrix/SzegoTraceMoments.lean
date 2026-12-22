/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SzegoTraceMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A sine symbol and the boundary effect in its second trace moment -/

open Matrix Complex Filter Finset Real
open scoped Topology

namespace SzegoMomentTest

private noncomputable abbrev a : ℤ →₀ ℂ := Finsupp.single 1 (-I) + Finsupp.single (-1) I

private lemma coeff (d : ℤ) : a d = (if 1 = d then -I else 0) + (if -1 = d then I else 0) := by
  by_cases h : (1 : ℤ) = d <;> simp [a, Finsupp.single_apply, h]

private lemma sym (θ : ℝ) : (∑ d ∈ a.support, a d * fourier d (θ : AddCircle (2 * π))) =
    ↑(2 * Real.sin θ) := by
  have supp : a.support = {1, -1} := by
    rw [Finsupp.support_add_eq
      ((Finsupp.support_single_disjoint (neg_ne_zero.mpr I_ne_zero) I_ne_zero).2 (by norm_num))]
    simp [I_ne_zero]
  rw [supp, sum_insert (by decide : (1 : ℤ) ∉ {-1}), sum_singleton, coeff, coeff]
  simp only [fourier_coe_apply]; norm_num
  have hn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have p : 2 * (π : ℂ) * I * θ / (2 * (π : ℂ)) = θ * I := by field_simp
  have m : -(2 * (π : ℂ) * I * θ) / (2 * (π : ℂ)) = -(θ : ℂ) * I := by field_simp
  rw [p, m, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring_nf; norm_num


example : (bandToeplitz a 3 ^ 2).trace = 4 ∧
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * (bandToeplitz a n ^ 2).trace) atTop (𝓝 2) := by
  constructor
  · norm_num [Matrix.trace, pow_two, Matrix.mul_apply, Fin.sum_univ_three, bandToeplitz, coeff,
      RCLike.star_def, Complex.I_mul_I]
  · have h := tendsto_normalized_trace_bandToeplitz_pow a 2
    simp_rw [sym] at h
    have mean : (2 * π)⁻¹ • (∫ θ in (0 : ℝ)..2 * π, (↑(2 * Real.sin θ) : ℂ) ^ 2) = (2 : ℂ) := by
      simp_rw [← Complex.ofReal_pow, mul_pow, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_const_mul, integral_sin_sq]
      simp [Complex.real_smul]; field_simp
    rwa [mean] at h

end SzegoMomentTest
