/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.PhaseBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open MetaMathlibExt

private noncomputable def f (x : ℝ) := 1 / 64 * x ^ 2 - 1 / 4 * x

-- Test the change of regime at F = M and the largest admissible frequency M².
private lemma testBounds (F : ℝ) (h : F ∈ Set.Icc (2 : ℝ) 4) :
    if F ≤ 2 then
      ‖∑ n ∈ Finset.Ico 2 4, Complex.exp (2 * Real.pi * Complex.I * (f (n : ℕ) : ℂ))‖ * F ≤
        2050 * 2
    else
      ‖∑ n ∈ Finset.Ico 2 4, Complex.exp (2 * Real.pi * Complex.I * (f (n : ℕ) : ℂ))‖ ≤
        400 * Real.sqrt F := by
  have he : deriv f = fun x => 1 / 32 * x - 1 / 4 := by
    ext x
    unfold f
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_mul_id,
      deriv_const_mul_field, deriv_pow_field]
    norm_num
    ring
  obtain ⟨hl, hu⟩ := h
  have ht := norm_sum_phase_two_ranges (M := 2) (B := 4) (by decide) (by decide)
    (by linarith : 0 < F) (by norm_num; linarith) (f := f) (by unfold f; fun_prop)
    (by
      intro x hx
      rw [he]
      norm_num [deriv_sub_const, deriv_const_mul_id] at hx ⊢
      constructor
      · linarith
      constructor <;> linarith)
  push_cast at ht
  exact ht

example := testBounds 2 (by norm_num)
example := testBounds 4 (by norm_num)
