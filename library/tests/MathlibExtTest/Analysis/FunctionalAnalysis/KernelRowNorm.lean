/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FunctionalAnalysis.KernelRowNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MathlibExt.Analysis.FunctionalAnalysis.KernelOperator KernelRowNorm MeasureTheory Set
open scoped unitInterval BoundedContinuousFunction

-- Lebl II, Exercise 8.1.6, p. 18: the output variable is the second argument of the kernel.
example (k : C(I × I, ℝ)) : ∃ T : KernelSpace →L[ℝ] KernelSpace, ∀ f y,
    T f y = ∫ t in (0 : ℝ)..1, k (projIcc 0 1 zero_le_one t, y) * kernelExtend f t :=
  ⟨kernelOperator ((BoundedContinuousFunction.mkOfCompact k).compContinuous ContinuousMap.prodSwap),
    fun _ _ => rfl⟩

private noncomputable def productKernel : KernelType :=
  .mkOfCompact ⟨fun z : I × I => (z.1 : ℝ) * z.2, by fun_prop⟩

private lemma product_mass (x : I) : (∫ t : I, |productKernel (x, t)|) = (x : ℝ) / 2 := by
  have ht : (∫ t : I, (t : ℝ)) = 1 / 2 := by
    calc (∫ t : I, (t : ℝ)) = ∫ t in Icc (0 : ℝ) 1, t :=
           integral_subtype measurableSet_Icc (fun t : ℝ => t)
         _ = _ := by
           rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
           norm_num
  change (∫ t : I, |(x : ℝ) * t|) = _
  simp_rw [fun t : I => abs_of_nonneg (mul_nonneg x.2.1 t.2.1)]
  rw [integral_const_mul, ht]; ring

-- At x=1 the row test reaches within 1/10 of 1/2, and the maximizing row gives norm 1/2.
example : (∃ f : KernelSpace, ‖f‖ ≤ 1 ∧ 2 / 5 ≤ kernelOperator productKernel f 1) ∧
    ‖kernelOperator productKernel‖ = 1 / 2 := by
  obtain ⟨f, hf, hv⟩ := exists_row_test productKernel (1 : I) (show 0 < (1 / 10 : ℝ) by norm_num)
  rw [product_mass] at hv
  change (1 : ℝ) / 2 - 1 / 10 ≤ kernelOperator productKernel f 1 at hv
  refine ⟨⟨f, hf, by linarith only [hv]⟩, ?_⟩
  obtain ⟨⟨x, hx⟩, hub⟩ := isGreatest_row_mass productKernel
  have h := hub (mem_range_self (1 : I))
  change (∫ t : I, |productKernel (x, t)|) = ‖kernelOperator productKernel‖ at hx
  rw [product_mass] at hx h
  change (1 : ℝ) / 2 ≤ _ at h
  exact le_antisymm (hx.ge.trans (by linarith [x.2.2])) h

-- The kernel changes sign in every row, so constant one cannot realize the operator norm.
example : let k : KernelType := .mkOfCompact ⟨fun z : I × I => 1 - 2 * (z.2 : ℝ), by fun_prop⟩
    ‖kernelOperator k 1‖ ≠ ‖kernelOperator k‖ := by
  intro k he
  obtain ⟨x, s, -, -, h⟩ := (KernelRowNorm.norm_eq_iff k 1 (by simp)).mp he
  have h0 := h 0; have h1 := h 1
  change s * ((1 - 2 * (0 : ℝ)) * 1) = |1 - 2 * (0 : ℝ)| at h0
  change s * ((1 - 2 * (1 : ℝ)) * 1) = |1 - 2 * (1 : ℝ)| at h1
  norm_num at h0 h1; linarith

-- The negative common sign is allowed: constant minus one attains the norm for the product kernel.
example : ‖kernelOperator productKernel (-1)‖ = ‖kernelOperator productKernel‖ := by
  apply (KernelRowNorm.norm_eq_iff _ _ (by simp)).mpr
  obtain ⟨⟨x, hx⟩, -⟩ := isGreatest_row_mass productKernel
  refine ⟨x, -1, by norm_num, hx, fun t => ?_⟩
  change -1 * (((x : ℝ) * t) * -1) = |(x : ℝ) * t|
  rw [abs_of_nonneg (mul_nonneg x.2.1 t.2.1)]; ring
