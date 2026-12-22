/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.IntervalStepFunctions

open Set MeasureTheory
open scoped ENNReal

-- Endpoints need not be open; the support need not be bounded or have positive length.
example (a : ℝ) : (Ici a).indicator (1 : ℝ → ℝ) ∈ Real.intervalStepFunctions :=
  Submodule.subset_span ⟨Ici a, ordConnected_Ici, rfl⟩

example (a : ℝ) : ({a} : Set ℝ).indicator (1 : ℝ → ℝ) ∈ Real.intervalStepFunctions :=
  Submodule.subset_span ⟨{a}, ordConnected_singleton, rfl⟩

-- The zero coefficient really permits an unbounded interval, without any integrability assumption.
example : ∫⁻ x : ℝ, ‖∑ _ : Fin 1, (univ : Set ℝ).indicator (fun _ ↦ (0 : ℝ)) x‖ₑ = 0 := by
  have h := Real.lintegral_abs_step_disjoint (fun _ : Fin 1 ↦ (univ : Set ℝ)) (fun _ ↦ 0)
    (fun _ ↦ ordConnected_univ) (fun _ _ hij ↦ (hij (Subsingleton.elim ..)).elim)
  simpa only [eNorm_zero, zero_mul, Finset.sum_const_zero] using h
