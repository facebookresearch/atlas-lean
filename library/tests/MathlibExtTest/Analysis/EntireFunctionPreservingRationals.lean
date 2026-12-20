/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.EntireFunctionPreservingRationals
import Mathlib.NumberTheory.Real.Irrational

/-! # Testing both directions of rationality preservation on explicit real inputs -/

open MathlibExt.Analysis.EntireFunctionPreservingRationalsErdosProblem226Wanted

example : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 ∈ Set.range ((↑) : ℚ → ℂ) ∧
    f (Real.sqrt 2 : ℝ) ∉ Set.range ((↑) : ℚ → ℂ) := by
  obtain ⟨f, hf, _, h⟩ := nonlinearEntireRationalIff_holds
  refine ⟨f, hf, ?_, fun hs => irrational_sqrt_two ((h _).mpr hs)⟩
  simpa using (h 0).mp ⟨0, by simp⟩
