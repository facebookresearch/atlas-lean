/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Function.ContinuousL2Incomplete
import MathlibExt.Analysis.FunctionalAnalysis.ClosedL2SubspaceOfContinuousFiniteDim
import Mathlib.Analysis.Complex.Basic

open MeasureTheory

-- As a subspace of `L²`, the real continuous functions do not form a complete space.
example : ¬ CompleteSpace
    (LinearMap.range (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure unitInterval) ℝ :
      C(unitInterval, ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure unitInterval))) := by
  intro h
  apply (ContinuousL2Incomplete.injective_and_not_isComplete ℝ).2
  rw [← completeSpace_coe_iff_isComplete]
  exact h

-- Two continuous functions with the same `L²` class are equal.
example (f g : C(unitInterval, ℝ))
    (h : ContinuousMap.toLp (E := ℝ) 2 (volume : Measure unitInterval) ℝ f =
      ContinuousMap.toLp (E := ℝ) 2 (volume : Measure unitInterval) ℝ g) : f = g :=
  (ContinuousL2Incomplete.injective_and_not_isComplete ℝ).1 h

-- The same holds for complex-valued continuous functions.
example : ¬ CompleteSpace
    (LinearMap.range (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure unitInterval) ℂ :
      C(unitInterval, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure unitInterval))) := by
  intro h
  apply (ContinuousL2Incomplete.injective_and_not_isComplete ℂ).2
  rw [← completeSpace_coe_iff_isComplete]
  exact h

-- Lebesgue measure on `[0, 1]` charges nonempty relatively open sets.
open MathlibExt.Analysis.FunctionalAnalysis.ClosedL2SubspaceOfContinuousFiniteDimWanted in
example : (volume : Measure (Set.Icc (0 : ℝ) 1)).IsOpenPosMeasure :=
  isOpenPosMeasure_volume_Icc
