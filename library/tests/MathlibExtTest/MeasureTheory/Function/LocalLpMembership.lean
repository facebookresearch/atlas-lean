/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.LocalLpMembership
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.MeasureTheory.Function.LocalLpMembership

-- A nonzero constant is locally in `L^p` on `ℝⁿ`: each bounded set has a finite integral.
example {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp : p ≠ ∞) :
    MemLpLoc (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) p univ volume := by
  refine ((memLpLoc_univ_tfae hn hp₁ hp aestronglyMeasurable_const).out 1 3).2 fun A hA _ => ?_
  simpa using hA.measure_lt_top

-- The set matters: `x⁻¹` is locally integrable on `(0, ∞)` but not on `ℝ`.
example : MemLpLoc (fun x : ℝ => x⁻¹) 1 (Ioi 0) volume := fun _ hK hKc =>
  memLp_one_iff_integrable.2 <| ContinuousOn.integrableOn_compact hKc <|
    continuousOn_inv₀.mono fun _ hx => (hK hx).ne'

example : ¬ MemLpLoc (fun x : ℝ => x⁻¹) 1 univ volume := fun h => by
  have h01 : IntegrableOn (fun x : ℝ => x⁻¹) (Icc 0 1) volume :=
    memLp_one_iff_integrable.1 (h _ (subset_univ _) isCompact_Icc)
  have := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h01
  simp [intervalIntegrable_inv_iff] at this
