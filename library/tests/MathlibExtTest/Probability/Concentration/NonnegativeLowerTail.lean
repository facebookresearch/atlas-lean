/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.NonnegativeLowerTail
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Lower tail of a sum of nonnegative independent variables: checks -/

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.NonnegativeLowerTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

-- One variable: a family indexed by `Unit` is independent under a probability measure, so a
-- nonnegative variable with a finite second moment falls `t` below its mean with probability at
-- most `exp (-t ^ 2 / (2 E[X ^ 2]))`.
example [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X) (hX2 : MemLp X 2 μ) {t : ℝ}
    (ht : 0 ≤ t) (hV : 0 < μ[fun ω ↦ X ω ^ 2]) :
    μ.real {ω | X ω ≤ μ[X] - t} ≤ exp (-t ^ 2 / (2 * μ[fun ω ↦ X ω ^ 2])) := by
  have h := (measureReal_sum_le_sub_le_of_nonneg (X := fun (_ : Unit) ↦ X)
    (iIndepFun.of_subsingleton) (fun _ ↦ hX0) (fun _ ↦ hX2) ht).1 (by simpa using hV)
  simpa using h

-- The degenerate case: a variable with zero second moment never falls below its mean by `t > 0`.
example [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X) (hX2 : MemLp X 2 μ) {t : ℝ}
    (ht : 0 < t) (hV : μ[fun ω ↦ X ω ^ 2] = 0) :
    μ.real {ω | X ω ≤ μ[X] - t} = 0 := by
  have h := (measureReal_sum_le_sub_le_of_nonneg (X := fun (_ : Unit) ↦ X)
    (iIndepFun.of_subsingleton) (fun _ ↦ hX0) (fun _ ↦ hX2) ht.le).2 (by simpa using hV) ht
  simpa using h

-- Variables with values in `[0, 1]`: `E[X ^ 2] ≤ E[X]`, so the bound holds with the mean `m` in
-- place of `V`, the lower tail of the multiplicative Chernoff bound.
example {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h0 : ∀ i, 0 ≤ᵐ[μ] X i) (h1 : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ 1) (h_sq : ∀ i, MemLp (X i) 2 μ)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < ∑ i, μ[fun ω ↦ X i ω ^ 2]) :
    μ.real {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t} ≤ exp (-t ^ 2 / (2 * ∑ i, μ[X i])) := by
  have := h_indep.isProbabilityMeasure
  have hle : ∑ i, μ[fun ω ↦ X i ω ^ 2] ≤ ∑ i, μ[X i] := by
    refine Finset.sum_le_sum fun i _ ↦ integral_mono_ae (h_sq i).integrable_sq
      ((h_sq i).integrable one_le_two) ?_
    filter_upwards [h0 i, h1 i] with ω hω0 hω1
    have h0' : (0 : ℝ) ≤ X i ω := hω0
    nlinarith
  refine ((measureReal_sum_le_sub_le_of_nonneg h_indep h0 h_sq ht).1 hV).trans ?_
  gcongr exp ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

end MathlibExtTest.Probability.NonnegativeLowerTail
