/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousPathCoupling
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # An exactly coupled deterministic continuous path -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

example (x : C(ℝ≥0, ℝ)) : HasContinuousPathLimit (Ω := fun _ => Unit)
    (fun _ => diracProba ()) (fun _ t _ => x t) (diracProba x) := by
  refine ⟨fun _ _ => measurable_const.aemeasurable, fun _ => diracProba ((), x),
    fun _ => ?_, fun T ε hε => ?_⟩
  · constructor
    · apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_dirac' measurable_fst ((), x)
    · apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_dirac' measurable_snd ((), x)
  · have hzero : (diracProba ((), x) : Measure (Unit × C(ℝ≥0, ℝ)))
        {z | ∃ t ≤ T, ε < dist (x t) (z.2 t)} = 0 := by
      simp [diracProba, Measure.dirac_apply, Set.indicator_of_notMem, hε.le]
    refine ⟨fun _ => NullMeasurableSet.of_null hzero, ?_⟩
    simp_rw [hzero]
    exact tendsto_const_nhds

-- Uniformly small errors cannot excuse an input with a nonmeasurable fixed-time evaluation.
example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (law : (n : ℕ) → ProbabilityMeasure (Ω n))
    (Y : (n : ℕ) → ℝ≥0 → Ω n → ℝ) (ν : ProbabilityMeasure C(ℝ≥0, ℝ)) (n : ℕ) (t : ℝ≥0)
    (h : ¬ AEMeasurable (Y n t) (law n).toMeasure) : ¬ HasContinuousPathLimit law Y ν :=
  fun hlim => h (hlim.1 n t)
