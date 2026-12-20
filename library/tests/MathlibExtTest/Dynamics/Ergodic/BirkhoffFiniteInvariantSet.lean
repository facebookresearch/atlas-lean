/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.BirkhoffFiniteInvariantSet

open MeasureTheory StatMech.BirkhoffAE MathlibExt.Dynamics.Ergodic
open scoped ENNReal

namespace MathlibExtTest.Dynamics.Ergodic.BirkhoffFiniteInvariantSet

/-! ### A measure that is not σ-finite -/

-- The counting measure on `ℝ` is not σ-finite. The identity map preserves it, the indicator of
-- `{0}` is integrable, and `{0}` is an invariant set of measure one, so the Birkhoff limit of the
-- indicator has integral one over `{0}`.
example : ∫ x in ({0} : Set ℝ), birkhoffLimit id (Set.indicator {0} 1) x ∂Measure.count = 1 := by
  have hf : Integrable (Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) Measure.count :=
    (integrable_indicator_iff (measurableSet_singleton 0)).2 (integrableOn_const (by simp))
  have h := (tendsto_and_setIntegral_birkhoffLimit_of_measure_ne_top (T := id)
    (MeasurePreserving.id Measure.count) hf (measurableSet_singleton 0) (fun _ => Iff.rfl)
    (by simp)).2.2
  rw [← h, integral_singleton]
  simp [Measure.real]

/-! ### Finite measures -/

-- For a finite measure the whole space is an invariant set of finite measure, so the theorem
-- recovers the equality of the integrals of `f` and of its Birkhoff limit over the whole space.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {T : X → X}
    {f : X → ℝ} (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x, birkhoffLimit T f x ∂μ := by
  have h := (tendsto_and_setIntegral_birkhoffLimit_of_measure_ne_top hT hf MeasurableSet.univ
    (fun _ => by simp) (measure_ne_top μ _)).2.2
  simpa only [Measure.restrict_univ] using h

-- On an invariant set of finite measure, the Birkhoff averages converge almost everywhere.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) {T : X → X} {f : X → ℝ}
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) {E : Set X} (hEm : MeasurableSet E)
    (hE : T ⁻¹' E = E) (hμE : μ E ≠ ∞) :
    ∀ᵐ x ∂μ.restrict E, Filter.Tendsto (fun n => birkhoffAverage ℝ T f n x) Filter.atTop
      (nhds (birkhoffLimit T f x)) :=
  (ae_restrict_iff' hEm).2 (tendsto_and_setIntegral_birkhoffLimit_of_measure_ne_top hT hf hEm
    (isInvariantSet_iff_preimage_eq.2 hE) hμE).1

end MathlibExtTest.Dynamics.Ergodic.BirkhoffFiniteInvariantSet
