/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.LevyCharacterization

/-! # Tests for Lévy's characterisation of Brownian motion -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.LevyCharacterizationWanted
open scoped NNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M : ℝ≥0 → Ω → ℝ}
  (hM : Martingale M F P) (hcont : ∀ ω, Continuous fun t ↦ M t ω)
  (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hM2 : Martingale (fun t ω ↦ M t ω ^ 2 - t) F P)

example : HasLaw (M 1) (gaussianReal 0 1) P :=
  (Martingale.isBrownianReal_of_martingale_sq_sub hM hcont h0 hM2).1.hasLaw_eval 1

example {A : Set Ω} (hA : MeasurableSet[F 1] A) :
    P ({ω | 0 < M 2 ω - M 1 ω} ∩ A) = P {ω | 0 < M 2 ω - M 1 ω} * P A := by
  have hi := (Martingale.isBrownianReal_of_martingale_sq_sub hM hcont h0 hM2).2 1 2 (by norm_num)
  apply IndepSet.measure_inter_eq_mul
  apply (indep_iff_forall_indepSet P).mp hi _ _ ?_ hA
  exact ⟨Set.Ioi 0, measurableSet_Ioi, rfl⟩
