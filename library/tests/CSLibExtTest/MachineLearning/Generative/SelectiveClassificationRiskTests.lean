/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Generative.SelectiveClassificationRisk

open Cslib.MachineLearning.BayesClassifier MeasureTheory
open scoped NNReal

local notation "law" => Measure.dirac (false, (0 : Fin 2))

private def predict (y : Fin 2) : {h : Bool → Fin 2 // Measurable h} :=
  ⟨fun _ => y, measurable_const⟩

private def reject (b : Bool) : {r : Bool → Bool // Measurable r} :=
  ⟨fun _ => b, measurable_const⟩

-- An accepted correct prediction has no cost.
example (c : {c : ℝ≥0 // c < 1}) :
    selectiveClassificationRisk law (predict 0) (reject false) c = 0 := by
  simp [selectiveClassificationRisk, selectiveErrorProbability, selectiveRejectionProbability,
    predict, reject, ProbabilityMeasure.coeFn_def, Measure.dirac_apply, Set.indicator,
    zeroOneLoss_apply]

-- Accepting a wrong prediction costs `1 - c`.
example (c : {c : ℝ≥0 // c < 1}) :
    selectiveClassificationRisk law (predict 1) (reject false) c = 1 - c.val := by
  simp [selectiveClassificationRisk, selectiveErrorProbability, selectiveRejectionProbability,
    predict, reject, ProbabilityMeasure.coeFn_def, zeroOneLoss_apply]

-- The same prediction, when rejected, incurs only the rejection cost.
example (c : {c : ℝ≥0 // c < 1}) :
    selectiveClassificationRisk law (predict 1) (reject true) c = c.val := by
  simp [selectiveClassificationRisk, selectiveErrorProbability, selectiveRejectionProbability,
    predict, reject]
