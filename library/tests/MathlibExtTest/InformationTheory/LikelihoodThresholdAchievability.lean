/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LikelihoodThresholdAchievability

open MeasureTheory InformationTheory Real

-- Threshold zero excludes ties and bounds type-II acceptance by type-I acceptance.
example {A : Type*} [MeasurableSpace A] (μ : Measure A) (p q : A → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ) (mp : Measurable p) (mq : Measurable q)
    (h : ∀ x, 0 ≤ p x) (hn : ∫ x, p x ∂μ = 1) :
    (∫ x in {x | q x < p x}, q x ∂μ) ≤ ∫ x in {x | q x < p x}, p x ∂μ := by
  simpa only [exp_zero, neg_zero, one_mul] using
    (likelihood_threshold_achievability μ p q hp hq mp mq h hn 0).2.1
