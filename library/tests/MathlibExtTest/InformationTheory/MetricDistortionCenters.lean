/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MetricDistortionCenters

open InformationTheory MeasureTheory Real

-- Squared distance on the real line uses constant two, even with an unbounded reconstruction.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S Y : Ω → ℝ) (hy : AEStronglyMeasurable Y μ)
    (a : Integrable (fun ω => dist (S ω) 0 ^ (2 : ℝ)) μ)
    (b : Integrable (fun ω => dist (S ω) (Y ω) ^ (2 : ℝ)) μ) :=
  (metric_distortion_centers μ S Y 0 (by norm_num : (1 : ℝ) ≤ 2) hy a b).2.2
