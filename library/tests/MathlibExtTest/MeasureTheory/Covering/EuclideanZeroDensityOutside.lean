/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Covering.EuclideanZeroDensityOutside

open MeasureTheory Filter Topology Metric
open MathlibExt.MeasureTheory.EuclideanZeroDensityOutside

-- The statement with its public signature.
example {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∉ A →
      Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0) :=
  ae_tendsto_volume_inter_ball_div_eq_zero hn hA

-- A Borel set is Lebesgue measurable, so the statement applies to it.
example {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∉ A →
      Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0) :=
  ae_tendsto_volume_inter_ball_div_eq_zero hn hA.nullMeasurableSet

-- In the plane, almost every point outside the closed unit disc has density zero in it.
example : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ closedBall 0 1 →
    Tendsto (fun r : ℝ => volume (closedBall 0 1 ∩ ball x r) / volume (ball x r)) (𝓝[>] 0)
      (𝓝 0) :=
  ae_tendsto_volume_inter_ball_div_eq_zero (by norm_num) measurableSet_closedBall.nullMeasurableSet
