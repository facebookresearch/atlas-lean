/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Module.BallCollar

noncomputable section

open Metric

-- The collared unit ball of the plane with the sup norm is its closed ball of radius two,
-- and the outer face of the collar is its boundary.
example : ballCollar (Fin 2 → ℝ) ≃ₜ closedBall (0 : Fin 2 → ℝ) 2 :=
  ballCollarHomeomorph _

example (z : ballCollar (Fin 2 → ℝ)) :
    ‖(ballCollarHomeomorph _ z : Fin 2 → ℝ)‖ = 2 ↔ z.1.2 = 1 :=
  norm_ballCollarHomeomorph_eq_two_iff z
