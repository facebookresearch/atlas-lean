/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannContractive

/-!
# L¹ control on a three-dimensional ball

Check that the variational solver and its mass bound apply together on the unit ball.
-/

open Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

local notation "Ω" => ball (0 : E 3) 1

example (f : ScalarL2 Ω) :
    ∃ (u : ScalarL2 Ω) (g : Grad Ω), HasGradient u g ∧ mass u ≤ mass f ∧
      ‖u‖ ^ 2 + ‖g‖ ^ 2 = ⟪f, u⟫ := by
  obtain ⟨u, g, hu, h⟩ := exists_resolvent Ω one_pos f
  refine ⟨u, g, hu, mass_le isSmoothBoundedDomain_ball one_pos hu h, ?_⟩
  simpa only [real_inner_self_eq_norm_sq, one_mul] using h u g hu
