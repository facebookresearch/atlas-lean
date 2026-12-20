/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Continuous.BanachGModule
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Tests for Banach modules and coefficient modules
-/

open TopologicalSpace

namespace BanachGModuleTest

variable {G : Type*} [Group G] [TopologicalSpace G]

-- Acting simultaneously on both variables preserves the pairing.
example (V : CoefficientGModule G) (g : G) (x : V.space) (w : V.predual.space) :
    V.duality (V.ρ g x) (V.predual.ρ g w) = V.duality x w := by
  rw [V.duality_apply]
  have h := ContRepresentation.apply_inv_apply ℝ V.predual.space V.predual.ρ g⁻¹ w
  rw [inv_inv] at h
  rw [h]

-- No separate norm continuity of the dual action is needed for this witness.
private theorem semiSeparable_of_separable (V : CoefficientGModule G) (h : SeparableSpace V.space) :
    V.IsSemiSeparable :=
  ⟨V, h, .id, fun _ _ hxy => hxy, .id, fun _ _ => rfl⟩

private noncomputable def realLine (G : Type*) [Group G] : BanachGModule G where
  space := ℝ
  ρ := ContRepresentation.trivial ℝ G ℝ
  isometry _ := isometry_id

-- Build the coefficient module on the real line, paired by multiplication.
private noncomputable def realCoefficient (G : Type*) [Group G] [TopologicalSpace G] :
    CoefficientGModule G where
  toBanachGModule := realLine G
  predual := realLine G
  separable_predual := inferInstanceAs (SeparableSpace ℝ)
  continuous_predual := (realLine G).isContinuous_iff_continuous_orbit.mpr fun _ =>
    continuous_const
  duality := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  duality_apply _ _ _ := rfl

example : (realCoefficient G).IsSemiSeparable :=
  semiSeparable_of_separable (realCoefficient G) (inferInstanceAs (SeparableSpace ℝ))

end BanachGModuleTest
