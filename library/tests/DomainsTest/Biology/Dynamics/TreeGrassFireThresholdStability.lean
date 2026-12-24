/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.TreeGrassFireThresholdStability
import Mathlib.Tactic.NormNum

/-! Tests for the tree–grass fire model: the forest and grassland biomasses of a concrete parameter
set, and, from the theorem, an unstable desert and a locally asymptotically stable forest there. -/

namespace DomainsTest.Biology.Dynamics.TreeGrassFireThresholdStability

open WantedExt.Biology.TreeGrassFireThresholdStabilityWanted

/-- Unit rainfall, growth rates, half-saturation constants and capacities, mortality `1/4`,
competition `η_TG = 2`, no fire. -/
noncomputable def example₁ : Params where
  rainfall := 1
  growthMax := fun _ => 1
  halfSaturation := fun _ => 1
  capacity := fun _ => 1
  mortality := fun _ => 1 / 4
  interaction := 2
  grassFireLoss := 0
  treeFireMin := 0
  treeFireMax := 0
  fireScale := 1
  sensitivityDecay := 1
  fireFrequency := 0

theorem example₁_isPhysical : example₁.IsPhysical := by
  norm_num [Params.IsPhysical, example₁]

/-- Both growth rates are `1/2`, so `R¹_W = R²_W = 2` and `T* = G* = 1/2`. -/
example : Tstar example₁ = 1 / 2 ∧ Gstar example₁ = 1 / 2 := by
  norm_num [Tstar, Gstar, R1, R2, growth, example₁]

/-- The forest exists, so the desert is unstable. -/
example : IsUnstable example₁ desert :=
  (threshold_stability example₁ example₁_isPhysical).2.2.2.2.1
    (Or.inl (by norm_num [R1, growth, example₁]))

/-- Under competition `η_TG = 2`, `R_F = (1/2) / (2 · 1/2 + 1/4) = 2/5 < 1`, so the forest is
locally asymptotically stable. -/
example : IsLocallyAsymptoticallyStable example₁ (forest example₁) :=
  ((threshold_stability example₁ example₁_isPhysical).2.2.2.2.2.2.1
    (by norm_num [R1, growth, example₁]) (by norm_num [example₁])).1
    (by norm_num [RF, Tstar, R1, growth, example₁])

end DomainsTest.Biology.Dynamics.TreeGrassFireThresholdStability
