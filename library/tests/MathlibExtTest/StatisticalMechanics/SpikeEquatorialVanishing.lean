/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.StatisticalMechanics.SpikeEquatorialVanishing
import Mathlib.Tactic.NormNum

/-!
# Tests for equatorial vanishing
-/

open WantedExt.StatisticalMechanics.SphericalSpike

-- At the minimum degree, take a non-unit direction tangent to the circle at the first basis vector.
example :
    let E := EuclideanSpace ℝ (Fin 2)
    let σ : E := EuclideanSpace.single 0 1
    let u : E := EuclideanSpace.single 1 2
    let T : Submodule ℝ E := (ℝ ∙ σ)ᗮ
    let Q := T.orthogonalProjectionOnto
    let s := fun x : E => (5 : ℝ) * inner ℝ x u ^ 3
    let G := fun x : E => s ((1 / ‖x‖) • x)
    inner ℝ u u = 4 ∧ s σ = 0 ∧ Q (gradient G σ) = 0 ∧
      Q.comp ((fderiv ℝ (gradient G) σ).comp T.subtypeL) = 0 := by
  intro E σ u T Q s G
  have h := rankOneSpike_equatorial_vanishing 2 3 (by decide) 5 (by norm_num) u σ
    (by simp [σ]) (by norm_num [σ, u, EuclideanSpace.inner_single_left, PiLp.single_apply])
  refine ⟨?_, h.1, h.2.1.2, h.2.2.2⟩
  dsimp only [u]
  rw [EuclideanSpace.inner_single_left]
  norm_num [PiLp.single_apply]

-- The unit sphere in one-dimensional space has a zero tangent space,
-- and zero is an allowed spike direction.
example (σ : EuclideanSpace ℝ (Fin 1)) (hσ : ‖σ‖ = 1) :
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin 1)) := (ℝ ∙ σ)ᗮ
    let G := fun x : EuclideanSpace ℝ (Fin 1) => (2 : ℝ) * inner ℝ ((1 / ‖x‖) • x) 0 ^ 4
    T.orthogonalProjectionOnto (gradient G σ) = 0 ∧
      T.orthogonalProjectionOnto.comp ((fderiv ℝ (gradient G) σ).comp T.subtypeL) = 0 := by
  have h := rankOneSpike_equatorial_vanishing 1 4 (by decide) 2 (by norm_num) 0 σ hσ
    (inner_zero_right _)
  exact ⟨h.2.1.2, h.2.2.2⟩
