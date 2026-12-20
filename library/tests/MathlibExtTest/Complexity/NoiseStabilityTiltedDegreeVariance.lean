/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseStabilityTiltedDegreeVariance
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (f : BoolCube n → ℝ) (hf : f ≠ 0) (t : ℝ) (S T : Finset (Fin n))
    (hs : boolFourierCoeff n f S ≠ 0) (ht : boolFourierCoeff n f T ≠ 0) (ne : S.card ≠ T.card) :
    iteratedDeriv 2 (fun u => log (boolNoiseStab (exp (-u)) f)) t ≠ 0 := by
  intro zero
  obtain ⟨k,h⟩ := (noise_stability_tilted_degree_variance f hf t).2.2.mp zero
  exact ne ((h S hs).trans (h T ht).symm)
