/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AffineRestrictionSampling
import Mathlib.Algebra.Field.ZMod

/-! # Affine sampling with and without an anchor over the binary field -/

namespace MathlibExtTest.InformationTheory.AffineRestrictionSampling

open MathlibExt.InformationTheory.AffineRestrictionSampling
open Matrix PMF
open scoped ENNReal

private abbrev V := Fin 1 → ZMod 2
private abbrev W := Fin 2 → ZMod 2
private abbrev M := Matrix (Fin 1) (Fin 2) (ZMod 2)

-- With random translation even evaluation at the origin is uniform.
example : (uniformFintype (M × V)).map (fun p ↦ p.1 *ᵥ (0 : W) + p.2) = uniformFintype V :=
  map_uniform_affine 0

-- At the anchored origin the law is a point mass, not the uniform binary law.
example (x : V) : (uniformFintype M).map (fun A ↦ A *ᵥ (0 : W) + x) = pure x := by
  simp [Function.const_def]

-- From two dimensions into one no matrix is injective, yet a nonzero argument samples both
-- target words uniformly. Compare the output coordinate to the identically zero function.
example (x : V) : (uniformFintype M).toOuterMeasure {A | (A *ᵥ (![1, 0] : W) + x) 0 ≠ 0} =
    1 / (2 : ℝ≥0∞) := by
  have hz : (![1, 0] : W) ≠ 0 := by decide
  have hd : hammingDist (fun y : V ↦ y 0) (fun _ ↦ (0 : ZMod 2)) = 1 := by decide
  simpa [hd, V, ZMod.card] using
    (anchored_sampling hz x).2 (fun y : V ↦ y 0) (fun _ ↦ (0 : ZMod 2))

end MathlibExtTest.InformationTheory.AffineRestrictionSampling
