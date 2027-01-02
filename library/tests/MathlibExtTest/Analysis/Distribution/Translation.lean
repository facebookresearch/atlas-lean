/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
import MathlibExt.Analysis.Distribution.Translation

/-!
# Tests for the translation of a scalar distribution

Translating the point evaluation at `x` by `a` gives the point evaluation at `x + a`, and
translations compose by adding their vectors.
-/

open TopologicalSpace
open scoped Distributions
open MathlibExt.Analysis.Distribution
open MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels (ComplexDistribution)

namespace MathlibExtTest.Analysis.Distribution.Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The point evaluation at `x`.
private noncomputable def dirac (x : E) : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const x

-- Translation by `a` moves the point evaluation at `x` to `x + a`, not to `x - a`.
example (a x : E) : translate a (dirac x) = dirac (x + a) := by
  ext φ
  rfl

-- Translating by `b` and then by `a` is translating by `b + a`.
example (a b : E) (u : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ) :
    translate a (translate b u) = translate (b + a) u := by
  ext φ
  refine congrArg u ?_
  ext x
  simp [add_assoc]

-- On the library's complex distributions on the whole of `ℝ ^ d`, translating by `a` and then by
-- `-a` changes nothing.
example (d : ℕ) (a : EuclideanSpace ℝ (Fin d))
    (u : ComplexDistribution (EuclideanSpace ℝ (Fin d)) ⊤) :
    translate (-a) (translate a u) = u := by
  ext φ
  refine congrArg u ?_
  ext x
  simp

end MathlibExtTest.Analysis.Distribution.Translation
