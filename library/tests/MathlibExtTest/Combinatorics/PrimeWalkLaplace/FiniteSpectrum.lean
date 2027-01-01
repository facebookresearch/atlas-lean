/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.FiniteSpectrum

/-!
# Even indices in the first four places
-/

open MathlibExt.Combinatorics.PrimeWalk Finset MeasureTheory

example : ∃ μ : ProbabilityMeasure Circle, ∫ z, wave 0 2 z ∂μ = -1 / 3 := by
  obtain ⟨μ, hμ⟩ := finite_spectrum (D := 2) (N := 4) (A := {0, 2}) (by decide) (by decide)
    (by decide) (by decide)
  refine ⟨μ, ?_⟩
  have h := hμ 0 2 (by decide) (by decide)
  norm_num at h ⊢
  exact h
