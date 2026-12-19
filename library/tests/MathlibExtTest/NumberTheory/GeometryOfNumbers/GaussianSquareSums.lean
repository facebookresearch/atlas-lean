/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometryOfNumbers.GaussianSquareSums

example : ¬∃ u v : GaussianInt, u^2 + v^2 = ⟨2,2⟩ := by
  simpa using (GaussianInt.exists_two_gaussian_squares 2 1).not.mpr (by decide)
example : ∃ u v w : GaussianInt, u^2 + v^2 + w^2 = ⟨2,2⟩ :=
  (GaussianInt.exists_three_gaussian_squares _).mpr ⟨1,rfl⟩
