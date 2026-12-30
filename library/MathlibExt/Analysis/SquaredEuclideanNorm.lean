/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# The squared Euclidean norm of a real vector

`sqL2norm v` is the sum of the squares of the coordinates of `v`. It keeps its full name from
`MathlibExt.Probability.Statistics.HighDimensional.LassoBasicInequality`, which imports this module.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.HighDimensional

/-- Squared Euclidean norm of a vector: `∑ i, v i ^ 2`. -/
noncomputable def sqL2norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, v i ^ 2

end MathlibExt.Probability.Statistics.HighDimensional
