/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.RowCounts

open MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted

example : squarefreeBinomialCount 1 = 0 := by decide
example : squarefreeBinomialCount 4 = 1 := by decide +kernel
example : squarefreeBinomialCount 5 = 4 := by decide +kernel

example (h : squarefreeBinomialDensityExists) (r : ℕ) :
    ∃ d : ℝ, {n : ℕ | r ≤ squarefreeBinomialCount n}.HasDensity d :=
  h r
