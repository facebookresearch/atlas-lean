/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.RowDensity

open MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted

example : squarefreeBinomialDensityExists := squarefreeBinomialDensityExists_holds

example (r : ℕ) :
    ∃ d : ℝ, {n : ℕ | r ≤ ((Finset.Ico 1 n).filter fun k =>
      Squarefree (n.choose k)).card}.HasDensity d :=
  squarefreeBinomialDensityExists_holds r

example : ∃ d : ℝ, {n : ℕ | 0 ≤ squarefreeBinomialCount n}.HasDensity d :=
  squarefreeBinomialDensityExists_holds 0
