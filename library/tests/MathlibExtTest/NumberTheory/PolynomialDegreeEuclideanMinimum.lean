/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialDegreeEuclideanMinimum

open MetaMathlibExt Polynomial

example : letI := Classical.decEq (RatFunc ℚ)
    let N (x : RatFunc ℚ) := if x = 0 then (0 : ℝ) else (2 : ℝ) ^ x.intDegree
    (⨆ x : RatFunc ℚ, ⨅ f : ℚ[X], N (x - algebraMap ℚ[X] (RatFunc ℚ) f)) = 1 / 2 :=
  polynomial_degree_euclidean_minimum ℚ 2 (by decide)
