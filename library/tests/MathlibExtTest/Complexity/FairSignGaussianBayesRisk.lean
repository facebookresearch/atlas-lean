/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FairSignGaussianBayesRisk
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory Real

example (a : ℝ) (v : NNReal) (hv : v ≠ 0) :
    gaussianPDFReal a v 0/(gaussianPDFReal a v 0+gaussianPDFReal (-a) v 0)=1/2 := by
  have e := (fair_sign_gaussian_bayes_risk a 0 v hv).2.2.1
  simp only [mul_zero,zero_div,tanh_zero] at e; linarith
