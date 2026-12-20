/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianIntervalVarianceContraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory

example (a b : ℝ) (hab : a < b) :
    let p := gaussianPDFReal 0 1
    let Z := ∫ x in a..b, p x
    let m := (∫ x in a..b, x*p x) / Z
    (∫ x in a..b, (x-m)^2*p x) < Z := by
  intro p Z m
  have h := gaussian_interval_variance_contraction 0 a b 1 hab
  have v := (div_lt_iff₀ h.1).mp h.2.2.2.2
  simpa only [NNReal.coe_one,one_mul] using v
