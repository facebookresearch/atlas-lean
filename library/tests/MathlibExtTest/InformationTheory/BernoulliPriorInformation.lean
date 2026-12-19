/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BernoulliPriorInformation

open InformationTheory MeasureTheory ProbabilityTheory

-- A specific four-toss word with exactly two heads has prior mass 1/30;
-- summing over its six possible orders gives count mass 1/5.
example : (∫ t : ℝ, t^2*(1-t)^2 ∂betaMeasure 1 1) = 1/30 ∧
    (∫ t : ℝ, 6*(t^2*(1-t)^2) ∂betaMeasure 1 1) = 1/5 := by
  have h := (bernoulli_uniform_prior_masses_and_risk 4 (by decide)).1 2 (by decide)
  constructor
  · norm_num [Nat.choose] at h; exact h.2
  · norm_num [Nat.choose] at h; exact h.1
