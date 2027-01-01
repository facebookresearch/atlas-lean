/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RenewalAgeResidualSignThreshold
import Mathlib.Tactic

open Finset InformationTheory

-- For intervals of length between one and three, suppose the inspection fraction is uniform
-- conditional on the length. The expected age-residual product divided by the product of the
-- means is then strictly below one, so covariance is strictly negative.
example {ι : Type} [Fintype ι] (p x : ι → ℝ) (nw : ∑ i,p i=1) (pw : ∀ i,0<p i)
    (bd : ∀ i,x i∈Set.Icc (1:ℝ) 3) : ((∑ i,p i*x i^2)/6)/((∑ i,p i*x i)/2)^2<1 := by
  have e := ((renewal_age_residual_sign_threshold 1 3 (by norm_num) (by norm_num)).2.1
    p x nw pw bd).1
  exact e.trans_lt (by norm_num)
