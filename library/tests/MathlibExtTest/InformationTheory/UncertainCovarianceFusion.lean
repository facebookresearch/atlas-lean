/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UncertainCovarianceFusion
import Mathlib.Tactic

open InformationTheory

-- With variances 1 and 4, the second reading helps if the errors are independent;
-- a feasible covariance ceiling of 1 erases this guaranteed gain.
example : let R := fun (t z : ℝ) => (1-t)^2+t^2*4+2*t*(1-t)*z
    R (1/5) 0=4/5 ∧ R 0 1=1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, R t 1=1 ↔ t=0 := by
  intro R
  have b := uncertain_covariance_fusion 1 4 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num [R],by norm_num [R],?_⟩
  intro t ht; simpa [R] using (b.2.2 t ht).2.2.2
