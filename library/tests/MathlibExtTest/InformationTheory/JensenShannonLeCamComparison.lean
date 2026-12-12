/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.JensenShannonLeCamComparison

open InformationTheory Real

-- At disjoint point masses Le Cam is one and the upper endpoint is twice log two.
example : (∑ x : Bool, ((if x then (1:ℝ) else 0)*log ((if x then 1 else 0)/(1/2:ℝ)) +
    (if x then (0:ℝ) else 1)*log ((if x then 0 else 1)/(1/2:ℝ)))) = 2*log 2 := by
  norm_num; ring

-- The general comparison also accepts nonnegative mass vectors of unequal total mass.
example (p q : Bool → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :=
  jensen_shannon_lecam_comparison p q hp hq
