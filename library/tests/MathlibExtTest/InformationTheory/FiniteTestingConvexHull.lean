/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteTestingConvexHull

open Set InformationTheory

-- The event list may have duplicates as operating points; they cannot increase the vertex count.
example (p q : PMF Bool) :
    let R := (fun t : Bool → ℝ =>
      (∑ a, (p a).toReal * t a, ∑ a, (q a).toReal * t a)) '' Icc 0 1
    (R.extremePoints ℝ).ncard ≤ 4 := by
  simpa using (finite_testing_region_convexHull p q).2.2
