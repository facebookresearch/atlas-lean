/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TiltedTestingFrontier

open InformationTheory Real

-- A budget strictly between the endpoint costs is permitted, not just the unconstrained endpoint.
example (b : ℝ) (hb : 0 ≤ b) (h : b ≤ ∑ x : Bool, (if x then (1:ℝ)/3 else 2/3) *
    log ((if x then (1:ℝ)/3 else 2/3)/(1/2))) :=
  tilted_testing_frontier (fun _ : Bool => (1:ℝ)/2) (fun x => if x then 1/3 else 2/3)
    (by norm_num) (by intro x; cases x <;> norm_num) (by norm_num) (by norm_num) b hb h
