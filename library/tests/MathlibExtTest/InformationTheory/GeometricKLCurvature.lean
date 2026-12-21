/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GeometricKLCurvature

open InformationTheory Finset Real

-- The geometric path from the fair bit to a biased bit has a two-sided quadratic limit.
example := (geometric_kl_curvature (fun _ : Bool => (1 : ℝ) / 2)
  (fun b => if b then 3 / 4 else 1 / 4) (by norm_num)
  (by intro b; cases b <;> norm_num) (by norm_num) (by norm_num)).2.2.2.2
