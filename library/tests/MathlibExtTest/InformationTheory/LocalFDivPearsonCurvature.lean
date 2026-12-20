/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LocalFDivPearsonCurvature

open InformationTheory Real Filter

-- A generator with a linear term has nonzero first derivative at one, but zero curvature.
example := local_fdiv_pearson_curvature (fun x : Bool => if x then 1 else 0)
  (fun _ : Bool => (1:ℝ)/2) (by intro x; cases x <;> norm_num) (by norm_num) (by norm_num)
  (by norm_num) (fun z => z-1) (fun _ => 1) (by simp)
  (Eventually.of_forall fun x => (hasDerivAt_id x).sub_const 1) (hasDerivAt_const 1 1)
