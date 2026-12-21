/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DistortionSupportingScore

open InformationTheory Finset Real

-- Independent fair bits are feasible at Hamming budget one half, with positive joint cells.
example := distortion_supporting_score (fun _ : Bool => (1:ℝ)/2) (by norm_num)
  (fun x y : Bool => if x=y then 0 else 1) (fun _ _ => (1:ℝ)/4)
  (by norm_num) (1/2) (by norm_num) (by norm_num)
