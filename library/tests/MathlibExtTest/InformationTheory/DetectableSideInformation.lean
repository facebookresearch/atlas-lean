/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DetectableSideInformation

-- A constant bin loses the bit even with a second, correlated bit of full joint support.
example := InformationTheory.detectable_side_information (fun _ : Bool => ())
  (fun x y : Bool => if x = y then (3 : ℝ) / 8 else 1 / 8)
  (by intro x y; split <;> norm_num)
