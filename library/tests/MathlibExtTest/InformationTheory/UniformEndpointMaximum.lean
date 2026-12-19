/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UniformEndpointMaximum

open InformationTheory Real MeasureTheory

-- With two samples and endpoint three, the maximum's exact squared risk is three halves.
example := (uniform_endpoint_maximum 1 (θ := 3) (by norm_num)).2.trans
  (by norm_num : 2*(3:ℝ)^2/((2+1)*(2+2)) = 3/2)
