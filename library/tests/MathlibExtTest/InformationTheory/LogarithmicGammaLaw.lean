/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LogarithmicGammaLaw

open InformationTheory Real

-- Shape one half and rate two: the log-density peaks at log(1/4), not at the boundary.
example := by
  have h := logarithmic_gamma_law (1 / 2) 2 (by norm_num) (by norm_num)
  have peak := h.2.2 0
  norm_num at peak
  exact peak
