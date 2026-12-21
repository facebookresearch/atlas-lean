/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.YatracosRobustOracle

open InformationTheory Finset

-- Two opposite point masses; the target is not assumed to be one of the candidates.
example := yatracos_robust_oracle (fun j x : Bool => if x = j then 1 else 0)
  (by simp) (fun _ => (1 : ℝ)/2)
