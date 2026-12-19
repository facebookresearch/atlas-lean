/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EmpiricalEntropyBias

open InformationTheory

-- Even for a fair bit, a single observation has zero plug-in entropy.
example := empirical_entropy_bias (fun _ : Bool => (1:ℝ)/2) (by norm_num) (by norm_num)
  (n := 1) (by decide)
