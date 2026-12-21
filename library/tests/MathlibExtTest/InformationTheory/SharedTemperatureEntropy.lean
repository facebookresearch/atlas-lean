/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SharedTemperatureEntropy

open InformationTheory Finset Real

-- Two bits with distinct energy gaps are coupled only through the shared budget.
example := shared_temperature_entropy (fun x : Bool => if x then (1 : ℝ) else 0)
  (fun y : Bool => if y then (2 : ℝ) else 0) 1 (by norm_num)
