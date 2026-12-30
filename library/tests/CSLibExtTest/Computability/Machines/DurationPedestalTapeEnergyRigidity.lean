/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.DurationPedestalTapeEnergyRigidity
public meta import CSLibExt.Computability.Machines.DurationPedestalTapeEnergyRigidity

import Mathlib.Tactic
open SeekLag Finset
-- Generic traces are identified: changing a linear drift into quadratic drift does not fit.
example : energy (fun i => (i:ℚ)+1) 1 2 - energy (fun i => ((i:ℚ)+1)^2) 1 2 ≠
    energy (fun i => (i:ℚ)+1) 0 2 - energy (fun i => ((i:ℚ)+1)^2) 0 2 := by
  norm_num [energy,sum_range_succ]
