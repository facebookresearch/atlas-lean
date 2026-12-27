/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ExtremeLeafRationalBranchCalibration
public meta import CSLibExt.Computability.Languages.ExtremeLeafRationalBranchCalibration

import Mathlib.Tactic
open ExtremeBias
example : law (1/3:ℚ) (.fork (.fork .leaf .leaf) .leaf) 1=[1/9,2/9,2/3] := by
  norm_num [law]
example : law (1/9:ℚ) (.fork .leaf .leaf) 1=[1/9,8/9] := by norm_num [law]
