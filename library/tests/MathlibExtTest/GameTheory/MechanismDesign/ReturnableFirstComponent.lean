/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ReturnableFirstComponent
import Mathlib.Tactic

open MathlibExt.GameTheory.ReturnableFirstComponent

example : after 1 1 0=0 := by norm_num [after]
