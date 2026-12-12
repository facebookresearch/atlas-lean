/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CappedPivotPool
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedPivotPool

example : bill 3 (fun i : Bool => if i then 2 else 6)=3 := by norm_num [bill]
