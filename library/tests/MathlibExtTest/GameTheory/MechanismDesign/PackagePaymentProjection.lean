/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PackagePaymentProjection
import Mathlib.Tactic

open MathlibExt.GameTheory.PackagePaymentProjection

example : charge (fun i : Bool => if i then 7 else 3) (fun _ => 1) 4 false=3 := by
  norm_num [charge]
