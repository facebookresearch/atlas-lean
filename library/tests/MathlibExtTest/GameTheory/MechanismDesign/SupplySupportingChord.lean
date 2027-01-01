/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SupplySupportingChord
import Mathlib.Tactic

open MathlibExt.GameTheory.SupplySupportingChord

example : receipt (fun i : Bool => if i then 3 else 1) (fun k => if k=1 then 9 else 5)
    (fun _ => 1 / 2) = 12 := by norm_num [receipt]
