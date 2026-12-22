/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ConcessionSurvivalInverse
import Mathlib.Tactic

open MathlibExt.GameTheory.ConcessionSurvivalInverse

example : Fits 0 (fun _ => 1) (fun _ => 0) (fun _ => 0) 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  simp [Fits]
