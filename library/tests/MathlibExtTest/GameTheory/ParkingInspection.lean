/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ParkingInspection
import Mathlib.Tactic

open MathlibExt.GameTheory.ParkingInspection MathlibExt.GameTheory.TwoByTwo
open MathlibExt.GameTheory.LemkeHowsonWanted Convexity

-- A different schedule: skipping a check has probability 3/4 and compliance has probability 2/3.
private noncomputable def comply := firstProbEquiv.symm ⟨2/3, by constructor <;> norm_num⟩
private noncomputable def idle := firstProbEquiv.symm ⟨3/4, by constructor <;> norm_num⟩

example : IsBimatrixNash (driver 2 6) (inspector 3 8 2) comply idle := by
  rw [equilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [comply, idle]

-- Keeping the driver's lottery but always checking is not an equilibrium.
example : ¬ IsBimatrixNash (driver 2 6) (inspector 3 8 2) comply (StdSimplex.single 1) := by
  rw [equilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [StdSimplex.weights_single, Finsupp.single_apply]
