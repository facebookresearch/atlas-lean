/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JointDiscoveryFloor
import Mathlib.Tactic

open MathlibExt.GameTheory.JointDiscoveryFloor

example : feasible (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by norm_num [feasible]

example : feasible (1 / 4) (4 / 5) (4 / 5) (4 / 5) := by norm_num [feasible]
