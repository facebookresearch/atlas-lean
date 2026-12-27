/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TruthfulCompromiseBudget
import Mathlib.Tactic

open MathlibExt.GameTheory.TruthfulCompromiseBudget

example : intake 1 (fun x => 2 * x) (1 / 2) 0= -1 / 2 := by norm_num [intake]
