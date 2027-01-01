/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PivotalTenderFiber
import Mathlib.Tactic

open MathlibExt.GameTheory.PivotalTenderFiber

example : receipt 3 2 5 9 6 false = 5 ∧ receipt 3 2 5 9 6 true = 6 := by norm_num [receipt]
