/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ProjectCreditDominance
import Mathlib.Tactic

open MathlibExt.GameTheory.ProjectCreditDominance

example : advantage 4 3 1 8 6 (3 / 4) true=1 / 2 := by norm_num [advantage]
