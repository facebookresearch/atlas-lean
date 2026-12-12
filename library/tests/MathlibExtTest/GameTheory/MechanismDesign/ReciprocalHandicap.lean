/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ReciprocalHandicap
import Mathlib.Tactic

open MathlibExt.GameTheory.ReciprocalHandicap

example : score 2 1 = 4 / 9 := by norm_num [score]
