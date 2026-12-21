/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EntryDependencePremium
import Mathlib.Tactic

open MathlibExt.GameTheory.EntryDependencePremium

example : max (max (6 : ℝ) (min 10 12)) (min 12 11) - max 6 (min 10 12) - max 6 (min 10 11) + 6 =
    -3 := by norm_num
