/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RenewalBountySpellCompression
import Mathlib.Tactic

open MathlibExt.GameTheory.RenewalBountySpellCompression

example : value 2 5 3 2=4 ∧ value 2 5 3 4=13 := by norm_num [value]
