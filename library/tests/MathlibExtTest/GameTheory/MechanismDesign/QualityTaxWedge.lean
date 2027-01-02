/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.QualityTaxWedge
import Mathlib.Tactic

open MathlibExt.GameTheory.QualityTaxWedge

example : quantity 3 (1 / 2) 0=2 ∧ quantity 3 1 1=2 := by norm_num [quantity]
