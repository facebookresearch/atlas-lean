/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CappedTaxCompulsorySale
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedTaxCompulsorySale

example : receipt 1 0 2 1=0 ∧ receipt 1 1 2 1=0 := by norm_num [receipt]
