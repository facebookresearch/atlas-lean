/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UpgradeRevocationCost
import Mathlib.Tactic

open MathlibExt.GameTheory.UpgradeRevocationCost

example : revoked (fun i : Fin 2 => i) id (Equiv.refl _) 1=1 := by decide
