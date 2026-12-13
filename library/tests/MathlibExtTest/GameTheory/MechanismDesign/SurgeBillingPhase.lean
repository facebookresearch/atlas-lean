/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SurgeBillingPhase
import Mathlib.Tactic

open MathlibExt.GameTheory.SurgeBillingPhase

example : bill (n := 2) ![0, 1] ![0, 1] (Equiv.refl _)=1 := by decide
