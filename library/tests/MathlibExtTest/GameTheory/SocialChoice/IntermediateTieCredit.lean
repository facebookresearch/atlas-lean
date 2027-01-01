/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.IntermediateTieCredit
import Mathlib.Tactic

open MathlibExt.GameTheory.IntermediateTieCredit

example : record 6=(4, 0) ∧ record 4=(3, 3) ∧ record 2=(1, 6) := by decide +kernel
