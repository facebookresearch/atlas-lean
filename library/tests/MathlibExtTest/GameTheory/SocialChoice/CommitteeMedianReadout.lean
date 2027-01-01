/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CommitteeMedianReadout
import Mathlib.Tactic

open MathlibExt.GameTheory.CommitteeMedianReadout

example : band 1 2 5 8 1 = (2, 5) ∧ band 1 2 5 8 4 = (8, 8) := by decide
