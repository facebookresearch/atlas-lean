/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DistantCondorcetRepair
import Mathlib.Tactic

open MathlibExt.GameTheory.DistantCondorcetRepair

example : place (k := 4) false (some (true, 2))=7 := by decide
