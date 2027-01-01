/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.PaidAbstentionTree
import Mathlib.Tactic

open MathlibExt.GameTheory.PaidAbstentionTree

example : account (.node () .nil (.node () .nil .nil))=(3, 2) := rfl
