/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.FourRunEndRemoval
import Mathlib.Tactic

open MathlibExt.GameTheory.FourRunEndRemoval

example : cold 1 3 true 2 3 ∧ ¬cold 1 3 false 2 3 := by norm_num [cold]
