/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PairPayoffRigidity
import Mathlib.Tactic

open MathlibExt.GameTheory.PairPayoffRigidity

example : Safe 1 0 (fun _ : Fin 3 => 1) := by norm_num [Safe]
