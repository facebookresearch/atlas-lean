/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.EndowedEstateEnrollment
import Mathlib.Tactic

open MathlibExt.GameTheory.EndowedEstateEnrollment

example : share (fun i : ℕ => (i : ℝ)) 3 {0, 1}=2 := by norm_num [share]
