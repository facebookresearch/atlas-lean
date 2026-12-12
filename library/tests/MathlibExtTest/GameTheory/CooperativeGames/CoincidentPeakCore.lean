/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CoincidentPeakCore
import Mathlib.Tactic

open MathlibExt.GameTheory.CoincidentPeakCore

example : bill (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => 6) = 3 := by norm_num [bill, dotProduct]
