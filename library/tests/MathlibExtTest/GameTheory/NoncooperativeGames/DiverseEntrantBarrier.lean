/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.DiverseEntrantBarrier
import Mathlib.Tactic

open MathlibExt.GameTheory.DiverseEntrantBarrier

example : advantage (1 / 2) (fun _ : Fin 3 => (1 / 3 : ℝ))=1 / 12 := by
  norm_num [advantage, Fin.sum_univ_succ]
