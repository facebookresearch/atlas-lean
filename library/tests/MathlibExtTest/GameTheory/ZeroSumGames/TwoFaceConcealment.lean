/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ZeroSumGames.TwoFaceConcealment
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoFaceConcealment

example : miss (fun _ : Fin 2 => (1 : ℝ) / 2) (fun _ => 1 / 2) 0=1 / 4 := by
  norm_num [miss, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
