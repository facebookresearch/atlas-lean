/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SplitProjectMatch
import Mathlib.Tactic

example :
    let u := fun _ : Fin 2 => (3 : ℝ)
    (∑ i, u i) ^ 2 - (∑ i, (u i) ^ 2) = 18 := by
  norm_num [Fin.sum_univ_succ]
