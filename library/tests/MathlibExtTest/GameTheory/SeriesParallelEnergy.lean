/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SeriesParallelEnergy
import Mathlib.Tactic

open MathlibExt.GameTheory.SeriesParallelEnergy MathlibExt.GameTheory.TrollTraveler

private def unitLink : Network := .edge 1 one_pos
example : (Network.parallel (.series unitLink unitLink) unitLink).resistance = 2 / 3 := by
  norm_num [unitLink, Network.resistance]
example : Feasible (.parallel unitLink unitLink) 2 2 := by
  convert Feasible.parallel (x := (2 : ℝ)) (z := 1) (by constructor <;> norm_num)
    (Feasible.edge 1 one_pos 1 (by norm_num))
    (Feasible.edge 1 one_pos (2 - 1) (by norm_num))
    using 1 <;> norm_num [unitLink]
