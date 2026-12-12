/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.KilledBirthDeathPotential
import Mathlib.Tactic.NormNum

/-! # Checks of the one-sided Green potential -/

@[expose] public section

open ProbabilityTheory.KilledBirthDeath

-- From 2 there are two downward edges. A birth at 1 adds one more holding time in mean.
example : potential 2 (fun i => if i = 1 then 2 else 0) (fun _ => 1) (fun _ => 1) 2 = 4 := by
  norm_num [potential, Finset.sum_range_succ, edgeCost]

-- A positive reward only at the reflecting upper boundary changes the answer.
example : potential 2 (fun i => if i = 1 then 2 else 0) (fun _ => 1)
    (fun i => if i = 2 then 3 else 0) 1 = 6 := by
  norm_num [potential, Finset.sum_range_succ, edgeCost]

-- An outward rate at the top is not a jump; births at zero do not restart a stopped chain.
example :
    let P := jumpChain (N := 2) (b := fun _ => 4) (d := fun _ => 1)
      (fun _ _ => by norm_num) (fun _ _ _ => by norm_num)
    P.prob 2 1 = 1 ∧ P.prob 2 2 = 0 ∧ P.prob 0 0 = 1 := by
  norm_num [jumpChain, ProbabilityTheory.ctmcJumpMatrix, generator, Fin.clamp, Function.update,
    Fin.ext_iff]
