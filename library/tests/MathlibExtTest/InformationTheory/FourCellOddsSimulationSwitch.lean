/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourCellOddsSimulationSwitch
import Mathlib.Tactic

open InformationTheory

-- At half odds the best unnormalized acceptance is 6; at double odds it is 51.
-- No correct randomized rule can attain both values.
example (U V : Fin 4 → ℝ) : let K : Fin 4 → ℝ := ![2,5,6,2]
    let R := fun (f : Fin 4 → ℝ) (s : ℝ) => f 0+s*f 1+s^2*f 2+s^3*f 3
    (∀ i,0≤U i ∧ 0≤V i ∧ U i+V i≤K i) → (∀ s>0,R U s=s*R V s) →
      ¬(R U (1/2)+R V (1/2)=6 ∧ R U 2+R V 2=51) := by
  intro K R cap exactOdds hit
  have h := (four_cell_odds_simulation_switch 2 5 6 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2
  have lo := ((h (1/2) (by norm_num) U V ⟨cap,exactOdds⟩).1 (by norm_num)).2.mp
    (by convert hit.1 using 1; norm_num)
  have hi := ((h 2 (by norm_num) U V ⟨cap,exactOdds⟩).2 (by norm_num)).2.mp
    (by convert hit.2 using 1; norm_num)
  have e := congrFun (lo.2.symm.trans hi.2) 0; norm_num at e
