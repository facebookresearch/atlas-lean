/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.DifferentialLevelingRun
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the differential leveling run

A two-setup loop from a benchmark at `100` m: backsights `1.5`, `1.2`, foresights `0.9`, `1.75`.
-/

open WantedExt.EarthScience

-- A closed loop on one mark (known elevation 100 m at both ends): the run closes at 100.05 m,
-- a raw misclosure of +0.05 m, and two setups with 30 m backsights and 25 m foresights give 110 m.
example :
    let r := differential_leveling_run (Point := Unit) 2 (by norm_num) (fun _ => ()) 100 100
      (fun _ => rfl) ![1.5, 1.2] ![0.9, 1.75] (fun _ => 30) (fun _ => 25)
      (fun _ => by norm_num) (fun _ => by norm_num)
    r.1.2.2.1 = 0.05 ∧ r.1.2.2.2.2 = 110 := by
  intro r
  clear_value r
  obtain ⟨⟨HI, H, E, ℓ, L⟩, h0, hstep, hE, hℓ, hL, -⟩ := r
  obtain ⟨hI0, hH1⟩ := hstep 0
  obtain ⟨hI1, hH2⟩ := hstep 1
  have e2 : H (Fin.last 2) = HI 1 - 1.75 := hH2
  have e1 : HI 1 = H (Fin.succ 0) + 1.2 := hI1
  have e0 : H (Fin.succ 0) = HI 0 - 0.9 := hH1
  have e00 : HI 0 = H 0 + 1.5 := hI0
  have hE' : E = H (Fin.last 2) - 100 := hE
  have h0' : H 0 = 100 := h0
  have hL' : L = ℓ 0 + ℓ 1 := by rw [← Fin.sum_univ_two]; exact hL
  have hℓ0 : ℓ 0 = 30 + 25 := hℓ 0
  have hℓ1 : ℓ 1 = 30 + 25 := hℓ 1
  refine ⟨?_, ?_⟩
  · change E = 0.05
    rw [hE', e2, e1, e0, e00, h0']
    norm_num
  · change L = 110
    rw [hL', hℓ0, hℓ1]
    norm_num
